import Model.Step
import Tools.Check
import Tools.ApproxCheck

/-!
# The search over a program's runs

The search behind `evtchk` and behind the programs decided in Lean (`grow`). It is untrusted tooling. A verdict that
nothing was found (`clean`, `forbidden`) rests on this search and its bounds alone (`Found.why`). A run it found counts
as `checked` only once it passes the proved check in `Tools/Cert.lean`.

* **Growing an execution.** The search grows one execution at a time through the model's thread step. `propose`
  offers each step's choices (`choices`) and keeps only the records the step gives (`propose_sound`). Runs compare by
  shape (`shape`), their records with the values read erased (`StepOut.erase`), so no bookkeeping key is needed.
* **Judging a program.** One run per thread becomes a program of numbered events and locations (`Launch.prog`), which
  the checker on events judges (`Check.lean`).
* **What it found** is a `Found`: what the search decided, why it is not exhaustive if it is not, and the first runs
  of each thing it claims (`Found.perClaim`). A run (`Found.Run`) holds each thread's steps, with the choices taken, and
  the realization over the events' positions. The runner hands it to the check.
-/

namespace Lachesis

open Check (Layout Real Wit Out NatIds)

set_option linter.unusedSectionVars false

variable {R L : Type}

/-! ## Erasing what a run read -/

/-- An event with the value it read erased. A meeting's instance stays, tabulated once as its lanes' offers: otherwise
compiled code recomputes the instance's lookup at each lane, and shapes are compared lane by lane. -/
def Ev.erase : Ev L → Ev L
  | .acc ⟨fp, a⟩ => .acc ⟨fp, a.withVal (.num 0)⟩
  | .meet m o i => let a := Array.ofFn i; .meet m o fun k => a.getD k.val none
  | e => e

/-- A record with the values it read erased (a meeting's instance stays). -/
def StepOut.erase (r : StepOut L) : StepOut L :=
  ⟨r.own.map (·.map Ev.erase), r.unit.map (·.map fun a => ⟨a.fp, a.op.withVal (.num 0)⟩)⟩

variable [DecidableEq L]

/-- A run's shape: its records with their values read erased. -/
def shape (r : List (StepOut L)) : List (StepOut L) := r.map StepOut.erase

variable [DecidableEq R]

/-! ## What a search found -/

instance : Repr Check.Prog := ⟨fun P _ => s!"<a program of {P.n} events>"⟩
instance : Repr Out := ⟨fun o _ => match o with | .rd i v => s!"rd {i} {v}" | .fin ls v => s!"fin {ls} {v}"⟩

/-- A launch on numbered locations: each thread's environment and CTA, each location's initial value, home CTA and
state space, and each CTA's cluster. -/
structure Launch (R : Type) where
  envs : List (Env R Nat)
  ctas : List Nat
  init : Nat → Val
  home : Nat → Nat := fun _ => 0
  shared : List Nat
  param : List Nat := []
  locals : List Nat := []
  /-- The Tensor Memory cells. -/
  tmem : Nat → Bool := fun _ => false
  /-- Each CTA's cluster, named by its first CTA (`Front.Clusters.clu`). -/
  clu : Nat → Nat := id
  /-- The memory words: an outcome's reads are loads and atomics of memory, not a barrier's arrivals. Every other
  location but a Tensor Memory cell (`tmem`) is a barrier word (`.res`). -/
  mem : Nat → Bool := fun _ => true
  /-- A location the launch does not number (an instance past `Runner.meetBound`). -/
  unnumbered : Nat → Bool := fun _ => false
  /-- What a `try_cancel`'s response says (`Prog.answer`). -/
  answer : Nat → Option (Option Nat) := fun _ => none
  /-- The clusters that never start in this search (`Runner.searchOf`). Their threads' code is empty, and a complete
  program cancels each of them (`Prog.Complete`). -/
  absent : List Nat := []
  /-- The clusters a success may cancel: the absent ones and those with no thread. -/
  free : List Nat := []
  /-- Extra word proposals for 64-bit loads of leftover bytes (`Runner.searchOf`). -/
  leftoverWords : List Nat := []
  /-- The waits each lane of a paired allocator instruction tries, in order (`peerWaits`, `Runner.waitsOf`). The
  default, as in the full search, waits first and then runs on. -/
  waits : List Bool := [true, false]

/-- A step as the search takes it: its line's instruction and the choice its step took, what the check re-runs
(`Tools/Cert.lean`). -/
abbrev Pick (R : Type) : Type := (i : Instr R) × Choice i

/-- What a run the search found claims, as the check takes it (`Tools/Cert.lean`): the outcome, which the check reads
off the run it re-runs from the file's `reads` and `final` lines; a fault, by its name (`Wit.faults`); thread `t` left
where no step is valid; or a hang at the events `done`, each waiting event's condition tried on the values `vals`. -/
inductive Found.Claim
  | outcome
  | fault (name : String)
  | stuck (t : Nat)
  | hang (done : List (Name Nat Nat)) (vals : List (Name Nat Nat × Val))

/-- The part of a verdict a claim is for (`Runner.verdictOfFound`'s): the outcome, a fault by its name, a hang, an
undefined program. -/
def Found.Claim.part : Found.Claim → String
  | .outcome => "outcome"
  | .fault f => f
  | .stuck _ => "undefined"
  | .hang .. => "hang"

/-- How many runs of each claim the search hands over: the first it finds. A hang's run on its whole steps and the run
cut at its waits count as two (`GS.hangRuns`). The check tries them in order (`Tools/Main.lean`). -/
def Found.perClaim : Nat := 3

/-- A run the search found, handed to the check (`Tools/Cert.lean`): the launch searched, the locations its program
keeps (`Launch.keep`; a location is numbered by its index there), each thread's steps, and the realization's
reads-from (write, location, read), coherence and Fence-SC order over the events' positions (`Name`). -/
structure Found.Run (R : Type) where
  La : Launch R
  /-- The final cells as the runner numbers them from the file (`Runner.searchOf`), passed through unchanged. -/
  finals : List (List Nat × Nat)
  keep : List Nat
  steps : List (List (Pick R))
  rf : List (Name Nat Nat × Nat × Name Nat Nat)
  co : List (Name Nat Nat × Name Nat Nat)
  sc : List (Name Nat Nat × Name Nat Nat)

/-- What the search found over a program's runs and executions. -/
structure Found (R : Type) where
  /-- An admitted execution has the outcome. `faults` names the faults admitted executions show, and `hangs` says a
  hang was found. -/
  admits : Bool := false
  faults : List String := []
  hangs : Bool := false
  /-- An admitted execution reaches a thread with no valid step (`Prog.Undefined`): a program grown to a stuck thread
  has an admitted realization that is an execution of its runs (`GS.runsOn`). -/
  undefined : Bool := false
  /-- Executions found: runs with an admitted realization that is an execution of them. -/
  execs : Nat := 0
  /-- Programs judged (`grow`). -/
  programs : Nat := 0
  /-- Why the search is not exhaustive, if it is not. -/
  gap : Option String := none
  /-- Why some program's stall search is open: it was undecided (`Prog.hangs`); it was not run because it no longer
  bears on the caller (`grow`'s `progress`, for a mark that needs no program verdict or already has one); or it needs a
  paired lane's wait the search does not try (`peerWaits`, `Launch.waits`). Only whether a run hangs is open, not the
  outcome: the search goes on, the outcome is tested before the hang search, and a wait changes no outcome. -/
  stall : Option String := none
  /-- A run the search explored computes a value the model leaves open, and the search tried only some of its values
  (the written ones; for an approximate result, nearby and written words) or not every combination of them. A witness
  it finds decides; its absence does not. The open values are an approximate result's candidate set
  (`ApproxCheck.approxChoices`) and these values open over more than one bit (`choices`): `Instr.havoc` (D-FL); a zero
  divisor's quotient or remainder, or a rounded floating-point result with a NaN element (`AluOp.unspec`, D-NAN); an
  MMA's word on a nonfinite or non-numeric input; an `ldmatrix`'s or `tcgen05.ld`'s registers on leftover contents,
  where not every combination is tried; an `mbarrier.arrive`'s returned state where the code reads its destination;
  and a `try_cancel` response's open bits where they reach an instruction's decision (`GS.openMasks`). -/
  opened : Bool := false
  /-- An admitted realization's outcome may hold on a choice of a `try_cancel` response's open bits that the search did
  not try (`Check.Prog.untried`): the outcome stays open unless admitted. -/
  untried : Bool := false
  /-- An admitted racy realization has a read whose bytes may mix into a value not tried (`Check.Wit.tears`). -/
  torn : Bool := false
  /-- For some searched coherence order, the product of the reads' source choices was sampled, not enumerated in full
  (`Check.Prog.Sampled`). -/
  sourceSample : Bool := false
  /-- Some program was grown with a thread held at a poll that writes back what it read (`GS.polled`). -/
  polled : Bool := false
  /-- The search stopped once what it found met its caller's need (`grow`'s `need`). What it found is a witness the
  full search also finds; the rest, a later bound included, is unsearched. -/
  stopped : Bool := false
  /-- The programs judged, in order, each with its outcome's conditions if its runs give them. The audit reads them
  (`Tools/Audit.lean`). -/
  judged : List (Check.Prog × Option (List Out)) := []
  /-- The runs found, each with what it claims: the first `Found.perClaim` runs of each claim (`grow`). The check
  re-runs them. -/
  runs : List (List Found.Claim × Found.Run R) := []

/-- How many more runs claiming part `k` the search hands over (`Found.perClaim`). -/
def Found.room (r : Found R) (k : String) : Nat :=
  Found.perClaim - (r.runs.filter (·.1.any (·.part == k))).length

/-- The search found no complete run: no admitted execution of its runs (`execs`, which counts a stuck thread's prefix
too) and no hang. A `clean` or `forbidden` verdict rests on what the runs found do, so with none found it decides
neither: a hung program, for one, also has no admitted execution, and `clean, outcome forbidden` would misread it. A
hang found is bad, and is taken as the reason no run completes. -/
def Found.unrun (r : Found R) : Bool := r.execs == 0 && !r.hangs

/-- Why a search is not exhaustive, if it is not, a stop at its caller's need (`stopped`) aside: the first that applies
of its gap, an open value, a poll's rounds held (`polled`), an open stall search, and no complete run found (`unrun`).
The sampled source products and the torn reads not tried are reported alongside. -/
def Found.why (r : Found R) : Option String :=
  let why := r.gap <|> (if r.opened || r.untried && !r.admits && !r.undefined then
      some "an open value tried over the written values only" else none) <|>
    (if r.polled then some "a poll that writes back what it read: one round between changes of memory" else none) <|>
    r.stall <|> (if r.unrun then some "no complete run found" else none)
  let sourceLimit := if r.sourceSample then
    some s!"read source products above {Check.Prog.sourceProductLimit} choices sampled by equal ranks, sampled enumeration tried at most {Check.Prog.readSourceLimit} complete reads-from assignments per affected coherence order" else none
  let torn := if r.torn && !r.admits && !r.undefined then some "a racy read's bytes from two writes not tried" else none
  let reasons := [why, sourceLimit, torn].filterMap id
  if reasons.isEmpty then none else some (", ".intercalate reasons)

/-- What two searches of one program found together (`Runner.searchOf` runs one per set of clusters that never start):
each judgment either found, the counts added, and the first gap and open stall search. -/
def Found.join (a b : Found R) : Found R :=
  { admits := a.admits || b.admits, faults := (a.faults ++ b.faults).eraseDups, hangs := a.hangs || b.hangs,
    undefined := a.undefined || b.undefined, execs := a.execs + b.execs, programs := a.programs + b.programs,
    gap := a.gap <|> b.gap, stall := a.stall <|> b.stall, opened := a.opened || b.opened, untried := a.untried || b.untried, torn := a.torn || b.torn,
    sourceSample := a.sourceSample || b.sourceSample, polled := a.polled || b.polled, stopped := a.stopped || b.stopped, judged := a.judged ++ b.judged,
    runs := a.runs ++ b.runs }


/-- An operand's value as the search reads it to propose choices: 0 for a register never written, where the step
itself has no value (D82, `TState.val`). -/
def TState.num (env : Env R L) (s : TState R) (a : Src R) : Nat := (s.val env a).getD 0

/-- The register a guard reads (`Guard.eval`). -/
def Guard.srcs : Guard R → List (Src R)
  | none => []
  | some (p, _) => [.reg p]

/-- The inputs to the body's computations and its exit predicate. A line supplies its destination to later reads. -/
private def waitSrcs (p : R) : LoopBody R → List (Src R)
  | [] => [.reg p]
  | (_, d, xs) :: body => xs ++ (waitSrcs p body).filter (fun a => a.reg? != some d)

/-- The operands an instruction reads from its entry state, for loop detection, liveness and unwritten-register
faults (D82, `Instr.step_none_of_unread`). -/
def Instr.srcs : Instr R → List (Src R)
  | .ld _ _ _ _ a | .ldNc _ _ a | .ldmatrix _ _ a | .mbInval a | .cpArrive _ a | .prefetchMap a => [a]
  | .commit a cm => a :: cm.toList
  | .tcLd _ _ a .. => [a]
  | .spin _ _ _ _ a _ _ n _ _ => [a, n]
  | .mma _ d _ a _ b i ms en => d :: a :: b :: i :: en :: ms
  | .tcCp d _ sd => [d, sd]
  | .test _ _ a _ x t => a :: x :: t.toList
  | .waitLoop _ _ d a _ x body p _ t => a :: x :: (t.toList ++ (waitSrcs p body).filter (fun a => a.reg? != some d))
  | .mbTx _ _ _ a x | .mbInit a x
  | .alloc a x | .dealloc a x => [a, x]
  | .stAsync a xs mb => a :: mb :: xs
  | .cpAsync a x _ n => [a, x, n]
  | .arrive _ _ _ a n tx => [a, n, tx]
  | .st _ _ _ a xs | .tcSt _ a _ _ xs | .stmatrix _ a xs => a :: xs
  | .mmaSync _ _ _ as_ bs cs => as_ ++ bs ++ cs
  | .alu _ _ srcs | .havoc _ _ srcs | .approx _ _ _ srcs => srcs
  | .unpack _ _ a | .clcQuery _ a .. => [a]
  | .atom _ _ _ _ _ a srcs | .red _ _ _ _ _ a srcs => a :: srcs
  | .casSpin _ _ _ _ a srcs _ _ n _ _ => a :: srcs ++ [n]
  | .cpBulk _ _ a b (.bytes k) mb cm _ => a :: b :: k :: mb.toList ++ cm.toList
  | .cpBulk _ _ a b (.tile cs) mb cm _ => a :: b :: cs ++ mb.toList ++ cm.toList
  | .tryCancel a mb cm => a :: mb :: cm.toList
  | .cpReduce a b k _ _ => [a, b, k]
  | .shfl _ _ _ a b c m => [a, b, c, m]
  | .vote _ _ a _ m => [a, m]
  | .barWarp m | .elect _ _ m => [m]
  | .bar b n _ => [b, n]
  | .redux _ _ a m => [a, m]
  | .mapa _ a b => [a, b]
  | .brx idx _ => [.reg idx]
  | .bra _ | .fence _ | .cluArrive _ | .cluWait | .activemask _
  | .groupCommit _ | .asyncWait _ | .relinquish | .tcWait _ | .setmaxnreg | .exit | .trap => []

private theorem exists_none_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, xs.mapM f = none → ∃ a ∈ xs, f a = none
  | [], h => by simp at h
  | x :: xs, h => by
    cases hx : f x with
    | none => exact ⟨x, by simp, hx⟩
    | some y =>
      have hxs : xs.mapM f = none := by cases hxs : xs.mapM f <;> simp_all [List.mapM_cons]
      obtain ⟨a, ha, hn⟩ := exists_none_of_mapM hxs
      exact ⟨a, by simp [ha], hn⟩

private theorem mapM_none_of_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {a : α}, a ∈ xs → f a = none → xs.mapM f = none
  | [], _, h, _ => by simp at h
  | b :: xs, a, h, ha => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.mapM_cons, ha]
    · cases hb : f b <;> simp [List.mapM_cons, hb, mapM_none_of_mem h ha]

private theorem bind_none_right {α β : Type} (x : Option α) : (x >>= fun _ => (none : Option β)) = none := by cases x <;> rfl

private theorem bind_none_right' {α β : Type} (x : Option α) : (x.bind fun _ => (none : Option β)) = none := by cases x <;> rfl

private theorem val_set_of_other (env : Env R L) (s : TState R) (d : R) (n : Nat)
    (a : Src R) (h : a.reg? ≠ some d) : (s.set d n).val env a = s.val env a := by
  cases a <;> simp_all [Src.reg?, TState.val, TState.set]

private theorem runBody_cannot_exit (env : Env R L) (p : R) (pos : Bool) (body : LoopBody R)
    (s : TState R) {a : Src R} (ha : a ∈ waitSrcs p body) (hn : s.val env a = none) :
    (runBody env s body).any (Exits env p pos) = false := by
  induction body generalizing s with
  | nil =>
    simp only [waitSrcs, List.mem_singleton] at ha
    subst a
    simp [runBody, Exits, Guard.eval, hn]
  | cons line body ih =>
    obtain ⟨op, d, xs⟩ := line
    rw [waitSrcs, List.mem_append] at ha
    rcases ha with ha | ha
    · simp [runBody, mapM_none_of_mem ha hn]
    · obtain ⟨ha, hd⟩ := List.mem_filter.mp ha
      have hd' : a.reg? ≠ some d := by simpa [bne_iff_ne] using hd
      simp only [runBody]
      cases hx : xs.mapM (s.val env) with
      | none => rfl
      | some vals =>
        by_cases h : xs.length = op.arity ∧ op.unspec vals = none
        · simpa [h, guard] using ih (s.set d (op.apply vals)) ha (by rwa [val_set_of_other env s d _ a hd'])
        · simp [h, guard]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **An unwritten operand leaves no step.** If an operand `Instr.srcs` names holds no value, the step fails on every
choice, since each arm reads every operand it names (`TState.val`, D82). The check's `Cert.stuckAt` relies on this. -/
theorem Instr.step_none_of_unread (env : Env R L) (s : TState R) (i : Instr R) (h : i.srcs.mapM (s.val env) = none)
    (c : Choice i) : Instr.step env s i c = none := by
  obtain ⟨a, ha, hn⟩ := exists_none_of_mapM h
  clear h
  cases i
  case waitLoop o sc d addr ph par body p pos hint =>
    rcases c with ⟨v, w⟩
    simp only [Instr.srcs, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | rfl | ha | ha
    · simp [Instr.step, hn]
    · simp [Instr.step, hn]
    · have hh : hint = some a := by simpa only [Option.mem_toList] using ha
      simp [Instr.step, hh, Option.mapM, hn]
    · obtain ⟨ha, hd⟩ := List.mem_filter.mp ha
      have hd' : a.reg? ≠ some d := by simpa [bne_iff_ne] using hd
      have he := runBody_cannot_exit env p pos body (s.set d 1) ha
        (by rwa [val_set_of_other env s d 1 a hd'])
      change (iter env s d body 1).any (Exits env p pos) = false at he
      cases hs : iter env s d body 1 with
      | none => simp [Instr.step, hs]
      | some s1 =>
        have hs1 : Exits env p pos s1 = false := by simpa [hs] using he
        simp [Instr.step, hs, hs1]
  all_goals (try (rename_i sz _ _ _; cases (sz : Span R)))
  all_goals simp only [Instr.srcs, List.mem_cons, List.mem_append, List.mem_singleton, Option.mem_toList,
      List.not_mem_nil, or_false, List.cons_append, List.nil_append] at ha
  all_goals (try casesm* _ × _)
  all_goals (try casesm* Unit)
  all_goals (try casesm* _ ∨ _)
  all_goals (try subst_vars)
  all_goals (try have hm := mapM_none_of_mem ‹_ ∈ _› hn)
  all_goals (try have hm' := mapM_none_of_mem (f := fun c => (s.val env c).map (toInt 32)) ‹_ ∈ _› (by simp [hn]))
  all_goals (simp only [Instr.step])
  all_goals (try simp [-Nat.reducePow, loadStep, meetStep, tcStep, tcIssue, Instr.mask, TState.barId, Env.copies,
    Env.mmaOf, bind_none_right, bind_none_right', *])
  done

/-- The registers the code reads from each instruction's entry state, through its guards and operands. -/
def codeRegs (code : List (Guard R × Instr R)) : List R :=
  (code.flatMap fun (g, i) => (Guard.srcs g ++ i.srcs).filterMap Src.reg?).eraseDups

/-- Two states are equal for loop detection: equal on every field, with registers compared only at `rs`, those the
code reads (`codeRegs`), since no other register changes what follows. -/
def TState.same (rs : List R) (a b : TState R) : Bool :=
  a.pc == b.pc && rs.all (fun r => a.regs r == b.regs r) && a.fault == b.fault && a.meets == b.meets &&
    a.clu == b.clu && a.elected == b.elected


/-! ## Proposing choices -/

def readChoices (k : Nat) (ask' : Option Val) (dom : List Nat) : List (Val × Nat) :=
  (match ask' with | some v => [v] | none => dom.map Val.num).flatMap fun (v : Val) =>
    (match v with | .num n => [n % 2 ^ (8 * k)] | _ => dom).map fun n => (v, n)

/-- Proposals from each slot's candidates: the `k`th gives every slot its `k`th candidate (cycling, `d` for a slot
with none). This is not every combination, which an MMA's or a `tcgen05.ld`'s many values would make too many, so a
run that needs two slots' values in another combination is not tried. -/
def cycle {α : Type} (d : α) (cs : List (List α)) : List (List α) :=
  (List.range (max 1 ((cs.map List.length).max?.getD 0))).map fun k => cs.map fun c => c.getD (k % c.length) d

/-- The values tried for a register value the model leaves open over `w` bits (`Instr.havoc`, an MMA's open word): 0,
1 and the program's values that fit, not every value (`Found.opened`). -/
def written (dom : List Nat) (w : Nat) : List Nat := (0 :: 1 :: dom).eraseDups.filter fun n => decide (n < 2 ^ w)

/-- An MMA's proposals (`choices`), one pair per unit (one per CTA it spans, `Env.sides`): the values of the unit's
reads (`Env.mmaReads`) and D's values. Each read takes the value given, else the first program value, as when the step
is first proposed only for its items (`GS.attempt`). This is the search's own cut: an MMA's run shape does not depend on
what it reads, and trying each of thousands of cells with each program value would make thousands of proposals. D's
values follow from the reads (`Mma.outs`); an open one tries 0, 1 and the program values, and the open words and the
units are combined by `cycle`. The record's events are the issues, one per unit, then each unit's reads and its write.
The flag says whether some word is open (`Found.opened`). -/
def mmaChoices (env : Env R L) (x : Mma) (ask' : Nat → Option Val) (dom : List Nat) :
    List (List (List Val × List Nat)) × Bool :=
  match x.arith env.arch, env.sides with
  | some f, some ss =>
    let k := ss.length
    let (us, _) := (List.range k).foldl (fun (us, base) h => match env.mmaReads x ss h with
      | some rs =>
        let outs := ((cycle (.num 0) ((List.range rs.length).map fun j =>
          ((ask' (base + j)).map ([·])).getD (dom.map .num))).take 1).map fun vs => (vs, x.outs f vs k)
        (us ++ [outs], base + rs.length + 1)
      | none => (us ++ [[]], base)) ([], k)
    (cycle ([], []) (us.map fun outs => outs.flatMap fun (vs, es) =>
      (cycle 0 (es.map fun e => (e.map ([·])).getD (written dom 32))).map (vs, ·)),
     us.any fun outs => outs.any fun (_, es) => es.any Option.isNone)
  | _, _ => ([], false)

/-- Whether a register of `ds`, written at `s.pc`, may be read later. The straight-line tail after `s.pc` is scanned
while it holds only a fixed set of instructions that do not branch and write no register but an `alu`'s or
`clcQuery`'s destination, which then counts as unknown. A line whose guard is known false is skipped, and a known
`exit` or `trap` ends the tail. Where the tail meets any other instruction, a read by any line of the code counts. -/
def tailLive (env : Env R L) (s : TState R) (ds : List R) : R → Bool :=
  let (_, reach, _, ok) := (env.code.drop (s.pc + 1)).foldl (fun (dirty, acc, done, ok) (g, inst) =>
    if done || !ok then (dirty, acc, done, ok)
    else if (Guard.srcs g).all (·.reg?.all (!dirty.contains ·)) && g.eval env s == some false then
      (dirty, acc, false, true)
    else if !(inst matches .alu .. | .clcQuery .. | .st .. | .fence _ | .barWarp _ | .bar .. | .tcWait _ | .dealloc .. | .exit | .trap)
    then (dirty, acc, false, false)
    else
      let fixedTrue := (Guard.srcs g).all (·.reg?.all (!dirty.contains ·)) && g.eval env s == some true
      let dirty' := match inst with | .alu _ d _ | .clcQuery d .. => d :: dirty | _ => dirty
      (dirty', (g, inst) :: acc, fixedTrue && (inst matches .exit | .trap), true)) (ds, [], false, true)
  let lines := if ok then reach else env.code
  fun d => lines.any fun (g, inst) => (Guard.srcs g ++ inst.srcs).any (·.reg? == some d)

/-- A `tcgen05.ld`'s proposals for its register reads (`choices`): each register's values (`readChoices`), combined
by `cycle`, not in every combination. A register nothing reads later (`tailLive`) takes one value. The flag says
whether that leaves a combination of the realization's values untried (`Found.opened`): two or more live registers on
values it leaves open (leftover contents, each tried with every program value). With no value given, as when the step
is first proposed for its items (`GS.attempt`), the registers are combined the same way, unflagged. -/
def tcLdChoices (live : R → Bool) (ds : List R) (ask' : Nat → Option Val) (dom : List Nat) :
    List (List (Val × Nat)) × Bool :=
  let cs := ds.zipIdx.map fun (d, j) => let c := readChoices 4 (ask' (4 + j)) dom; if live d then c else c.take 1
  (cycle (.num 0, 0) cs,
   (ds.zipIdx.filter fun (d, j) => live d && (ask' (4 + j)).isSome && (readChoices 4 (ask' (4 + j)) dom).length > 1).length > 1)

/-- An `ldmatrix`'s proposals for its register reads (`choices`). Each 32-bit destination register `m` has two 2-byte
reads, items `3 + 2·m` and `3 + 2·m + 1`. A live register tries every pair of their candidates (from `dom16`) where a
half has one candidate or there are at most 36 pairs. Otherwise, both halves open (`Loaded 2`), it tries each 32-bit
value of `0 :: dom` split into its halves, dropping the other cross-half pairs. The registers are combined by `cycle`,
flagged (`Found.opened`) when two or more live registers have several proposals or a live register drops pairs. A
register nothing reads later (`tailLive`) takes one proposal, which leaves nothing open. -/
def ldMatrixChoices (env : Env R L) (s : TState R) (ds : List R) (ask' : Nat → Option Val) (dom : List Nat) :
    List (List (Val × Nat)) × Bool :=
  let live := tailLive env s ds
  let ws := (0 :: dom).eraseDups
  let dom16 := (ws.flatMap fun v => [bits v 0 16, bits v 16 16]).eraseDups
  let regs : List (List (List (Val × Nat)) × Bool × Bool) := ds.zipIdx.map fun (d, m) =>
    let lv := live d
    match ask' (3 + 2 * m), ask' (3 + 2 * m + 1) with
    | none, none =>
      ((if lv then ws else [0]).map fun w =>
        [(.num (bits w 0 16), bits w 0 16), (.num (bits w 16 16), bits w 16 16)], false, false)
    | lo?, hi? =>
      let c0 := readChoices 2 lo? dom16
      let c1 := readChoices 2 hi? dom16
      if !lv then ([[c0.headD (.num 0, 0), c1.headD (.num 0, 0)]], false, false)
      else if c0.length ≤ 1 || c1.length ≤ 1 || c0.length * c1.length ≤ 36 then
        let ps := c0.flatMap fun a => c1.map fun b => [a, b]
        (ps, false, ps.length > 1)
      else
        let v0 := lo?.getD (.num 0)
        let v1 := hi?.getD (.num 0)
        ((ws.map fun w => [(v0, bits w 0 16), (v1, bits w 16 16)]).eraseDups, true, true)
  ((cycle [] (regs.map (·.1))).map List.flatten,
   regs.any (·.2.1) || (regs.filter (·.2.2)).length > 1)

/-- An `mma.sync`'s proposals for its four `D` elements (`choices`): those `mmaSyncOuts` gives at the lane's meeting
`mt`. An open element (D37) tries 0, 1 and each program value cut to the element's width (each 16-bit half where D is
`.f16`), `dom` reversed so that `final` outcomes come first; the four are combined by `cycle` and flagged
(`Found.opened`). Zeros stand in where a lane that supplies an operand has not met, proposed again once it has, or is
absent, where the step faults whatever they are. -/
def mmaSyncChoices (env : Env R L) (s : TState R) (elt acc : Float.Fmt) (cs : List (Src R)) (mt : Meet)
    (dom : List Nat) : List (Meet × List Nat) × Bool :=
  let x := Numerics.Key.sync elt acc env.arch
  match x.check.toOption.map fun f => mmaSyncOuts env x f (cs.map (s.num env)) mt.1 with
  | none => ([], false)
  | some none => ([(mt, [0, 0, 0, 0])], false)
  | some (some es) =>
    let w := acc.bits
    let raw := dom.reverse.flatMap fun v => (List.range (32 / w)).map fun j => bits v (w * j) w
    ((cycle 0 (es.map fun e => (e.map ([·])).getD (raw ++ [0, 1]).eraseDups)).map (mt, ·), es.any Option.isNone)

/-- The waits the search tries for a lane of a paired allocator instruction (`Env.peerWait`), a choice the model
gives each such lane: those the caller asks for, in its order (`Launch.waits`, `Runner.waitsOf`). An unpaired lane runs
on. Each lane tried doubles the programs, so a caller not seeking a hang tries none, and `grow` then keeps the stall
search open (`Found.stall`).

A wait changes no outcome and no fault, only whether a run can hang (argued, not proved). The waiting step's state and
other events are those of the step that does not wait (`dealloc_nowait_step` in `Tests/Pair.lean`). The wait is one
blocking read of the peer's allocator, an object in the `.res` space: it never races (`Exec.AtomicWith`), never reads
leftover contents, is never remote (`Exec.Remote`), and answers when it returns (`Exec.WaitsSatisfied`). Every
admission axiom and fault (`Exec.Time`, `Exec.BaseOrBefore`, `Exec.RaceAt`) uses the orders it adds (`Exec.Enables`,
`Exec.WaitRf`, causality through it) only negated. So an admitted execution of a waiting run, the wait taken out, is
one of the run that runs on, with its outcome and its faults, and a caller not seeking a hang need try no wait. -/
def peerWaits (env : Env R L) (waits : List Bool) : List Bool := if env.pair.isSome then waits else [false]

/-- The choices the search proposes for instruction `i`'s step. A read takes the value the realization gives
(`supplied`), else each program value (`dom`); a 64-bit load that reads leftover contents also tries the caller's
extra words (`leftoverWords`). An `mbarrier.arrive`'s returned state, where some line reads its destination, tries the
B300's encoding (the pending count's two's complement `2^20 - pending` at bits 43–62, T1404, T1417), then 0 and each
program value shifted to each byte and to each bit position below 64 that a program value names, flagged
(`Found.opened`); otherwise it is 0. The flag returned says whether a value the model leaves open over more than one
bit was tried only at the written values (`written`, `Found.opened`). -/
def choices (env : Env R L) (s : TState R) (syncs : BarId → Nat) (supplied : Nat → Option Val) (askI : Nat → Option Offers)
    (dom : List Nat) (i : Instr R) (leftoverWords : List Nat := []) (concrete : Bool := false)
    (waits : List Bool := [true, false]) : List (Choice i) × Bool :=
  match i with
  | .st .. | .unpack .. | .clcQuery .. | .bra _ | .brx .. | .fence _ | .mbInit .. | .mapa .. | .groupCommit _ | .asyncWait _
    | .prefetchMap _ | .exit | .trap => ([()], false)
  -- `AluOp.apply`'s value, then 0, 1 and the program's values the model admits (`AluOp.gives`)
  | .alu o _ srcs =>
    let xs := srcs.map (s.num env)
    ((o.apply xs :: 0 :: 1 :: dom).eraseDups.filter (o.gives xs), (o.unspec xs).isSome)
  | .ld _ _ k ds _ | .ldNc k ds _ => ((List.range ds.length).foldr (fun j acc =>
      let vs := if k == 8 && supplied j == some .leftover then dom ++ leftoverWords else dom
      (readChoices k (ask' j) vs).flatMap fun c => acc.map (c :: ·)) [[]], false)
  | .atom _ _ k .. => (readChoices k (ask' 0) dom, false)
  | .red _ _ _ m .. => ([(List.range m).map ask], false)
  | .test .. | .mbInval _ | .mbTx .. => ([ask 0], false)
  | .stAsync _ xs _ => ([ask (xs.length + 1)], false)
  | .cpAsync .. => ([ask 1], false)
  -- the issues, one per unit, then each unit's signal (`Env.dests`) or its read and copy (`Env.sides`)
  | .commit _ cm =>
    let n := (env.dests .cluster (cm.map (s.num env))).length
    ([(List.range n).map fun u => ask (n + u)], false)
  | .tcCp .. => let n := (env.sides.map List.length).getD 1; ([(List.range n).map fun u => ask (n + 2 * u)], false)
  -- without `.noinc`, the transaction's read, then the signal's; with it, the signal's alone (the first value unread)
  | .cpArrive inc _ => ([if inc then (ask 1, ask 2) else (.num 0, ask 1)], false)
  | .arrive _ _ d .. =>
    if (codeRegs env.code).contains d then
      let bits := (List.range 8).map (8 * ·) ++ dom.filter (· < 64)
      let hw := match ask 0 with | .mbar m => [(2 ^ 20 - m.pending) * 2 ^ 43] | _ => []
      ((hw ++ (0 :: dom).flatMap fun v => bits.map (v * 2 ^ ·)).eraseDups.map (ask 0, ·), true)
    else ([(ask 0, 0)], false)
  -- the issue, then the unit's reads and D's values (`mmaChoices`)
  | .mma k d o a aT b ix ms en => ((env.mmaOf s k d o a aT b ix ms en).map (mmaChoices env · ask' dom)).getD ([], false)
  | .waitLoop .. => ([(ask 0, ask 1)], false)
  | .spin _ _ k .. | .casSpin _ _ k .. => ((readChoices k (ask' 1) dom).map fun (w, n) => (ask 0, w, n), false)
  -- a rendezvous: the meeting, its arrival and its wait at the instance's word (`mt`), then the instruction's own
  -- reads. An arrival at a CTA barrier with no value given (a first proposal, or an event not done) reads the least
  -- phase the run allows: one past each of the thread's earlier syncs at that barrier (`syncs`, `GT.syncs`), each of
  -- whose waits returned once its phase completed (an arrival without a wait may share its phase with the next).
  -- Its wait is then for the phase it joins (`Cond.past`); the attempt recomputes the record on the value the
  -- arrival read (`GS.attempt`)
  | .bar b .. =>
    ([(mt 0, (ask' 3).getD (.bar ⟨((s.barId env b).map syncs).getD 0, 0, 0⟩), ask 4)], false)
  | .cluArrive _ | .cluWait => ([(mt 0, ask 3)], false)
  | .barWarp _ | .shfl .. | .vote .. | .redux .. | .tcWait _ | .stmatrix .. => ([mt 0], false)
  -- each lane as the offered leader, the step keeping those its mask and the launch hold; at an instance, the lane's
  -- own offer there (`Prog.Met`)
  | .elect .. => ((((mt 0).1 env.lane).elim (List.range 32) fun o => [o.arg]).map fun k => (mt 0, k), false)
  | .activemask _ => ((2 ^ env.lane.val :: dom).filter fun n => n.testBit env.lane && decide (n < 2 ^ 32), false)
  | .havoc w .. => (written dom w, decide (1 < w))
  -- a corner or bound result with a `Holds` proof (Tools/ApproxCheck.lean); a defined input with no proposal stays open
  | .approx g ftz _ srcs =>
    match srcs.mapM (s.val env) with
    | some xs => if xs.length == g.arity then ApproxCheck.approxChoices g ftz xs dom else ([], false)
    | none => ([], false)
  -- the issues, one per destination (`Env.dests`), then each destination's unit: its read, its copy, its signal and a
  -- tile load's zeros
  | .cpBulk dw sw dst src sz mb cm _ =>
    let n := (env.dests .generic (cm.map (s.num env))).length
    -- only a tile load writes zeros (`Env.copies`), so a byte copy's pairs need not be built
    let fill := match sz with
      | .bytes _ => false
      | .tile _ => ((env.copies s dw sw (s.num env dst) (s.num env src) sz).getD []).any (·.1.isNone)
    let b := (if mb.isSome then 3 else 2) + if fill then 1 else 0
    ([(List.range n).map fun u => (ask (n + b * u), ask (n + b * u + 2))], false)
  -- the issues, then each destination's write of the response and its signal. The responses tried are 0 and the
  -- program's values (`Runner.searchOf` adds the successes naming the clusters it leaves free), each with its bits
  -- outside D75's fields as the value gives them; `GS.attempt` keeps those the search's launch gives
  -- (`Launch.responds`). This is a cut of the responses. `GS.openMasks` follows the untried choices: `Found.opened`
  -- where they reach a decision, `Found.untried` where they may meet the outcome.
  | .tryCancel _ _ cm =>
    let n := (env.dests .generic (cm.map (s.num env))).length
    ((0 :: dom).eraseDups.map fun r => (r, (List.range n).map fun u => ask (n + 2 * u + 1)), false)
  -- the issue, the source's read, then each element's update and the value it reads
  | .cpReduce _ _ k _ n =>
    let m := s.num env k % 2 ^ 32 / n
    (((ask' 1).map ([·])).getD (dom.map .num) |>.map fun v =>
      (v, (List.range m).map fun j => ask (2 + j)), false)
  | .alloc _ n =>
    -- the performing lane's bases (`Env.leads`), among the size-aligned ones that fit the allocator's value read (all
    -- of them before a value is read): the least, which every B300 grant took, alone (17,760 of 17,760 requests, T835)
    -- and in pairs (2,960 of 2,960, T842; also T773, T779), other allocator histories being open; and each other base
    -- whose address (its first column) the program names (`dom`). This restricts the model's choice (D-TA) as `dom`
    -- restricts values read: a program bad only at another base is missed. Then the values the grant's read of its
    -- cells (item 4), its arrival (item 6, after the store) and its wait (item 7) take; another lane's wait for that
    -- arrival is its item 3.
    -- Paired (`Env.pair`): the even lane also reads the peer's allocator (item 4), which moves its cell read to item
    -- 5 and its arrival and wait to items 9 and 10, or 10 and 11 where it waits for the pick-up (both tried); the odd
    -- lane picks up the base its hand-over read gives (item 3), else base 0 and each base the program names, and its
    -- arrival and wait are items 6 and 7
    if env.leads then
      (((nUnits (s.num env n)).map fun k =>
        let bases := (List.range (16 / k)).map (· * k)
        if env.pair.isSome && (env.rank env.window).any (· % 2 == 1) then
          let bs := match ask' 3 with
            | some (.num m) => [m - 1]
            | _ => bases.filter fun b => b == 0 || dom.contains (32 * b)
          bs.map fun b => (mt 0, .num 0, b, .num 0, ask 6, ask 7, .num 0, false)
        else
          let p := if env.pair.isSome then 1 else 0
          let fit := bases.filter fun b => (ask' 3).all (·.fits b k) && (p == 0 || (ask' 4).all (·.fits b k))
          (fit.take 1 ++ fit.filter fun b => dom.contains (32 * b)).eraseDups.flatMap fun b =>
            (if p == 1 then [false, true] else [false]).map fun blk =>
              let a := 6 + 3 * p + (if blk then 1 else 0)
              (mt 0, ask 3, b, ask (4 + p), ask a, ask (a + 1), (if p == 1 then ask 4 else .num 0), blk)).getD [], false)
    else ([(mt 0, .num 0, 0, .num 0, .num 0, ask 3, .num 0, false)], false)
  | .setmaxnreg => ([(mt 0, ask 3)], false)
  -- the performing lane's read of its allocator, then the lane's wait for the peer's (`peerWaits`)
  | .relinquish => ((peerWaits env waits).map fun blk => (mt 0, ask 3, ask (if env.leads then 4 else 3), blk), false)
  -- the performing lane's allocator value read and free (what its cells hold), then the lane's wait for the peer's
  -- (`peerWaits`)
  | .dealloc .. => ((peerWaits env waits).map fun blk => (mt 0, ask 3, ask 4, ask (if env.leads then 5 else 3), blk), false)
  -- the issue, the rendezvous, then a read per register (`tcLdChoices`)
  | .tcLd _ ds .. => let (cs, o) := tcLdChoices (tailLive env s ds) ds ask' dom; (cs.map (mt 1, ·), o)
  | .tcSt .. => ([mt 1], false)
  -- the rendezvous, then two 2-byte reads per register (`ldMatrixChoices`)
  | .ldmatrix _ ds _ => let (cs, o) := ldMatrixChoices env s ds ask' dom; (cs.map (mt 0, ·), o)
  | .mmaSync elt acc _ _ _ cs => mmaSyncChoices env s elt acc cs (mt 0) dom
where
  ask' (j : Nat) : Option Val := if concrete then (supplied j).filter (· != .leftover) else supplied j
  ask (j : Nat) : Val := (ask' j).getD (.num 0)
  /-- A rendezvous whose meeting is the record's `j`th event: its instance, its arrival's and its wait's values read. -/
  mt (j : Nat) : Meet := ((askI j).getD fun _ => none, ask (j + 1), ask (j + 2))

/-- The steps proposed at the pc (`choices`), each with the choice it took, and whether one leaves a value open, tried
only at the written values. When a replay needs concrete reads (`concrete`), a leftover read ranges over numbers; the
extra word proposals for a leftover load still follow the original read's marker. -/
def propose (env : Env R L) (s : TState R) (syncs : BarId → Nat) (ask' : Nat → Option Val) (askI : Nat → Option Offers)
    (dom : List Nat) (leftoverWords : List Nat := []) (concrete : Bool := false) (waits : List Bool := [true, false]) :
    List (Pick R × StepOut L × TState R) × Bool :=
  match env.code[s.pc]? with
  | some (g, i) =>
    let c := if g.eval env s == some true then choices env s syncs ask' askI dom i leftoverWords concrete waits
      else ([default], false)
    (c.1.filterMap fun c => (step env s g i c).map ((⟨i, c⟩ : Pick R), ·), c.2)
  | none => ([], false)

/-- Whether an open step with no proposal is unexplored rather than stuck. Only `.approx` counts: its open flag
requires readable operands of the right arity, and every proposed choice supplies them to `stepApprox`, so an empty
open proposal leaves the step unexplored. Other open flags describe sampling even when the step faults; for example,
`.alu` can flag a zero divisor alongside an unread operand. -/
private def approxUnexplored (env : Env R L) (s : TState R) (opened : Bool) : Bool :=
  opened && match env.code[s.pc]? with
    | some (_, .approx ..) => true
    | _ => false

/-- Every proposed step is a step of the thread relation. -/
theorem propose_sound {env : Env R L} {s s' : TState R} {r : StepOut L} {p : Pick R} {syncs : BarId → Nat}
    {ask' : Nat → Option Val} {askI : Nat → Option Offers} {dom leftoverWords : List Nat} {concrete : Bool}
    {waits : List Bool} (h : (p, r, s') ∈ (propose env s syncs ask' askI dom leftoverWords concrete waits).1) :
    Valid env s r s' := by
  unfold propose at h; unfold Valid
  rcases hc : env.code[s.pc]? with _ | ⟨g, i⟩ <;> rw [hc] at h
  · simp at h
  · obtain ⟨c, -, hs⟩ := List.mem_filterMap.1 h
    obtain ⟨⟨r', s''⟩, hx, he⟩ := Option.map_eq_some_iff.1 hs
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, rfl⟩ := he
    exact ⟨c, hx⟩

/-! ## Programs of runs, judged by `Check.lean` -/

/-- A record's events in order: its own, stage by stage, then each unit's, unit by unit, with its unit's number (a
position `j` names one; a copy's source is its position in its unit's list). -/
def StepOut.items (r : StepOut L) : List ((Nat × Ev L) ⊕ (Nat × (Access L Nat .unit))) :=
  (r.own.zipIdx.flatMap fun (es, k) => es.map ((k, ·))).map Sum.inl ++
    r.unit.zipIdx.flatMap fun (bs, u) => bs.map fun b => Sum.inr (u, b)

/-- How many events a record holds. -/
def StepOut.size {L : Type} (r : StepOut L) : Nat := (r.own.map List.length).sum + (r.unit.map List.length).sum


/-! ### Renaming locations -/

section Rename

variable {L' : Type} (f : L → L')

def Ev.mapL : Ev L → Ev L'
  | .acc ⟨fp, a⟩ => .acc ⟨fp.map f, a⟩
  | .fence x => .fence x
  | .issue c => .issue c
  | .commitGroup b => .commitGroup b
  | .asyncWait d => .asyncWait d
  | .meet m o i => .meet (f m) o i
  | .exit => .exit

def Access.mapL {R : Type} {p : Perf} (a : Access L R p) : Access L' R p := ⟨a.fp.map f, a.op⟩

end Rename

/-- A location's state space as the launch lays it out (`Launch.prog`'s layout, `Found.Run.prog`). -/
def Launch.space (La : Launch R) (l : Nat) : Space :=
  if La.shared.contains l then .shared else if La.param.contains l then .param else if La.locals.contains l then .local
  else if La.tmem l then .tmem else if !La.mem l then .res else .global

/-- A location's slice width (`Space.bits`): a Tensor Memory cell's, else a byte's, as every other space's. -/
def Launch.bits (La : Launch R) (l : Nat) : Nat := (La.space l).bits

/-- Whether the search's launch gives response `r` (`Prog.Scheduled`'s first conjunct): a failure, or a success that
names a free cluster (`Launch.free`). -/
def Launch.responds (La : Launch R) (r : Nat) : Bool := match La.answer r with
  | some none => true
  | some (some c) => La.free.contains c
  | none => false

/-- Each record's cancellation in runs `runs` (thread, record, cluster): its issues' responses that cancel a cluster
(`Prog.Cancels`), one per record. -/
def Launch.cancels (La : Launch R) (runs : List (List (StepOut Nat))) : List (Nat × Nat × Nat) :=
  runs.zipIdx.flatMap fun (rs, t) => rs.zipIdx.filterMap fun (r, i) =>
    ((r.own.head?.getD []).findSome? fun | .issue (.tryCancel x) => (La.answer x).join | _ => none).map (t, i, ·)

/-- Runs `runs` are scheduled (`Prog.Scheduled`; the absent clusters' threads run nothing, and the responses are the
launch's, `responds`): no cluster is cancelled twice, and, where `complete`, every absent cluster is cancelled
(`Prog.Complete`). -/
def Launch.scheduled (La : Launch R) (runs : List (List (StepOut Nat))) (complete : Bool) : Bool :=
  let cs := (La.cancels runs).map (·.2.2)
  cs.Nodup && (!complete || La.absent.all cs.contains)

/-- Every meeting of runs `runs` reads an instance that holds every offer made at its location (`Prog.Met`, one
direction). An instance formed with the lanes present at a deadlock (`GS.stall`) fails this once a later lane offers
there. The converse is not checked: a growth that passed a deadlock may end before a mate's record of the instance it
was given. The check (`Tools/Cert.lean`) asks both directions and refuses such a run, so for a hang the search also
hands over, after its whole steps, its steps cut at each thread's wait (`GS.hangRuns`). -/
def Launch.met (La : Launch R) (runs : List (List (StepOut Nat))) : Bool :=
  let ms := runs.zipIdx.flatMap fun (rs, t) => (rs.flatMap (·.own.flatten)).filterMap fun
    | .meet m o i => (La.envs[t]?).map fun env => (env.lane, m, o, i)
    | _ => none
  ms.all fun (_, m, _, i) => ms.all fun (q, m', o, _) => m' != m || i q == some o

/-- The events done `D` of a stall of program `P` hold, for each absent cluster, a request that cancelled it.
`Prog.Hangs` asks that each thread whose events are all done has exited or a done request cancelled its cluster; in
`GS.performs` an absent cluster's threads, their code empty, end at their start, so this asks for the cancellation. -/
def Launch.cancelsDone (La : Launch R) (P : Check.Prog) (D : List Bool) : Bool :=
  La.absent.all fun c => P.rng.any fun e => D.getD e true && match P.ev e with
    | .own _ _ _ (.issue (.tryCancel x)) => (La.answer x).join == some c
    | _ => false

/-- The units of a Tensor Memory grant or free (`Step.tcStep`, `Env.span`), an allocator update on cells; `none` for
any other event. -/
def Launch.spanUnits (La : Launch R) : Ev Nat → Option Nat
  | .acc ⟨fp, .rmw _ (.alloc _ k) _ _⟩ | .acc ⟨fp, .rmw _ (.dealloc _ k) _ _⟩ => if fp.any La.tmem then some k else none
  | _ => none

/-- A grant's or free's first cell and its last unit's first cell, both lane 0's (a span's first `32·k` cells are lane
0's, `Env.span`). Two spans have the same two cells only where they are one span (one base, one extent), and two that
overlap both cover the later first cell. -/
def Launch.heads (La : Launch R) (e : Ev Nat) : List Nat :=
  match La.spanUnits e, e with
  | some k, .acc ⟨fp, _⟩ => [fp[0]?, fp[32 * (k - 1)]?].filterMap id
  | _, _ => []

/-- A grant's or free's footprint, trimmed to the cells the program keeps (`kept`). Kept are the cells another event
or a final cell touches; each span's first cell that nothing else touches, which stands for the cells only spans touch,
so that a read of a span meets their state (`Exec.Returns`); and each span's two `Launch.heads`. So spans of different
extents keep different footprints (`SameFp`, `AtomicWith`), overlapping spans share a cell, and each span keeps every
kept cell it covers (`GS.real` reads its footprint as the program's locations it covers). The other cells only spans
touch are dropped: each kept one multiplies the coherence orders a realization enumerates, and 128 lanes of up to 512
columns would number 65,536 cells a grant. This is the checker's own cut, as `dom` cuts values read: spans of
different extents may leave the dropped cells in states the kept ones do not show. -/
def Launch.trimSpan (La : Launch R) (kept : Std.HashSet Nat) (e : Ev Nat) : Ev Nat :=
  match La.spanUnits e, e with
  | some _, .acc ⟨fp, a⟩ => .acc ⟨fp.filter kept.contains, a⟩
  | _, e => e

/-- Runs `runs` with each grant's or free's footprint trimmed (`Launch.trimSpan`) to the cells their program keeps:
those another event or a final cell (`finals`) touches, each span's first cell that nothing else touches, and each
span's two `Launch.heads`. -/
def Launch.trim (La : Launch R) (runs : List (List (StepOut Nat))) (finals : List (List Nat × Nat)) :
    List (List (StepOut Nat)) :=
  let touched : Std.HashSet Nat := ((runs.flatMap (·.flatMap fun r => r.items.flatMap (Sum.elim
    (fun (_, e) => if (La.spanUnits e).isSome then [] else e.fp) (·.2.fp)))) ++ finals.flatMap (·.1)).foldl
    (·.insert ·) {}
  let kept : Std.HashSet Nat := (runs.flatMap (·.flatMap fun r => r.own.flatten.flatMap fun e =>
    La.heads e ++ (if (La.spanUnits e).isSome then (e.fp.find? (!touched.contains ·)).toList else []))).foldl
    (·.insert ·) touched
  runs.map (·.map fun r => { r with own := r.own.map (·.map (La.trimSpan kept)) })

/-- The locations the program of runs `runs` (trimmed, `Launch.trim`) keeps (`Launch.prog`): those its events and the
final cells touch, in order. -/
def Launch.keep (runs : List (List (StepOut Nat))) (finals : List (List Nat × Nat)) : List Nat :=
  ((runs.flatMap (·.flatMap fun r => r.items.flatMap (Sum.elim (·.2.fp) (·.2.fp)))) ++
    finals.flatMap (·.1)).mergeSort.eraseReps

/-- The numbered program of one run per thread, with each event's number and each location's. The program keeps only
the locations its events and the final cells touch, renumbered in order (`Launch.keep`), with a grant's or free's cells
trimmed (`Launch.trim`). -/
def Launch.prog (La : Launch R) (runs : List (List (StepOut Nat))) (finals : List (List Nat × Nat)) :
    Check.Prog × (Nat → Nat → Nat → Nat) × (Nat → Nat) :=
  let runs := La.trim runs finals
  let keep := Launch.keep runs finals
  let nKeep := keep.length
  let ixMap : Std.HashMap Nat Nat := keep.zipIdx.foldl (fun m (l, i) => m.insert l i) {}
  let ix : Nat → Nat := fun l => ixMap.getD l nKeep
  let sizes := runs.map fun rs => (rs.map StepOut.size).sum
  -- `abs t i j`: the locations' initial values, the runs of the threads before `t`, the records before `i`, then `j`
  let bases := (sizes.scanl (· + ·) nKeep).toArray
  let offs := (runs.map fun rs => (rs.scanl (fun a r => a + r.size) 0).toArray).toArray
  let abs : Nat → Nat → Nat → Nat := fun t i j =>
    bases.getD (min t runs.length) 0 + ((offs[t]?).map fun a => a.getD (min i (a.size - 1)) 0).getD 0 + j
  let evs : List (Event NatIds Nat) := (List.range runs.length).flatMap fun t =>
    let rs := runs.getD t []
    (List.range rs.length).flatMap fun i =>
      let r := rs.getD i ⟨[], []⟩
      let n := (r.own.map List.length).sum
      r.items.map fun
        | .inl (k, e) => .own t i k (e.mapL ix)
        | .inr (u, b) => .unit (abs t i u) (match b.mapL ix with
          | ⟨fp, .copy s⟩ => ⟨fp, .copy (abs t i (n + ((r.unit.take u).map List.length).sum + s))⟩
          | b' => b')
  (({ evs := (keep.zipIdx.map (fun (l, k) => (Event.init k (La.init l) : Event NatIds Nat)) ++ evs).toArray,
      locs := nKeep, ctas := La.ctas.toArray, tids := (La.envs.map (·.tid)).toArray, clu := La.clu,
      home := (keep.map La.home).toArray,
      shared := (keep.zipIdx.filter fun (l, _) => La.space l == .shared).map (·.2),
      param := (keep.zipIdx.filter fun (l, _) => La.space l == .param).map (·.2),
      locals := (keep.zipIdx.filter fun (l, _) => La.space l == .local).map (·.2),
      res := (keep.zipIdx.filter fun (l, _) => La.space l == .res).map (·.2),
      tmem := (keep.zipIdx.filter fun (l, _) => La.space l == .tmem).map (·.2),
      answer := La.answer } : Layout).prog, abs, ix)

/-- Each event of the numbered program of runs `runs` with `locs` locations (`Launch.prog`'s order) by its position
(`Name`): a location's initial value by the location, a thread's event by thread, record, stage or unit, and index. -/
def Launch.names (runs : List (List (StepOut Nat))) (locs : Nat) : Array (Name Nat Nat) :=
  ((List.range locs).map Name.init ++ runs.zipIdx.flatMap fun ((rs, t) : List (StepOut Nat) × Nat) =>
    rs.zipIdx.flatMap fun ((r, i) : StepOut Nat × Nat) =>
      r.own.zipIdx.flatMap (fun ((es, k) : List (Ev Nat) × Nat) => (List.range es.length).map (Name.own t i k)) ++
        r.unit.zipIdx.flatMap fun ((bs, u) : List (Access Nat Nat .unit) × Nat) =>
          (List.range bs.length).map (Name.unit t i u)).toArray

/-- Each pair of a sequence's elements in its order. -/
def pairsOf (xs : List Nat) : List (Nat × Nat) := xs.zipIdx.flatMap fun (a, i) => (xs.drop (i + 1)).map (a, ·)

/-- Realization `W` of program `Q`, handed over with each thread's steps (`Found.Run`). `Q` is the numbered program of
runs `runs` (`Launch.prog`) or its events done (`Check.Prog.sub`); its event `e` is that program's event `ev[e]`. -/
def Found.Run.of (La : Launch R) (runs : List (List (StepOut Nat))) (finals : List (List Nat × Nat)) (Q : Check.Prog)
    (ev : List Nat) (W : Wit) (steps : List (List (Pick R))) : Found.Run R :=
  let nm := Launch.names runs Q.locs
  let nameOf := fun e => nm.getD (ev.getD e e) (.init 0)
  { La, finals, keep := Launch.keep (La.trim runs finals) finals, steps,
    rf := Q.rng.flatMap fun b => if Q.reads b && !Q.isInit b then
      (Real.srcs Q W.R b).map fun (l, w) => (nameOf w, l, nameOf b) else [],
    co := (W.R.co.toList.flatMap pairsOf).eraseDups.map fun (a, b) => (nameOf a, nameOf b),
    sc := (pairsOf W.R.sc).map fun (a, b) => (nameOf a, nameOf b) }

/-- The outcome's conditions over a program: thread `t`'s memory loads and atomics read `pat` in program order, one
answer per instruction (a recognized loop's read is its exiting one; a vector load's answer is its elements' values,
little-endian), and each final cell holds its value. -/
def outcome (mem : Nat → Bool) (runs : List (List (StepOut Nat))) (abs : Nat → Nat → Nat → Nat)
    (reads : List (Nat × List (Option Nat))) (finals : List (List Nat × Nat)) : Option (List Out) := do
  let rd ← reads.mapM fun (t, pat) => do
    let answers : List (List (Nat × Nat × Nat)) := (runs.getD t []).zipIdx.filterMap fun (r, i) =>
      let its := r.items.zipIdx
      let spins := its.filterMap fun (x, j) => match x with
        | .inl (_, .acc ⟨fp, .read _ (.wait (.cmp ..)) _⟩) | .inl (_, .acc ⟨fp, .rmw _ _ (some (.wait (.cmp ..))) _⟩) =>
          if fp.any mem then some (abs t i j, 0, 8 * fp.length) else none
        | _ => none
      let lds := its.filterMap fun (x, j) => match x with
        | .inl (_, .acc ⟨fp, .read _ .ret _⟩) | .inl (_, .acc ⟨fp, .nc _⟩) =>
          if fp.any mem then some (abs t i j, 8 * fp.length) else none
        | .inl (_, .acc ⟨fp, .rmw _ u (some .ret) _⟩) | .inl (_, .acc ⟨fp, .rmw _ u none _⟩) =>
          if (u matches .atom .. | .cas ..) && fp.any mem then some (abs t i j, 8 * fp.length) else none
        | _ => none
      let offs := (lds.foldl (fun (acc, o) (e, b) => (acc ++ [(e, o, b)], o + b)) (([] : List (Nat × Nat × Nat)), 0)).1
      if !spins.isEmpty then some spins else if lds.isEmpty then none else some offs
    if answers.length != pat.length then none
    pure ((answers.zip pat).flatMap fun (es, o) => match o, es with
      | none, _ => []
      | some v, [(e, _, _)] => [Out.rd e v]
      | some v, es => es.map fun (e, off, b) => Out.rd e (v / 2 ^ off % 2 ^ b))
  pure (rd.flatten ++ finals.map fun (l, v) => Out.fin l v)

/-! ## Growing one execution (`grow`)

This is the search `evtchk` runs. Like a stateless model checker, it grows one execution at a time from the initial
state, so it never guesses a value read or a meeting's instance and never forms a product of the lanes' runs.

* **A step** runs `propose` (`choices` through the model's `step`, so `propose_sound` holds of it) first with no value
  given, which yields the record's items and their footprints (`StepOut.items`), then again with each read's value. A
  read takes the value the latest writes at its bytes give (`GW.assemble`, as `Real.assembleOf`), its own record's
  earlier items included, or the realization's value when the growth replays one (below). A choice no write fixes (an
  allocation's base, an open register value, leftover contents) branches over `choices`' proposals, depth first.
* **A meeting** is formed, never guessed. A lane whose next record meets at `m` waits there. Once every thread of its
  warp is at `m`, has exited or is stuck, they step on the instance of their offers, one instance for each offer the
  lowest lane can make (`elect.sync`'s leader, `GS.fire`). When lanes wait at meetings that never complete (two lanes at
  different meetings) and nothing else can move, a meeting forms with the lanes present, so that the lanes' later
  events, which `Exec.HangAt`'s waits read, enter the program. That program is judged by the stall search alone, except
  that a lane the meeting leaves stuck has its prefix (`ended`) judged as any stuck thread's is.
* **The first stuck thread** (one with no valid step) splits the growth: one copy ends there and is grown first, and
  the other goes on. In the ended copy, a thread inside a record (a rendezvous whose arrival is in memory and whose wait
  is not answered) completes it where memory answers the wait; a stuck thread does nothing, and no record begins.
  `Prog.Undefined`'s runs consist of whole records, and completing the record puts in the program the arrival another
  thread's record read. The ended copy is a program judged: `Prog.Undefined` holds where an admitted realization is an
  execution of its runs (`GS.runsOn`). A later stuck thread's prefix can show it too.
* **A blocking read** (`Op.blocks`) whose value does not answer leaves its thread waiting: the record's earlier items
  are in memory (a rendezvous's arrival before its wait), and the rest wait until the latest value answers. Threads
  step lowest first. When none can, the waiting read that began first is forced: its value is left to the step's
  proposals (`choices`), so the program holds the wait, and only where no proposal gives a step does it take its
  latest value. The program so grown is judged as any program is, by its realizations and its stall search. Where
  lanes also wait at a meeting, that meeting formed with the lanes present is grown as well, since a forced value may
  bring a lane to it from another line, where it faults.
* **Programs.** A finished execution is a program, judged by `Check.lean` alone (`Prog.Admitted`, `Wit.faults`,
  `Prog.holds`, `Prog.hangs`). An admitted realization is an execution of the program when each thread's records,
  re-stepped on its values, give the program's records back (`GS.runsOn`, `Prog.Executes`). Every other reads-from comes
  from the judge. Each admitted realization's values are replayed: the execution is regrown with them, each value used
  while the thread's records keep the program's footprints (so a meeting that a value shifts is matched by location, not
  by step index), and the programs so grown are judged in turn. So a later write's value reaches a read (load
  buffering) through a realization.
* **Speculation** reaches writes that no program grown so far makes, as in a cycle of reads-from that feeds control
  flow or a written value, which the model admits. Each judged program is regrown with each read that took a number
  taking each other value that one more write of a program value would give it (`placed`: `dom`'s values at each width
  the program writes there, at each aligned offset). Reads of one thread tested together are speculated together
  (`GS.alters`). A program so grown is judged where its writes can give that value, or where it differs in an event or
  in a value a read looks at (`GS.differs`). Not speculated: a read of a parameter's bytes, which no instruction writes
  (D-PWIN), and a read the program was grown speculating, at a value none of its writes gives.

**What it does not try.** Values outside `placed`'s: a value composed of several writes' values, except through a
realization (so not one more write over a speculated value no write gives); a value computed from another, as `2p`
from `p`, except through a realization, such as one of a program grown speculating a read (never for a parameter's
bytes); a vector store's element written alone over the old value; and values not built from `dom`. Nor does it try
the open values `choices` does not propose; `Found.opened` reports where they are read.
-/

/-- A position in the runs: thread, record, item (`StepOut.items`). -/
abbrev Pos := Nat × Nat × Nat

/-- A write of a grown execution: its position (`none`: a location's initial value), footprint and value. -/
structure GW where
  src : Option Pos
  fp : List Nat
  v : Val

/-- A record's item (`StepOut.items`): an own event with its stage, or a unit's work with its unit's number. -/
abbrev Item := (Nat × Ev Nat) ⊕ (Nat × (Access Nat Nat .unit))

instance : Inhabited Item := ⟨.inr (0, ⟨[], .write .weak 0⟩)⟩

def Item.fp : Item → List Nat := Sum.elim (·.2.fp) (·.2.fp)

/-- The item reads; `choices` takes its value at the item's position (`ask'`). -/
def Item.reads : Item → Bool
  | .inl (_, .acc a) => a.op.reads
  | .inr (_, a) => a.op.reads
  | _ => false

/-- The item writes. -/
def Item.writes : Item → Bool
  | .inl (_, .acc a) => a.op.writes
  | .inr (_, a) => a.op.writes
  | _ => false

/-- The item updates data (`Upd.atom`, `Upd.cas`): the value it writes combines what it reads with its operands. -/
def Item.updates : Item → Bool
  | .inl (_, .acc ⟨_, .rmw _ (.atom ..) _ _⟩) | .inr (_, ⟨_, .rmw _ (.atom ..) _ _⟩)
  | .inl (_, .acc ⟨_, .rmw _ (.cas ..) _ _⟩) | .inr (_, ⟨_, .rmw _ (.cas ..) _ _⟩) => true
  | _ => false

/-- The item's blocking access (`Op.blocks`). -/
def Item.wait? : Item → Option (Op Empty .thread)
  | .inl (_, .acc ⟨_, a⟩) => if a.blocks then some a else none
  | _ => none

/-- The value the item writes, having read `v`, with `src` giving a copy's source reads (as `Check.wvOf`). -/
def Item.wv (v : Val) (src : Nat → Val) : Item → Option Val
  | .inl (_, .acc ⟨_, .write _ n⟩) | .inr (_, ⟨_, .write _ n⟩) => some (.num n)
  | .inl (_, .acc ⟨_, .fresh c⟩) => some (.mbar (MbState.fresh c.1))
  | .inl (_, .acc ⟨_, .rmw _ u _ _⟩) | .inr (_, ⟨_, .rmw _ u _ _⟩) => some (Check.updVal u v)
  | .inr (_, ⟨_, .copy s⟩) => some (src s)
  | _ => none

/-- The value a read of footprint `fp` takes from the writes `ws` its locations last got, in order (as
`Real.assembleOf`; `fill` for an operand's read). -/
def GW.assemble (bits : Nat → Nat) (fp : List Nat) (ws : List GW) (fill : Bool := false) : Val :=
  match ws.find? (·.v.obj) with
  | some w => w.v
  | none =>
    let big := ws.foldl
      (fun m u => match u.src with
        | some p => if m.contains p || (u.fp.drop 32).isEmpty then m else
          m.insert p (u.fp.zipIdx.foldl (fun h (x, j) => h.insertIfNew x j) ({} : Std.HashMap Nat Nat))
        | none => m) ({} : Std.HashMap Pos (Std.HashMap Nat Nat))
    let pos (u : GW) (l : Nat) : Nat := match u.src.bind big.get? with
      | some h => match h.get? l with | some j => j | none => u.fp.length
      | none => u.fp.idxOf l
    let parts := (fp.zip ws).map fun (l, w) => (bits l, w.v.part (bits l) (pos w l))
    if parts.all (·.2.isSome) || fill && parts.any (·.2.isSome) then
      .num (parts.foldr (fun (b, x) acc => x.getD (2 ^ b - 1) + 2 ^ b * acc) 0)
    else .leftover

/-- A thread of a grown execution: its state and records, and its next record, taken in part. For that record it holds
the values fixed for its items (`vals`, `choices`' `ask'`) and their sources (`srcs`), the instance it met (`inst`),
how many of its items are in memory (`held`), and the meeting it waits at (`at?`: the location and the offers its
proposals make there, its own first). A waiting thread holds the memory version at which its blocking read last failed
to answer (`blocked`) and when it began waiting (`since`). For an unrecognized loop it holds the states it passed since
memory's bytes last changed (`seen`, at the count `seenAt` of `GS.news`) and the writes made by then (`seenVer`, of
`GS.ver`). It also records whether no step is valid (`stuck`) and whether its records keep the replayed program's
(`track`). -/
structure GT (R : Type) where
  s : TState R
  recs : Array (StepOut Nat) := #[]
  /-- Each record's items' sources, byte by byte (`none`: the initial value), where a read took the latest writes. -/
  rfs : Array (Array (List (Option Pos))) := #[]
  /-- Each record's items' values read (`none`: the item reads nothing), and the state it stepped from. -/
  rvs : Array (Array (Option Val)) := #[]
  sts : Array (TState R) := #[]
  vals : Array (Option Val) := #[]
  srcs : Array (List (Option Pos)) := #[]
  inst : Option Offers := none
  held : Nat := 0
  at? : Option (Nat × List Offer) := none
  blocked : Option Nat := none
  /-- While `blocked`, the record's items as last proposed on `vals` (`GS.attempt`): the proposal's inputs are unchanged
  until the thread steps, so they are not proposed again at each change of memory. -/
  its : Array Item := #[]
  since : Nat := 0
  seen : List (TState R) := []
  seenAt : Nat := 0
  seenVer : Nat := 0
  stuck : Bool := false
  track : Bool := true

instance : Inhabited (GT R) := ⟨{ s := {} }⟩

/-- How many of the thread's first `k` records sync at CTA barrier `id`: those waiting at the barrier's word for a
phase (`Step.barEvs`). Each is past a phase that completed, which `choices` uses for an arrival's first proposal. -/
def GT.syncs (env : Env R Nat) (gt : GT R) (k : Nat) (id : BarId) : Nat :=
  ((gt.recs.toList.take k).filter fun r => r.own.any fun es => es.any fun e => match e with
    | .acc ⟨[l], .read _ (.wait (.past _)) _⟩ => l == env.bar id
    | _ => false).length

/-- A grown execution: its threads, each location's latest write, every write so far, how many writes entered memory
(`ver`) and how many of them changed its bytes (`news`), whether a step left a value open (`Found.opened`), and
whether the growth ended here (`ended`, a stuck thread's prefix). -/
structure GS (R : Type) where
  th : Array (GT R)
  mem : Std.HashMap Nat GW := {}
  ws : Array GW := #[]
  ver : Nat := 0
  news : Nat := 0
  opened : Bool := false
  ended : Bool := false
  /-- A thread was held at a poll that writes back what it read (`GS.next`, `Found.polled`). `held`: the growth ended
  there with nothing else to move, so it is no program. -/
  polled : Bool := false
  held : Bool := false
  /-- A meeting formed without all its lanes, passing a deadlock: the program is for the stall search alone, unless it
  is `ended` and its meetings read their instances (`Launch.met`). -/
  stall : Bool := false
  /-- The speculated reads it was grown from (thread, record, item, value), which the replays of its realizations that
  only explore keep (`grow`). -/
  spec : List (Nat × Nat × Nat × Val) := []
  /-- Each location's writes in the order they entered memory, the `fence.sc`s in order, and whether every value read
  came from memory, not from a replayed realization, so that these and the reads' sources realize the program. -/
  co : Std.HashMap Nat (Array Pos) := {}
  scs : Array Pos := #[]
  known : Bool := true

instance : Inhabited (GS R) := ⟨{ th := #[] }⟩

/-- A program to replay: its runs and the values its realization reads, by thread, record and item. -/
structure Replay where
  runs : Array (Array (StepOut Nat))
  val : Nat → Nat → Nat → Option Val
  /-- The speculated reads' values (thread, record, item, value), kept by the programs grown from them (`GS.spec`). -/
  spec : List (Nat × Nat × Nat × Val) := []

/-- Replay `rp` with the speculated values `σ` (thread, record, item, value) read where they speculate; the programs
it grows keep them (`GS.spec`). -/
def Replay.keeping (rp : Replay) (σ : List (Nat × Nat × Nat × Val)) : Replay :=
  { rp with spec := σ, val := fun t i j =>
      ((σ.find? fun (t', i', j', _) => t' == t && i' == i && j' == j).map (·.2.2.2)) <|> rp.val t i j }

/-- What a thread's attempt to step did. -/
inductive Att (R : Type)
  | steps (alts : List (GS R))
  | waits (g : GS R)
  | gap (why : String)

section Grow

variable (La : Launch R) (dom : List Nat)

def GS.look (g : GS R) (fp : List Nat) (fill : Bool := false) : Val :=
  GW.assemble La.bits fp (fp.map fun l => (g.mem.get? l).getD ⟨none, [l], La.init l⟩) fill

def GS.srcsOf (g : GS R) (fp : List Nat) : List (Option Pos) := fp.map fun l => (g.mem.get? l).bind (·.src)

/-- Commit items `j ∈ [a, b)` of `its`, record `i` of thread `t`: each write enters memory and coherence, its value
computed from the values read `vals` (a copy's source is its position among its unit's items, `StepOut.items`), and a
`fence.sc` enters the Fence-SC order. -/
def GS.commit (g : GS R) (t i : Nat) (its : Array Item) (a b : Nat) (vals : Array (Option Val)) : GS R :=
  (List.range (b - a)).foldl (fun g k =>
    let j := a + k
    match its[j]? with
    | some (.inl (_, .fence (.thread .sc _))) => { g with scs := g.scs.push (t, i, j) }
    | some it =>
      let unit := its.findIdx fun x => match x, it with | .inr (u, _), .inr (u', _) => u == u' | _, _ => false
      match Item.wv ((vals[j]?).join.getD (.num 0)) (fun s => (vals[unit + s]?).join.getD (.num 0)) it with
      | some w =>
        let fp := Item.fp it
        -- whether the write leaves memory's bytes as they were (`news`): a number, each slice the latest write's there
        let big := fp.foldl (fun m l => match (g.mem.get? l).bind fun x => x.src.map (·, x.fp) with
          | some (p, ufp) => if m.contains p || (ufp.drop 32).isEmpty then m else
            m.insert p (ufp.zipIdx.foldl (fun h (y, idx) => h.insertIfNew y idx) ({} : Std.HashMap Nat Nat))
          | none => m) ({} : Std.HashMap Pos (Std.HashMap Nat Nat))
        let same := fp.zipIdx.all fun (l, k) =>
          let bw := La.bits l
          (w.part bw k).isSome && ((g.mem.get? l).map fun x =>
            let pos := match x.src.bind big.get? with
              | some h => match h.get? l with | some j => j | none => x.fp.length
              | none => x.fp.idxOf l
            x.v.part bw pos == w.part bw k).getD false
        { g with mem := fp.foldl (fun m l => m.insert l ⟨some (t, i, j), fp, w⟩) g.mem, ver := g.ver + 1,
                 news := if same then g.news else g.news + 1,
                 ws := g.ws.push ⟨some (t, i, j), fp, w⟩,
                 co := fp.foldl (fun c l => c.insert l (((c.get? l).getD #[]).push (t, i, j))) g.co }
      | none => g
    | none => g) g

def GS.exited (g : GS R) (t : Nat) : Bool := match La.envs[t]?, g.th[t]? with
  | some env, some gt => (env.code[gt.s.pc]?).isNone
  | _, _ => true

/-- A hang found at the events done `D` of program `P` of runs `runs`, with waiting events `waits` and realization `W`
of the events done (`Prog.sub`), handed to the check with each thread's steps (`Found.Claim.hang`). Each waiting event
is tried on the value its coherence-last writes give (`Prog.lastVal`), or, on leftover contents, on the numbers
`someAnswers` tries. -/
def Found.hangRun (La : Launch R) (runs : List (List (StepOut Nat))) (finals : List (List Nat × Nat)) (P : Check.Prog)
    (D : List Bool) (waits : List (Nat × Nat)) (W : Wit) (steps : List (List (Pick R))) :
    List Found.Claim × Found.Run R :=
  let nm := Launch.names runs P.locs
  let ev := P.rng.filter (D.getD · true)
  let Q := P.sub D
  let nameOf := fun e => nm.getD e (.init 0)
  ([.hang (ev.map nameOf) (waits.flatMap fun (_, b) => match P.lastVal Q W b, P.G.acc? b with
      | some .leftover, some a => (Check.probes a.2).map fun v => (nameOf b, .num v)
      | some v, _ => [(nameOf b, v)]
      | none, _ => [])],
    Found.Run.of La runs finals Q ev W steps)


end Grow

section Grow

variable (La : Launch R) (dom : List Nat)

/-- Thread `t`'s attempt to step. With `force`, a waiting read whose latest value does not answer is forced: its value
is left to the step's proposals, and only where none gives a step does it take its latest value. -/
def GS.attempt (rp : Option Replay) (g : GS R) (t : Nat) (force : Bool) : Att R := Id.run do
  let some env := La.envs[t]? | return .gap "no thread"
  let some gt := g.th[t]? | return .gap "no thread"
  let dom' := if dom.isEmpty then [0] else dom
  let askI := fun (_ : Nat) => gt.inst
  -- the first thread with no valid step: one copy ends there (`ended`: its prefix, with the records begun completed,
  -- is judged, `Prog.Undefined`; a later stuck thread's prefix can show it too). That copy is grown first, so a bound
  -- or gap the other copy meets as it goes on loses no undefined prefix
  let g₁ := { g with th := g.th.set! t { gt with stuck := true } }
  let stuck := Att.steps (if g.th.any (·.stuck) then [g₁] else [{ g₁ with ended := true }, g₁])
  let noStep := fun opened =>
    if approxUnexplored env gt.s opened then Att.gap "no approximate result found" else stuck
  let syncs := gt.syncs env gt.recs.size
  let propsOn := fun (vals : Array (Option Val)) =>
    propose env gt.s syncs (fun j => (vals[j]?).join) askI dom' La.leftoverWords (waits := La.waits)
  -- a thread blocked at a read takes the items it was last proposed (`GT.its`)
  let (props, opened) := if gt.blocked.isSome && !gt.its.isEmpty then ([], false) else
    let (ps, opened) := propsOn gt.vals
    (ps.map (·.2), opened)
  let its ← if gt.blocked.isSome && !gt.its.isEmpty then pure gt.its else
    let some (r0, _) := props.head? | return noStep opened
    pure r0.items.toArray
  -- a meeting not yet formed: wait at it, with every offer the proposals make there (`elect.sync`'s leader)
  if gt.inst.isNone then
    let offer := fun (r : StepOut Nat) =>
      r.items.findSome? fun (x : Item) => match x with | .inl (_, .meet m o _) => some (m, o) | _ => none
    match props.head?.bind fun (r0, _) => offer r0 with
    | some (m, _) =>
      let os := (props.filterMap fun (r, _) => (offer r).bind fun (m', o) => if m' == m then some o else none).eraseDups
      return .waits { g with th := g.th.set! t { gt with at? := some (m, os) } }
    | none => pure ()
  -- the replayed program's values for this record, where the thread keeps the program's footprints
  let i := gt.recs.size
  let hint : Nat → Option Val := match rp with
    | some rp =>
      if gt.track && (((rp.runs[t]?).bind (·[i]?)).map fun r => r.items.map Item.fp) == some (its.toList.map Item.fp)
      then rp.val t i else fun _ => none
    | none => fun _ => none
  let mut vals := gt.vals ++ Array.replicate (its.size - gt.vals.size) none
  let mut srcs := gt.srcs ++ Array.replicate (its.size - gt.srcs.size) []
  let mut known := g.known
  -- memory with the record's earlier items. The record is recomputed on the values fixed so far before a blocking
  -- item is tested or a write made: its condition may read them (a CTA barrier's wait is for the phase its arrival
  -- read), and so may its footprint (a grant's cells are at the base the allocator's value read gives)
  let mut h := g
  let mut its := its
  let mut dirty := false
  let mut forced : Option (Nat × Val) := none
  for j in [gt.held:its.size] do
    if dirty && ((Item.wait? its[j]!).isSome || Item.writes its[j]!) then
      if let some (_, r, _) := (propsOn vals).1.head? then
        its := r.items.toArray
      dirty := false
    let it := its[j]!
    if Item.reads it && (vals[j]!).isNone then
      let v := (hint j).getD (h.look La (Item.fp it) (it matches .inr _))
      if (hint j).isSome then known := false else srcs := srcs.set! j (h.srcsOf (Item.fp it))
      dirty := true
      match Item.wait? it with
      | some a =>
        if (hint j).isNone && !(a.withVal v).answers then
          if force then
            -- forced: the value is left to `choices` (one that answers), so the program holds the wait
            forced := some (j, v)
            known := false
            srcs := srcs.set! j []
            break
          let since := if gt.blocked.isSome then gt.since else h.ver
          let gt' := { gt with vals := vals, srcs := srcs, held := j, blocked := some h.ver, since := since, its := its }
          return .waits { h with th := h.th.set! t gt', known := known }
      | none => pure ()
      vals := vals.set! j (some v)
    h := GS.commit La h t i its j (j + 1) vals
  let (cs, o) := propsOn vals
  let cs := cs.map Prod.snd
  -- a forced wait no value of `dom` answers takes its latest value
  let (cs, o, vals₁) := match forced with
    | some (j, v) =>
      if cs.isEmpty then
        let vals' := vals.set! j (some v)
        let (cs', o') := propsOn vals'
        (cs'.map Prod.snd, o', vals')
      else (cs, o, vals)
    | none => (cs, o, vals)
  if cs.isEmpty then return noStep o
  -- `Prog.Scheduled` excludes two records cancelling one cluster in every extension of this prefix.
  let response := fun (r : StepOut Nat) => (r.own.head?.getD []).findSome? fun
    | .issue (.tryCancel x) => some x
    | _ => none
  let cs := if cs.any (fun (r, _) => (response r).isSome) then
      let taken := (La.cancels (g.th.toList.map (·.recs.toList))).map (·.2.2)
      let cs := cs.filter fun (r, _) => (response r).all fun x =>
        La.responds x && (La.answer x).join.all (!taken.contains ·)
      -- A bound can still stop the search before the failure alternatives.
      let (success, fail) := cs.partition fun (r, _) => ((response r).bind fun x => (La.answer x).join).isSome
      success ++ fail
    else cs
  -- the value a record's own access read at item `j` (a forced wait's, `choices`')
  let valsOf : StepOut Nat → Array (Option Val) := fun r => match forced with
    | some (j, _) => if (vals₁[j]?).join.isSome then vals₁ else
        vals₁.set! j ((r.items[j]?).bind fun (it : Item) => match it with | .inl (_, .acc ⟨_, a⟩) => a.rv? | _ => none)
    | none => vals₁
  -- a replay takes the replayed program's own record where a choice gives it (an open value no read fixes)
  let cs := match rp, gt.track with
    | some rp, true => match (rp.runs[t]?).bind (·[i]?) with
      | some r₀ => let m := cs.filter fun (x : StepOut Nat × TState R) => x.1.erase == r₀.erase; if m.isEmpty then cs else m
      | none => cs
    | _, _ => cs
  return .steps (cs.map fun (r, s') =>
    let vs := valsOf r
    let its' := r.items.toArray
    -- a read that the record taken places elsewhere than the proposal its value was read on (an allocation's base,
    -- `choices`) takes its sources where it reads, in memory as its record's earlier items leave it
    let srcs := srcs.mapIdx fun j ss => match its[j]?, its'[j]? with
      | some x, some y => if ss.isEmpty || Item.fp x == Item.fp y then ss
        else (GS.commit La g t i its' gt.held j vs).srcsOf (Item.fp y)
      | _, _ => ss
    let g' := GS.commit La g t i its' gt.held its'.size vs
    let tr := gt.track && match rp with
      | some rp => ((rp.runs[t]?).bind (·[i]?)).map (·.items.map Item.fp) == some (r.items.map Item.fp)
      | none => true
    let (seen, at', av) := if g'.news == gt.seenAt then (gt.s :: gt.seen, gt.seenAt, gt.seenVer) else ([], g'.news, g'.ver)
    { g' with th := g'.th.set! t { s := s', recs := gt.recs.push r, rfs := gt.rfs.push srcs, rvs := gt.rvs.push vs,
                                   sts := gt.sts.push gt.s, seen := seen,
                                   seenAt := at', seenVer := av, track := tr },
              opened := g.opened || o, known := known })

/-- The lane of each thread. -/
def laneOf (t : Nat) : Nat := ((La.envs[t]?).map (·.lane.val)).getD 0

/-- The meeting at `m` of the threads of `w` waiting there, one growth for each instance. Each lane gives its own
offer, except the lowest lane, whose offer is `elect.sync`'s leader: there is one instance per offer it can make. -/
def GS.fire (g : GS R) (w : List Nat) (m : Nat) : List (GS R) :=
  let here := w.filter fun u => ((g.th[u]?).bind (·.at?)).map (·.1) == some m
  let offers : Array (Option Offer) := here.foldl (fun a u => match (g.th[u]?).bind (·.at?) with
    | some (_, o :: _) => a.set! (laneOf La u) (some o)
    | _ => a) (Array.replicate 32 none)
  let lead := here.foldl (fun b u => match b with
    | some v => if laneOf La u < laneOf La v then some u else some v
    | none => some u) none
  let os := ((lead.bind fun u => (g.th[u]?).bind (·.at?)).map (·.2)).getD []
  let firsts := if os.isEmpty then [offers] else os.map fun o => offers.set! (lead.elim 0 (laneOf La)) (some o)
  firsts.map fun offers =>
    let ins : Offers := fun q => offers.getD q.val none
    { g with th := here.foldl (fun th u => th.modify u fun gu => { gu with at? := none, inst := some ins }) g.th }

/-- Thread `t`'s meeting is complete: every thread of its warp (`w`) waits at it, has exited or is stuck. -/
def GS.ready (g : GS R) (w : List Nat) (t : Nat) : Option Nat :=
  match (g.th[t]?).bind (·.at?) with
  | some (m, _) =>
    if w.all fun u => g.exited La u ||
        ((g.th[u]?).map fun gu => gu.stuck || gu.at?.map (·.1) == some m).getD true then some m else none
  | none => none

/-- One move of the scheduler, or `none` once every thread has exited or is stuck. The lowest thread that can step
does. When none can, a complete meeting forms; else the waiting read that began first is forced (`GS.attempt`); else,
at a deadlock (lanes wait at meetings that never complete), a meeting forms with the lanes present, so that the lanes'
later events, which the stall search reads (`Exec.HangAt`'s waits), enter the program. In a stuck thread's prefix
(`ended`) only a thread inside a record steps, and it is never forced.

A thread back at a state it passed, with no write since that changed memory's bytes (`news`), waits for one that does.
With no write at all in between, this holds a poll by loads; where nothing else can move and such a poll is held, the
growth stops with a gap. Where writes did pass (a poll that writes back what it read, such as `atom.add …, 0`), the
growth is marked (`polled`), and the cut rests on that mark alone. The rounds not taken, more of them between two
changes of memory, add writes later in program order than the kept round's, which a realization may let a read take
or a race reach where the kept round's writes do not; so the verdict says it did not try them (`Found.polled`). Where
only such polls are held and nothing else can move (a replayed round wrote back an older value as the latest), the
growth ends as no program (`held`), under the same mark. -/
def GS.next (rp : Option Replay) (fuel : Nat) (warps : Array (List Nat)) (g : GS R) : Option (Att R) := Id.run do
  let n := La.envs.length
  -- a stuck thread's prefix: a thread inside a record, not stuck, completes it where memory answers its wait, and
  -- one whose warp meeting has formed takes its record, with the offer the other lanes' records name (`Prog.Met`).
  -- None begins another
  if g.ended then
    for t in [0:n] do
      let gt := g.th[t]!
      if gt.stuck || gt.blocked.isNone && gt.inst.isNone || gt.blocked == some g.ver then continue
      return some (g.attempt La dom rp t false)
    return none
  if g.held then return none
  let rs := fun (t : Nat) => ((La.envs[t]?).map (codeRegs ·.code)).getD []
  let live := fun (t : Nat) (gt : GT R) => !g.exited La t && !gt.stuck && gt.at?.isNone
  let spins := fun (t : Nat) (gt : GT R) => gt.seenAt == g.news && gt.seen.any (TState.same (rs t) · gt.s)
  let pol := (List.range n).any fun t => let gt := g.th[t]!; gt.seenVer != g.ver && live t gt && spins t gt
  let g := if pol then { g with polled := true } else g
  for t in [0:n] do
    let gt := g.th[t]!
    if !live t gt || gt.blocked == some g.ver || spins t gt then continue
    if gt.recs.size ≥ fuel then return some (.gap "run bound")
    match g.attempt La dom rp t false with
    | .waits g' => return some ((g'.ready La (warps.getD t []) t).elim (.waits g') fun m => .steps (g'.fire La (warps.getD t []) m))
    | a => return some a
  for t in [0:n] do
    if let some m := g.ready La (warps.getD t []) t then return some (.steps (g.fire La (warps.getD t []) m))
  -- the waiting reads, in the order they began waiting
  let ws := (List.range n).filter fun t => let gt := g.th[t]!; live t gt && gt.blocked.isSome
  let first := fun (l : List Nat) => l.foldl (fun b t => match b with
    | some u => if (g.th[t]!).since < (g.th[u]!).since then some t else some u
    | none => some t) none
  -- a meeting that never completes, formed with the lanes present: a program for the stall search alone
  let stalled : List (GS R) := Id.run do
    for t in [0:n] do
      if let some (m, _) := (g.th[t]!).at? then return (g.fire La (warps.getD t []) m).map ({ · with stall := true })
    return []
  if let some t := first ws then
    -- the forced read, and as well the waiting meeting formed: a forced value may bring a lane to that meeting from
    -- another line, where it faults, while the lanes present wait there for good (`Exec.HangAt`)
    match g.attempt La dom rp t true with
    | .waits g' =>
      if stalled.isEmpty then
        return some ((g'.ready La (warps.getD t []) t).elim (.waits g') fun m => .steps (g'.fire La (warps.getD t []) m))
      return some (.steps (((g'.ready La (warps.getD t []) t).elim [g'] fun m => g'.fire La (warps.getD t []) m) ++ stalled))
    | .steps gs => return some (.steps (gs ++ stalled))
    | a => return some a
  let held := fun (t : Nat) => let gt := g.th[t]!; live t gt && spins t gt
  if (List.range n).any held then
    if (List.range n).all fun t => !held t || (g.th[t]!).seenVer != g.ver then return some (.steps [{ g with held := true }])
    return some (.gap "an unrecognized loop comes back to a state with nothing new in memory")
  if stalled.isEmpty then return none
  return some (.steps stalled)

/-- The initial growth: each thread at its start, memory initial. -/
def GS.init : GS R := { th := (La.envs.map fun env => ({ s := env.start } : GT R)).toArray }

/-- A growth run on until it ends (`.inl`, a program) or branches over a choice no write fixes (`.inr`, the
alternatives), or why it stopped short. -/
def GS.run (rp : Option Replay) (warps : Array (List Nat)) (fuel : Nat) (g : GS R) : Except String (GS R ⊕ List (GS R)) :=
  Id.run do
  let mut cur := g
  for _ in [0:3 * La.envs.length * (fuel + 2) + 100] do
    match cur.next La dom rp fuel warps with
    | none => return .ok (.inl cur)
    | some (.steps [g']) => cur := g'
    | some (.steps gs) => return .ok (.inr gs)
    | some (.waits g') => cur := g'
    | some (.gap w) => return .error w
  return .error "run bound"

/-- The executions grown from the initial state, depth first over the choices no write fixes (at most `maxLeaves`
branches taken), replaying `rp`'s values where given: the finished ones, why the growth stopped short if it did, and
whether a step left a value open. -/
def growAll (rp : Option Replay) (warps : Array (List Nat)) (fuel maxLeaves : Nat) :
    List (GS R) × Option String × Bool := Id.run do
  let mut stack : List (GS R) := [{ GS.init La with spec := (rp.map (·.spec)).getD [] }]
  let mut leaves : List (GS R) := []
  for _ in [0:maxLeaves + 1] do
    match stack with
    | [] => break
    | g :: rest =>
      stack := rest
      match g.run La dom rp warps fuel with
      | .ok (.inl g') => leaves := leaves ++ [g']
      | .ok (.inr gs) => stack := gs ++ stack
      | .error w => return (leaves, some w, leaves.any (·.opened))
  let opened := leaves.any (·.opened)
  if !stack.isEmpty then return (leaves, some "program bound", opened)
  return (leaves, none, opened)

/-- Thread `t`'s records `[i, k)` re-stepped from state `s`, record `q`'s items reading `val q`, each meeting on the
instance its record holds. Returns each end state in which every step gives back its record as `view` shows it (by
default `StepOut.erase`: the same events, writing the same values), with the steps taken (`propose`'s choices) and the
state after each. There are several where a value stands for many (leftover contents), and none where the records are
not given back. -/
def GS.restep (g : GS R) (t i k : Nat) (s : TState R) (val : Nat → Nat → Option Val)
    (view : StepOut Nat → StepOut Nat := StepOut.erase) (concrete : Bool := false) :
    List (TState R × Array (Pick R) × Array (TState R)) := Id.run do
  let some env := La.envs[t]? | return []
  let some gt := g.th[t]? | return []
  let dom' := if dom.isEmpty then [0] else dom
  let mut ss : List (TState R × Array (Pick R) × Array (TState R)) := [(s, #[], #[])]
  for q in [i:k] do
    let some r := gt.recs[q]? | return []
    let ins : Option Offers := r.items.findSome? fun (x : Item) => match x with | .inl (_, .meet _ _ i) => some i | _ => none
    let e := view r
    ss := ss.flatMap fun (s, ps, xs) =>
      (propose env s (gt.syncs env q) (val q) (fun _ => ins) dom' La.leftoverWords concrete).1.filterMap fun (p, r', s') =>
        if view r' == e then some (s', ps.push p, xs.push s') else none
  return ss

/-- State `s` of thread `t` is where its grown run ended: both exited, or equal (`TState.same`). -/
def GS.endsAt (g : GS R) (t : Nat) (s : TState R) : Bool := match La.envs[t]?, g.th[t]? with
  | some env, some gt =>
    (env.code[s.pc]?).isNone && (env.code[gt.s.pc]?).isNone ||
      TState.same (codeRegs env.code) s gt.s
  | _, _ => true

/-- Update `u` with the values it writes erased: a data update's operands (`Upd`). -/
def Upd.hide : Upd → Upd
  | .atom u k => .atom (match u with
    | .alu o _ => .alu o 0 | .exch _ => .exch 0 | .cas _ _ => .cas 0 0 | .inc _ => .inc 0 | .dec _ => .dec 0) k
  | .cas _ _ k stay => .cas 0 0 k stay
  | u => u

/-- Access `a` with the values it writes erased where no read looks (`seen` false at every location it writes): a
store's value, a data update's operands (`Upd.hide`). -/
def Access.hide {Q : Type} {p : Perf} (seen : Nat → Bool) (a : Access Nat Q p) : Access Nat Q p :=
  if a.fp.any seen then a else match a.op with
  | .write s _ => ⟨a.fp, .write s 0⟩
  | .rmw s u b v => ⟨a.fp, .rmw s u.hide b v⟩
  | _ => a

/-- The locations record `r` reads. -/
def StepOut.readLocs (r : StepOut Nat) : Std.HashSet Nat :=
  (r.items.filter Item.reads).foldl (fun s it => (Item.fp it).foldl (·.insert ·) s) {}

/-- How many records read each location (`StepOut.readLocs`), the most over programs `gs`. -/
def readers (gs : List (GS R)) : Std.HashMap Nat Nat :=
  gs.foldl (fun m g => (g.th.toList.foldl (fun c gt => gt.recs.foldl (fun c r =>
    r.readLocs.fold (fun c l => c.insert l (c.getD l 0 + 1)) c) c)
    ({} : Std.HashMap Nat Nat)).fold (fun m l n => m.insert l (max n (m.getD l 0))) m) {}

/-- Record `r` with its values read erased (`StepOut.erase`), and the values it stores where no read of another record
looks (`Access.hide`; `rd`, `readers`). The record's own reads do not count, since they precede its writes. -/
def StepOut.hide (rd : Std.HashMap Nat Nat) (r : StepOut Nat) : StepOut Nat :=
  let own := r.readLocs
  let seen := fun l => rd.getD l 0 > (if own.contains l then 1 else 0)
  let e := r.erase
  ⟨e.own.map (·.map fun | .acc a => .acc (a.hide seen) | x => x), e.unit.map (·.map (·.hide seen))⟩

/-- What values read change in a thread's run (`GS.alters`): nothing; only the states between its records and values
written where no read looks (with the states after each record, on each path that ends where the run ended); or its
records or where it ends. -/
inductive Alt (R : Type) | same | states (xss : List (Array (TState R))) | path

/-- What thread `t`'s run becomes from the first read of `σ` on (`restep`), when each read `σ` names (record, item)
takes its value there and every other read the value it read. Values written where no read of another record looks
are not counted (`StepOut.hide`). `.same`: every state it passes is `TState.same`, so nothing it does later can
differ. `.states`: its records and where it ends (`endsAt`) are kept but not every state, so a value a later read
takes may combine with these to change them (two reads tested together, as `(a & b) != 0` does). `.path`: otherwise;
another program may grow. A value written where no read looks reaches no thread except through such a combination,
so no program is grown for it. -/
def GS.alters (g : GS R) (rd : Std.HashMap Nat Nat) (t : Nat) (σ : List (Nat × Nat × Val)) : Alt R := Id.run do
  let some env := La.envs[t]? | return .same
  let some gt := g.th[t]? | return .same
  let i := ((σ.map (·.1)).min?).getD gt.recs.size
  let val := fun q x => ((σ.find? fun (q', x', _) => q' == q && x' == x).map (·.2.2)) <|> ((gt.rvs[q]?).bind (·[x]?)).join
  let ends := (g.restep La dom t i gt.recs.size ((gt.sts[i]?).getD gt.s) val (StepOut.hide rd)).filter
    (g.endsAt La t ·.1)
  let rs := codeRegs env.code
  if ends.any fun (_, _, xs) => xs.toList.zipIdx.all fun (s, k) => TState.same rs s ((gt.sts[i + k + 1]?).getD gt.s) then
    return .same
  return if ends.isEmpty then .path else .states (ends.map (·.2.2))

/-- The registers code `code` may read from line `k` on: those its lines read (`codeRegs`) from `k`, or from the
earliest line a branch from there reaches back to. This over-approximates the lines it may reach. -/
def readsFrom (code : List (Guard R × Instr R)) (k : Nat) : List R := Id.run do
  let mut lo := k
  for _ in [0:code.length + 1] do
    match ((code.drop lo).flatMap fun (_, i) => match i with | .bra t => [t] | .brx _ ts => ts | _ => []).min? with
    | some b => if b < lo then lo := b else break
    | none => break
  return codeRegs (code.drop lo)

/-- The number handed over for read `e` of realization `W` of program `P` where its value holds leftover bytes, a
slice of which returns any value (`Exec.Returns`). It is an outcome condition's number where one names the read and
agrees with the read's given slices (`Wit.meets`); else each slice is its source's (`Space.bits` wide,
`Real.assembleOf`), and a leftover slice is 0. -/
def Check.Wit.number (W : Wit) (P : Check.Prog) (out : List Out) (e : Nat) : Val :=
  let src := Wit.srcs P W e
  match out.findSome? fun | .rd i v => if i == e && Wit.meets P W src v then some v else none | _ => none with
  | some v => .num v
  | none =>
    let big := Real.fpBig P src
    .num (src.foldr (fun (l, w) acc => let b := (P.space l).bits
      ((Wit.wval W w).part b (Real.lookupPos P big w l)).getD 0 + 2 ^ b * acc) 0)

/-- A thread of code `env` at state `s` has not exited and `propose` finds no step for it on `dom`'s values: stuck
(`Prog.Stuck`) as far as the proposals show. -/
def stuckAt (dom : List Nat) (env : Env R Nat) (s : TState R) : Bool :=
  let (ps, opened) := propose env s (fun _ => 0) (fun _ => none) (fun _ => none) (if dom.isEmpty then [0] else dom)
  (env.code[s.pc]?).isSome && ps.isEmpty && !approxUnexplored env s opened

/-- Whether read `e` has free slices in realization `W` (`Wit.freeOf`): leftover contents, or a copy's slice taken
from them (`Real.assembleOf`). An operand's read (`isAccess`) is never open: it holds its unit's filled value. A
response word is chosen at the request, so all its readers keep that choice; `GS.openMasks` tracks where the other
choices matter. -/
def Check.Wit.openAt (W : Wit) (P : Check.Prog) (e : Nat) : Bool :=
  !P.isAccess e && Wit.freeOf P W (Wit.srcs P W e) (W.rval e)

/-- Whether realization `W` of the grown program `g` (numbered `abs`, as `P` numbers it) is an execution of its runs
(`Prog.Executes`). Its meetings must read the instances read off the runs (`Launch.met`), and each thread's records,
re-stepped from its start on `W`'s values, must give back its records (`restep`). A thread that ended stuck must end
stuck (`stuckAt`); any other must end exited, or anywhere in a stuck thread's prefix (`ended`), since
`Prog.Undefined` asks nothing of the other threads' states. A read `W` leaves open (`Wit.openAt`) takes the run's value
where that is leftover contents or a number agreeing with its given slices (`Wit.meets`). A read of leftover contents
takes `num`'s number first (`Wit.number`), then each program value (`propose`). The registers and path may differ
from the growth's. Returns, for each thread, the first such re-stepping's picks for the check (`Found.Run`) and its
states after each step for the open-bit scan (`GS.openMasks`). -/
def GS.runsOn (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat) (W : Wit) (num : Nat → Val) :
    Option (List (List (Pick R) × Array (TState R))) :=
  if !La.met (g.th.toList.map (·.recs.toList)) then none else
  (List.range La.envs.length).mapM fun t => match La.envs[t]?, g.th[t]? with
    | some env, some gt =>
      let read := fun i j => ((gt.rvs[i]?).bind (·[j]?)).join.map fun p =>
        let e := abs t i j
        let ok := match p with | .num n => Wit.meets P W (Wit.srcs P W e) n | v => v == .leftover
        if W.openAt P e && ok then p else Wit.rval W e
      let lo := (List.range gt.recs.size).any fun i =>
        (List.range (((gt.rvs[i]?).map (·.size)).getD 0)).any fun j => read i j == some .leftover
      (if lo then [true, false] else [false]).findSome? fun pick =>
        let val := fun i j => (read i j).map fun v => if pick && v == .leftover then num (abs t i j) else v
        ((g.restep La dom t 0 gt.recs.size env.start val (concrete := true)).find? fun (s, _) =>
          if gt.stuck then stuckAt dom env s else g.ended || (env.code[s.pc]?).isNone).map fun (_, picks, states) =>
            (picks.toList, states)
    | _, _ => some ([], #[])

/-- What realization `W` of the events done `D` of program `P` (numbered as `Prog.sub D` numbers them; `[]`: all of
it) reads at event `e`: `none` where `e` is not done. A realization of the whole program gives leftover contents
where it leaves the value open (`Wit.openAt`), so a replay tries each value there. -/
def Check.Wit.doneVal (W : Wit) (P : Check.Prog) (D : List Bool) (e : Nat) : Option Val :=
  if D.isEmpty then some (if W.openAt P e then .leftover else W.rval e)
  else if D.getD e true then some (W.rval ((P.rng.filter fun e => D.getD e true).idxOf e)) else none

/-- Thread `t`'s first record of the grown program `g` (numbered `abs`) with an event not done at the events done `D`,
where it waits; the number of its records if there is none. -/
def GS.waitAt (g : GS R) (abs : Nat → Nat → Nat → Nat) (D : List Bool) (t : Nat) : Nat :=
  let recs := ((g.th[t]?).map (·.recs)).getD #[]
  ((List.range recs.size).find? fun i =>
    !(List.range (((recs[i]?).map StepOut.size).getD 0)).all fun j => D.getD (abs t i j) true).getD recs.size

/-- The stall search's test of a stall of the grown program `g` (numbered `abs`, as `P` numbers it). The realization
`W` of the events done `D` (numbered as `Prog.sub D` numbers them) must let each thread take its path through its
records (`restep` from its start), before its wait and after it, each done read taking `W`'s value
(`Exec.RestrictsTo`). A thread whose records are all done must have exited (`Prog.Hangs`: a thread stuck or cut short
there is in no state a run stops in). The model ties a read not done to no write, so it may take any value: the run's
own is tried, then every value of `dom` (`propose` supplies numbers for leftover contents). Returns each thread's
steps, which the check re-runs (`Found.Run`, `GS.hangRuns`). -/
def GS.performs (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat) (D : List Bool) (W : Wit) :
    Option (List (List (Pick R))) :=
  (List.range La.envs.length).mapM fun t => match La.envs[t]?, g.th[t]? with
    | some env, some gt =>
      let k := g.waitAt abs D t
      [false, true].findSome? fun free =>
        let val := fun i j => ((gt.rvs[i]?).bind (·[j]?)).join.bind fun v =>
          W.doneVal P D (abs t i j) <|> if free then none else some v
        ((g.restep La dom t 0 gt.recs.size env.start val (concrete := true)).find? fun (s, _) =>
          k < gt.recs.size || (env.code[s.pc]?).isNone).map (·.2.1.toList)
    | _, _ => some []

/-- A hang's runs handed to the check (`Found.hangRun`), at most `n`: on its whole steps (`GS.performs`), then, where
they differ, on its steps cut after each thread's first record with an event not done at the events done `D`, where it
waits (`GS.waitAt`; `Prog.Hangs` asks nothing past a wait). A growth that passed a deadlock may hold records past a
wait that a mate's meeting does not name (`Launch.met`). The check takes the first run it accepts. -/
def GS.hangRuns (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat) (finals : List (List Nat × Nat))
    (D : List Bool) (waits : List (Nat × Nat)) (W : Wit) (steps : List (List (Pick R))) (n : Nat) :
    List (List Found.Claim × Found.Run R) :=
  let runs := g.th.toList.map (·.recs.toList)
  let cut := steps.zipIdx.map fun (x, t) => x.take (g.waitAt abs D t + 1)
  if n == 0 then [] else
  Found.hangRun La runs finals P D waits W steps ::
    if n < 2 || cut.map List.length == steps.map List.length then [] else [Found.hangRun La runs finals P D waits W cut]

end Grow

/-- The realization the growth itself took (`GS.known`), numbered as program `P` numbers events (`abs`) and locations
(`ix`): each read's sources and each location's coherence order as the growth took them, and the `fence.sc`s in the
order they ran. A CTA barrier's wait instead reads the source the enumeration gives it (`Prog.waitSrc`): a later
phase's arrival, which the growth may have read, gives no other answer and orders the wait after more (argued at
`Prog.rfOpts`). `grow` judges this realization first, so a witness an interleaving shows is found before the
candidates are enumerated. `none` where a read took a write of a record not completed (a waiting thread's earlier
items), which the program lacks. -/
def GS.real (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat) (ix : Nat → Nat) : Option Check.Real :=
  let num : Pos → Nat := fun (t, i, j) => abs t i j
  -- a position of the program: a record a thread completed (a waiting thread's earlier items are in memory, not in it)
  let inP : Pos → Bool := fun (t, i, _) => i < ((g.th[t]?).map (·.recs.size)).getD 0
  let srcs := g.th.toList.zipIdx.flatMap fun (gt, t) => gt.recs.toList.zipIdx.flatMap fun (r, i) =>
    let ss := (gt.rfs[i]?).getD #[]
    r.items.zipIdx.filterMap fun (it, j) => (ss[j]?).bind fun src => if src.isEmpty then none else
      -- a grant's or free's cells the program dropped (`Launch.trimSpan`) dropped here too
      some (abs t i j, ((Item.fp it).zip src).filter fun (l, _) => ix l < P.locs)
  if !srcs.all (·.2.all fun (_, o) => o.all inP) then none else
  let rf := srcs.foldl (fun rf (e, s) => rf.set! e (s.map fun (l, o) => (o.map num).getD (ix l))) (Array.replicate P.n [])
  -- a location none of the program's (`ix` past `P.locs`: a grant's or free's cell trimmed, or one only a waiting
  -- thread's earlier items wrote): skipped
  let co := g.co.fold (fun co l ws =>
      if ix l < P.locs then co.set! (ix l) (ix l :: (ws.toList.filter inP).map num) else co)
    ((List.range P.locs).map fun k => [k]).toArray
  -- a CTA barrier's wait reads its phase's completing arrival, the source the enumeration gives it (`Prog.rfOpts`)
  let rf := (List.range P.n).foldl (fun rf e => match (P.fp e).head?.bind fun l => P.waitSrc (co.getD l []) e with
    | some w => rf.set! e [w]
    | none => rf) rf
  some { rf := rf, co := co, sc := (g.scs.toList.filter inP).map num }

/-- A replay of realization `W` of the events done `D` (numbered as `Prog.sub D` numbers them; `[]`: all of it) of
the grown program `g` (numbered `abs`, as `P` numbers it): each done read takes `W`'s value, each other read is free. -/
def GS.replay (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat) (D : List Bool) (W : Wit) : Replay :=
  { runs := g.th.map (·.recs), val := fun t i j =>
      if (((g.th[t]?).bind fun gt => gt.recs[i]?).map StepOut.size).getD 0 > j then W.doneVal P D (abs t i j) else none }

/-- Point each read an outcome condition names at a single constant program write (one that reads and copies
nothing) that supplies the requested value (`Exec.Returns`). A read that writes or blocks, or already takes that
value, is left alone. The candidate still goes through `Exec.Admitted` and thread replay, and the ordinary reads-from
search follows it. -/
def Check.Prog.aimReads (P : Check.Prog) (R : Real) (outs : List Out) : Real :=
  { R with rf := outs.foldl (fun rf out => match out with
    | .rd e v =>
      if P.writes e || P.G.blocks e then rf else
      let fp := P.fp e
      let fits := fun src => Check.Real.assembleOf P src (Check.wvOf P.G) == .num v
      let s := fp.zip (rf.getD e [])
      if !s.isEmpty && fits s then rf else
      match ((fp.head?.map P.writesTo).getD []).find? (fun w =>
        !P.isInit w && !P.reads w && (Check.Real.srcOf P w).isNone &&
        fp.all (P.inFp w) && fits (fp.map (·, w))) with
      | some w => rf.set! e (fp.map fun _ => w)
      | none => rf
    | .fin .. => rf) R.rf }

/-- Whether each byte of a read of footprint `fp` can take `v`'s from a write of the grown execution or the initial
value: what a realization in which the read takes `v` needs (`Real.assembleOf`). -/
def GS.offers (La : Launch R) (g : GS R) (fp : List Nat) (v : Val) : Bool :=
  fp.zipIdx.all fun (l, k) =>
    let b := La.bits l
    (La.init l).part b 0 == v.part b k || g.ws.any fun w => w.fp.contains l && w.v.part b (w.fp.idxOf l) == v.part b k

/-- The values a read `b` bits wide that took `w` may take from one more naturally aligned write of a program value
(`dom`) at a width the program writes there (`ws`, in bytes, `Launch.widthsAt`). First the value itself. For a
narrower write inside the read, `w` with that write's bytes replaced by the value cut to its width, at each offset a
multiple of it. For a wider write covering the read, the value's bytes at each offset a multiple of the read's width,
shifted down. -/
def placed (b w : Nat) (ws dom : List Nat) : List Nat :=
  let over := fun (lo n y : Nat) => let hi := min (lo + 8 * n) b
    w / 2 ^ hi * 2 ^ hi + y % 2 ^ (hi - lo) * 2 ^ lo + w % 2 ^ lo
  let xs := dom.map (· % 2 ^ b) ++ dom.flatMap fun u => ws.flatMap fun n =>
    if 8 * n ≤ b then (List.range (b / (8 * n))).map fun k => over (8 * n * k) n (u % 2 ^ (8 * n))
    else (List.range (8 * n / b)).map fun k => u % 2 ^ (8 * n) / 2 ^ (b * k) % 2 ^ b
  (xs.foldl (fun (seen, acc) x => if seen.contains x then (seen, acc) else (seen.insert x, acc.push x))
    (({} : Std.HashSet Nat), (#[] : Array Nat))).2.toList

/-- The windows and widths in bytes at which code `code` writes a register's value: its stores' (a vector store's
elements one access) and read-modify-writes'. -/
def writeWidths (code : List (Guard R × Instr R)) : List (Win × Nat) :=
  (code.filterMap fun (_, i) => match i with
    | .st _ w k _ vs => some (w, k * vs.length)
    | .atom _ w k .. | .red _ w k .. | .casSpin _ w k .. => some (w, k)
    | _ => none).eraseDups

/-- The widths among `ws` (`writeWidths`) at which a write may reach location `l` of launch `La`, over-approximated by
its state space: those of a window holding the space, generic addressing every one. -/
def Launch.widthsAt (La : Launch R) (ws : List (Win × Nat)) (l : Nat) : List Nat :=
  let sp : Space := if La.shared.contains l then .shared else if La.locals.contains l then .local
    else if La.param.contains l then .param else .global
  (ws.filter fun (w, _) => match w with | .generic => true | .cluster => sp == .shared | .sp s => sp == s).map (·.2)

/-- Whether `g'`, grown from `g` by a speculated value its writes cannot give the read (`GS.offers`), differs from `g`
in an event or in a value written where a read of either looks. It compares each thread's records after erasing the
values read and the values written where no read looks (`StepOut.hide`). Where `g'` does not differ, it has `g`'s
events, so the same races, and the values it writes differently reach no read. It has no execution until a write
gives the read its value, and a thread's own reads tested together are speculated together (`GS.alters`). A value
written where a read looks is kept, though the read took memory's older value in the regrowth (a lower thread reads
first): a realization of `g'` gives it. -/
def GS.differs (g g' : GS R) : Bool :=
  let rd := readers [g, g']
  let view := fun (h : GS R) => h.th.toList.map fun gt => gt.recs.toList.map (StepOut.hide rd)
  view g != view g'

/-- The bits of a `try_cancel`'s response `n` whose value does not change what it says (`Launch.answer`): the open
bits of its 16-byte opaque value (S:30373–30376). -/
def Launch.openBits (La : Launch R) (n : Nat) : Nat :=
  ((List.range 128).filter fun b => La.answer (n ^^^ 2 ^ b) == La.answer n).foldl (· + 2 ^ ·) 0

/-- A value read as a number: its number, else 0 (`openOf`), as the kernel proofs' `bytesNum` reads leftover
contents. -/
def Val.toNat : Val → Nat
  | .num n => n
  | _ => 0

/-- The open bits locations `src` read from writes whose open bits are `ws` (`GS.openMasks`), each slice at its
significance, as their values are (`Real.assembleOf`). -/
def Check.Prog.openOf (P : Check.Prog) (ws : Array Nat) (src : List (Nat × Nat)) : Nat :=
  if src.any (fun (_, w) => ws.getD w 0 != 0) then (Real.assembleOf P src (fun w => .num (ws.getD w 0))).toNat else 0

/-- Each write's open bits in realization `rf`, at its value's significances. They start at a `try_cancel` response's
open bits (`Launch.openBits`) and are carried along each thread's path (`state`): by its reads, which assemble them as
they do values (`openOf`), by stores and unit copies, and in place by `mov`, `pack`, `unpack`, an unsigned `bfe` with
immediate position and length, and a `query_cancel` field. Any other ALU result that reads them is open in every bit.
`none` where they reach a decision (a guard, an address, a comparison, `get_first_ctaid`'s success bit, any other
instruction that reads them) or the masks still change at the bound. The pass repeats so that flows from writes in
threads visited later are followed. -/
private def GS.openMasks (La : Launch R) (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat) :
    Check.Real → (Nat → Nat → Option (TState R)) → Option (Array Nat) :=
  let seeds := P.rng.filterMap fun e => match P.iss e, P.ev e with
    | some (.tryCancel n), .unit _ ⟨_, .write ..⟩ => some (e, La.openBits n)
    | _, _ => none
  fun rf state => Id.run do
    let mut writes := seeds.foldl (fun m (e, v) => m.set! e v) (Array.replicate P.n 0)
    if seeds.isEmpty then return some writes
    let read := Real.srcs P rf
    for _ in [0:P.n + 1] do
      let prev := writes
      for (gt, t) in g.th.toList.zipIdx do
        let some env := La.envs[t]? | continue
        let mut m : R → Nat := fun _ => 0
        for q in [0:gt.recs.size] do
          let some s := if q == 0 then some env.start else state t q | continue
          let some (gd, ins) := env.code[s.pc]? | continue
          let held := fun (a : Src R) => (a.reg?.map m).getD 0
          if (Guard.srcs gd).any (held · != 0) then return none
          if gd.eval env s != some true then continue
          let r := (gt.recs[q]?).getD ⟨[], []⟩
          let rd := fun j => P.openOf writes (read (abs t q j))
          match ins with
          | .ld _ _ _ ds a | .ldNc _ ds a =>
            if held a != 0 then return none
            m := ds.zipIdx.foldl (fun m (d, j) => fun x => if x == d then rd j else m x) m
          | .st _ _ k a vs =>
            if held a != 0 then return none
            for (v, j) in vs.zipIdx do
              writes := writes.set! (abs t q j) (bits (held v) 0 (8 * k))
          | .cpAsync .. | .cpBulk .. | .tcCp .. =>
            if ins.srcs.any (held · != 0) then return none
            for j in [0:r.size] do
              let e := abs t q j
              if let some src := Real.srcOf P e then
                writes := writes.set! e (P.openOf writes (read src))
          | .alu o d xs =>
            if (o matches .setp ..) && xs.any (held · != 0) then return none
            let v := match o, xs with
              | .mov, [a] => held a
              | .pack w, [a, b] => bits (held a) 0 w + bits (held b) 0 w * 2 ^ w
              | .bfe _ false, [a, .imm p, .imm n] => bits (held a) (p % 2 ^ 8) (n % 2 ^ 8)
              | _, _ => if xs.any (held · != 0) then 2 ^ 128 - 1 else 0
            m := fun x => if x == d then v else m x
          | .unpack w ds a =>
            m := ds.zipIdx.foldl (fun m (d, k) => fun x => if x == d then bits (held a) (w * k) w else m x) m
          -- `get_first_ctaid` also reads the success bit, which decides whether it has a step (S:30500–30512).
          | .clcQuery d h ok fld =>
            if fld.isSome && bits (held h) ok 1 != 0 then return none
            let (p, n) := fld.getD (ok, 1)
            m := fun x => if x == d then bits (held h) p n else m x
          | i => if i.srcs.any (held · != 0) || (List.range r.size).any (rd · != 0) then return none
      if writes == prev then return some writes
    return none

/-- Whether a choice of a `try_cancel` response's open bits that the search did not try may meet outcome `os` in
realization `W`, given each write's open bits `ws` (`GS.openMasks`). It may when the open bits reach one of the
outcome's conditions and each condition, taken alone, holds (`holds`) or has open bits outside which its value agrees
with the condition's (or its value is no number, or has a free slice, `Wit.freeOf`). So a condition on a bit the
response fixes (a failure's success bit; a success's success bit and its cluster), carried in place
(`GS.openMasks`), is decided on the value tried. -/
def Check.Prog.untried (P : Check.Prog) (W : Wit) (F : Facts) (ws : Array Nat) (os : List Out) : Bool :=
  let opens := os.map fun o => (o, P.openOf ws (P.outSrc W.R o))
  opens.any (·.2 != 0) && opens.all fun (o, m) => P.holds W F o || m != 0 &&
    (Wit.freeOf P W (P.outSrc W.R o) (P.outVal W o) || match P.outVal W o with
      | .num n => (n ^^^ o.val) &&& m == n ^^^ o.val
      | _ => true)

/-- The reads of a grown execution that took a number: thread, record, item, footprint and the number. -/
def GS.numReads (g : GS R) : List (Nat × Nat × Nat × List Nat × Nat) :=
  g.th.toList.zipIdx.flatMap fun (gt, t) => gt.recs.toList.zipIdx.flatMap fun (r, i) =>
    let vs := (gt.rvs[i]?).getD #[]
    r.items.zipIdx.filterMap fun (it, j) => match vs[j]? with
      | some (some (.num w)) => if Item.reads it then some (t, i, j, Item.fp it, w) else none
      | _ => none

/-- Candidate realizations, at most `limit`, that split a small read (two to eight bytes) contiguously between two
covering writes: the first bytes from one, the rest from the other (`Exec.rf`). `Exec.SingleCopy` rules out a split
between two writes both atomic with the read. Each candidate is judged and replayed normally. -/
private def Check.Prog.tearCandidates (P : Check.Prog) (W : Wit) (limit : Nat) : List Real := Id.run do
  let mut rs := []
  for e in P.rng do
    let fp := P.fp e
    if !P.reads e || P.isInit e || P.writes e || P.G.obj e || fp.length ≤ 1 || 8 < fp.length then continue
    let ws := ((P.writersOf (fp.headD 0)).filter fun w =>
      fp.all (P.inFp w) && (Check.Wit.wval W w matches .num _)).map fun w => (w, P.atomicWith e w)
    if ws.all (·.2) then continue
    for (a, atomicA) in ws do
      for (b, atomicB) in ws do
        if a == b || atomicA && atomicB then continue
        for k in [1:fp.length] do
          if rs.length ≥ limit then return rs.reverse
          let src := List.replicate k a ++ List.replicate (fp.length - k) b
          rs := { W.R with rf := W.R.rf.set! e src } :: rs
  return rs.reverse

/-- **The grown search** (the section above). It grows programs from the initial state and judges each with
`Check.lean`, in this order.

1. The realization the growth took (`GS.real`), each CTA barrier's wait reading its phase's completing arrival as the
   enumeration has it, then the same realization with the outcome's reads pointed at writes that give their values
   (`Check.Prog.aimReads`). What these show stands however the search ends: a fault found stands even where the
   outcome stays open.
2. Once no growth is pending, each program's admitted realizations as the enumeration reaches them (`Prog.Sampled`,
   which also reports sampled source products). Programs are taken in the order grown, so each branch's own realization
   comes before the other realizations of a program grown earlier. Each realization that is an execution of the
   program's runs (`GS.runsOn`) gives its faults and whether it holds the outcome; where a thread of it is stuck, it
   gives an undefined program and no faults, since a stuck thread's prefix is no complete run (`Prog.Complete`). Each
   realization is replayed, and the programs it grows are judged in turn. With `mix`, a racy realization also tries
   torn reads (`Check.Prog.tearCandidates`), at most 32 for each program.
3. When none is left, the next program grown has its stall searches (`Prog.hangs`); a stuck thread's prefix counts
   no hang. Each runs only where `progress` holds of what was found; otherwise `stall` says it was not run. A stall
   counts only with a realization that lets each thread take its path, before its wait and after it, and leaves no
   thread stuck or cut short (`GS.performs`: `Exec.RestrictsTo`, `Prog.Hangs`), so a program a speculated value
   reaches is searched too. Each realization of a stall's program that takes a thread off its run's path is regrown,
   which reaches orders of the writes no admitted realization of a whole program takes (a wait whose condition read
   another value). Open: where `progress` fails, these regrowths are not run either, and an outcome only they reach
   is not found.
4. Then the program is speculated. Each read that took a number is regrown taking each other value one more write of
   a program value gives it (`placed`). Several reads of one thread are speculated together where one alone changes
   only the thread's states (`GS.alters`), pruned where no line the thread may reach reads a register they changed
   (`readsFrom`). A program so grown is judged when its writes can give the read that value (`GS.offers`), or, as a
   link of a longer cycle, when it differs from its parent in an event or in a value written where a read looks
   (`GS.differs`; a racy store the regrowth adds counts, `litmus/memory/sees-cut-missed-race-3t-bad`). This reaches a
   cycle of reads-from that feeds control flow or a written value: load buffering of values no reached program writes,
   which the model admits. A program grown otherwise is not judged: it has its parent's events and writes nothing
   differently that a read looks at. A cycle through the value closes through the programs that realize the cycle's
   other values, whose realizations regrow keeping the speculated values (argued, not proved).

Where a gap or a bound ends the search first, the programs whose stall searches it did not reach have them then.

**Bounds.** The program bound counts the programs judged (`maxProgs`); it also stops the search after `64 * maxProgs`
growths taken from the work list, a repeated program not counted, and `maxProgs` bounds each growth's branches. The
speculation bound is `64 * maxProgs` regrowths and joint speculations. A program the checker refuses, or one that fails
the caller's premise `prem`, ends the search with a gap.

**Stopping early.** The search returns, `stopped`, as soon as what it found meets `need`. Every field of `Found` but
`gap` and `stall` only grows along the search (`admits`, `undefined` and `hangs` become true, `faults` gain names,
`execs` and `programs` count up), so what a stopped search found the full search finds too (argued, not proved); a
part `need` does not ask for is unsearched. Before each program it judges and each stall search, it asks the caller's
`tick` (`evtchk --time`), which may end it with a reason: a gap, or, at the stall searches left after a gap, an open
stall search. By default `tick` does nothing and, in `Id`, the search runs to its end, which the decided programs
rest on. -/
def grow {m : Type → Type} [Monad m] (La : Launch R) (dom : List Nat)
    (reads : List (Nat × List (Option Nat))) (finals : List (List Nat × Nat)) (fuel maxProgs : Nat)
    (prem : Check.Prog → Bool := fun _ => true) (progress : Found R → Bool := fun _ => true)
    (need : Found R → Bool := fun _ => false) (tick : Found R → m (Option String) := fun _ => pure none)
    (mix := false) : m (Found R) := do
  let n := La.envs.length
  let ws := (La.envs.flatMap (writeWidths ·.code)).eraseDups
  let hasCancel := La.envs.any fun e => e.code.any fun (_, i) => i matches .tryCancel ..
  let warpOf := fun (t : Nat) => (La.ctas.getD t 0, ((La.envs[t]?).map (·.tid)).getD 0 / 32)
  let warps : Array (List Nat) := ((List.range n).map fun t => (List.range n).filter (warpOf · == warpOf t)).toArray
  let mut res : Found R := {}
  let mut todo : List (GS R) := [GS.init La]
  -- each judged program's admitted realizations, in the order the programs were grown, judged once no growth is pending
  let mut later : List (Found R → List (GS R) → Found R ⊕ (Found R × List (GS R))) := []
  let mut pops := 0
  let mut seen : List (Bool × List (Bool × List (StepOut Nat))) := []
  -- the programs whose stall searches ran whole with their regrowths (`grown`'s first `walked`)
  let mut walked := 0
  let mut grown : Array (GS R × Check.Prog × (Nat → Nat → Nat → Nat)) := #[]
  let mut specs := 0
  let specBound := 64 * maxProgs
  for k in [0:specBound + maxProgs + 1] do
    while res.gap.isNone && (!todo.isEmpty || !later.isEmpty) do
      if let some why ← tick { res with programs := seen.length } then
        return { res with gap := some why, programs := seen.length }
      if todo.isEmpty then
        match later with
        | [] => break
        | f :: rest =>
          later := rest
          match f res todo with
          | .inl r => return { r with programs := seen.length }
          | .inr (r, t) => res := r; todo := t
          continue
      let g₀ := todo.head!
      todo := todo.tail
      pops := pops + 1
      if pops > 64 * maxProgs then
        res := { res with gap := some "program bound" }
        break
      -- grown on until it ends or branches: each program judged as soon as it is grown
      let g ← match g₀.run La dom none warps fuel with
        | .error w =>
          res := { res with gap := some w }
          break
        | .ok (.inr gs) =>
          todo := gs ++ todo
          continue
        | .ok (.inl g) => pure g
      res := { res with opened := res.opened || g.opened, polled := res.polled || g.polled }
      if g.held then continue
      let runs := g.th.toList.map (·.recs.toList)
      -- unscheduled runs are no program's (`Prog.Scheduled`). Runs that cancel a cluster twice stay so in every
      -- extension and are dropped. A complete program that leaves an absent cluster uncancelled is not complete
      -- (`Prog.Complete`; a stuck thread's prefix needs only the first condition, `Prog.Undefined`): it is
      -- replayed but not judged
      if !((La.cancels runs).map (·.2.2)).Nodup then continue
      let sched := La.scheduled runs !(g.th.any (·.stuck))
      -- a stuck thread's prefix and the growth going on from it may have the same runs, and are judged apart (`ended`);
      -- so are a thread stuck on one value read and the same thread exited on another
      let key := (g.ended, g.th.toList.map fun gt => (gt.stuck, shape gt.recs.toList))
      -- a program grown before counts towards no bound: a stall's realizations regrow few programs many times
      if seen.contains key then
        pops := pops - 1
        continue
      if seen.length ≥ maxProgs then
        res := { res with gap := some "program bound" }
        break
      seen := seen ++ [key]
      let (P, abs, ix) := La.prog runs finals
      if P.refused then
        res := { res with gap := some "refused by the checker" }
        break
      if !prem P then
        res := { res with gap := some "a link premise fails" }
        break
      grown := grown.push (g, P, abs)
      let stall := g.stall && !(g.ended && La.met runs)
      let conds := outcome La.mem runs abs reads (finals.map fun (ls, v) => (ls.map ix, v))
      let masks := fun R st => if hasCancel then g.openMasks La P abs R st else some #[]
      let real := if sched && g.known && !stall || hasCancel && !res.opened then g.real P abs ix else none
      if !res.opened && (real.any fun R => (masks R (fun t q => g.th[t]?.bind (·.sts[q]?))).isNone) then
        res := { res with opened := true }
      if stall then continue
      if sched then res := { res with judged := res.judged ++ [(P, conds)] }
      let stuck := g.th.any (·.stuck)
      let replay := g.replay P abs []
      let found := fun (res : Found R) (W : Check.Wit) (F : Check.Facts) (paths : List (List (Pick R) × Array (TState R))) =>
        let ws := if res.opened then some #[] else masks W.R (fun t q => paths[t]?.bind (·.2[q - 1]?))
        let adm := (conds.map fun cs => cs.all (P.holds W F)).getD false
        -- a stuck thread's prefix is no complete run: it is undefined, and none of its faults is the model's
        let fs := if stuck then [] else Wit.faults P W F
        -- the first runs of each claim (`Found.room`), handed to the check; a stuck prefix claims no outcome (it is no
        -- complete run: what it admits rests on the program's being undefined, `Runner.verdictOfFound`)
        let claims := (if adm && !stuck && res.room "outcome" > 0 then [Found.Claim.outcome] else []) ++
          (fs.filter (res.room · > 0)).map .fault ++
          (if stuck && res.room "undefined" > 0 then ((g.th.toList.findIdx? (·.stuck)).map .stuck).toList else [])
        { res with execs := res.execs + 1, faults := (res.faults ++ fs).eraseDups, opened := res.opened || ws.isNone,
                   untried := res.untried || ws.any fun ws => P.untried W F ws (conds.getD []),
                   undefined := res.undefined || stuck, torn := res.torn || Wit.race P F && Wit.tears P W,
                   admits := res.admits || adm,
                   runs := res.runs ++ if claims.isEmpty then [] else
                     [(claims, Found.Run.of La runs finals P P.rng W (paths.map (·.1)))] }
      -- the growth's realization (CTA waits as `rfOpts` has them) first, and its aimed variant, kept so that what they
      -- show stands however the search ends. The enumeration below skips them when it meets them again (`firsts`),
      -- unless sampled: `admitStep` gives the same `(W, F)` for the same realization, which `found` would only count
      -- and hand over again
      let mut firsts : List (Array (List Nat) × Array (List Nat) × List Nat) := []
      if sched && g.known then
        if let some R := real then
          let S := P.tabs
          for aim in [false, true] do
            let trial := if aim then P.aimReads R (conds.getD []) else R
            if aim && trial.rf == R.rf then continue
            for (W, F) in P.admitStep S [] trial do
              if let some paths := g.runsOn La dom P abs W (W.number P (conds.getD [])) then
                res := found res W F paths
                firsts := firsts ++ [(W.R.rf, W.R.co, W.R.sc)]
                if need res then return { res with stopped := true, programs := seen.length }
      -- the realizations as the fold reaches them (`Prog.Sampled`, in `Id`), once no growth is pending
      let rest : Found R → List (GS R) → Found R ⊕ (Found R × List (GS R)) := fun res todo => Id.run do
       let mut res := res
       let mut todo := todo
       let mut budget := if mix && sched then 32 else 0
       let tabs := if budget > 0 then some P.tabs else none
       for candidate in Check.Prog.Sampled.mk P do
        let some (W, F) := candidate
          | res := { res with sourceSample := true }
            continue
        let extra := if budget > 0 && Wit.race P F then P.tearCandidates W budget else []
        budget := budget - extra.length
        for candidate in none :: extra.map some do
          let admitted := match candidate, tabs with
            | some R, some S => P.admitStep S [] R
            | none, _ => [(W, F)]
            | _, _ => []
          for (W, F) in admitted do
            -- what it gives first, so a replay cut short by a bound loses none of it
            if sched && !firsts.contains (W.R.rf, W.R.co, W.R.sc) then
              if let some paths := g.runsOn La dom P abs W (W.number P (conds.getD [])) then
                res := found res W F paths
                if need res then return .inl { res with stopped := true, programs := seen.length }
            let (gs, gap', o') := growAll La dom (some (replay W)) warps fuel maxProgs
            res := { res with opened := res.opened || o' }
            if let some w := gap' then
              res := { res with gap := some w }
              break
            -- a realization holding the outcome regrows first (an order only)
            todo := if (conds.map fun cs => cs.all (P.holds W F)).getD false then gs ++ todo else todo ++ gs
            -- a speculated program's realization also regrows keeping the speculated values, to explore only (its
            -- executions are decided on the realization's own values, above): so a longer cycle closes link by link
            if !g.spec.isEmpty then
              let (gs', gap'', _) := growAll La dom (some ((replay W).keeping g.spec)) warps fuel maxProgs
              if let some w := gap'' then
                res := { res with gap := some w }
                break
              todo := todo ++ gs'
          if res.gap.isSome then break
        if res.gap.isSome then break
       return .inr (res, todo)
      later := later ++ [rest]
    if res.gap.isSome then break
    let some (g, P, abs) := grown[k]? | break
    let sched := La.scheduled (g.th.toList.map (·.recs.toList)) !(g.th.any (·.stuck))
    -- the next program grown: its stall searches (`Prog.stalls`), each over its realizations in order; a stuck thread's
    -- prefix (`ended`) is no complete run and counts no hang. They run only where `progress` holds of what was found,
    -- else not (`stall`). Each realization of a stall's program whose values take a thread off its run's path (another
    -- program: a wait's condition read another value) is replayed. Once a hang found makes what was found meet `need`,
    -- the search stops before the other regrowths
    if progress res then
      match P.stalls with
      | none => if sched && !g.ended then res := { res with stall := res.stall <|> some "stall search undecided" }
      | some ss =>
        for (D, waits) in ss do
          if let some why ← tick { res with programs := seen.length } then
            return { res with gap := some why, programs := seen.length }
          let Q := P.sub D
          let step : Found R × List (GS R) := Id.run do
            let mut res := res
            let mut todo := todo
            for candidate in Check.Prog.Sampled.mk Q do
              let some (W, _) := candidate
                | res := { res with sourceSample := true }
                  continue
              if let some steps := g.performs La dom P abs D W then
                if sched && !g.ended && La.cancelsDone P D && P.stuckIn Q W D waits then
                  res := { res with hangs := true, runs := res.runs ++
                    (g.hangRuns La P abs finals D waits W steps (res.room "hang")) }
                  if need res then return ({ res with stopped := true }, todo)
                continue
              let (gs, gap', o') := growAll La dom (some (g.replay P abs D W)) warps fuel maxProgs
              res := { res with opened := res.opened || o' }
              if let some w := gap' then
                res := { res with gap := some w }
                break
              todo := todo ++ gs
            return (res, todo)
          res := step.1
          todo := step.2
          if res.stopped then return { res with programs := seen.length }
          if res.gap.isSome then break
      if res.gap.isSome then break
    else if sched && !g.ended && !res.hangs then res := { res with stall := res.stall <|> some "stall search not run" }
    walked := k + 1
    -- speculate it: each read that took a number, at each other value one more write of a program value can give it
    -- (`placed`). Where that changes only the thread's states (`GS.alters`), each later read of the thread is also
    -- tried at each such value, so reads tested together are speculated together
    let reads := g.numReads.toArray
    let rd := readers [g]
    -- (σ, the next read, the states after each record from σ's first, on each path)
    let mut work : List (List (Nat × Nat × Nat × Val) × Nat × List (Array (TState R))) := [([], 0, [])]
    let mut inert : Std.HashSet (Nat × Nat) := {}
    while res.gap.isNone && !work.isEmpty do
      let (σ, x₀, xss) := work.head!
      work := work.tail
      for x in [x₀:reads.size] do
        let (t, i, j, fp, w) := reads[x]!
        if σ.any (·.1 != t) then continue
        -- a parameter's bytes, which no instruction writes (D-PWIN, `Front.Vars.locateIn`),
        -- hold their initial value in every run
        if fp.all La.param.contains then continue
        -- a read the program was grown speculating (`GS.spec`) at a value no write of it gives (`GS.offers`): one more
        -- write over that value (`placed`) would compose several writes' values
        if g.spec.any (fun (t', i', j', _) => t' == t && i' == i && j' == j) && !g.offers La fp (.num w) then continue
        -- a read in a later record, where on every path σ changed no register the code may read from
        -- there: it is as the read alone
        if let (some i₀, some iσ, some env, some gt) :=
            ((σ.map (·.2.1)).min?, (σ.map (·.2.1)).max?, La.envs[t]?, g.th[t]?) then
          if iσ < i then
            let s' := (gt.sts[i]?).getD gt.s
            let live := readsFrom env.code s'.pc
            if xss.all fun xs => let s := (xs[i - 1 - i₀]?).getD gt.s
                TState.same [] s s' && !live.any fun r => s.regs r != s'.regs r then continue
        for v in placed (fp.map La.bits).sum w ((fp.head?.map (La.widthsAt ws)).getD []) dom do
          if v == w || (!σ.isEmpty && inert.contains (x, v)) then continue
          let σ' := σ ++ [(t, i, j, .num v)]
          let alt := g.alters La dom rd t (σ'.map fun (_, q, y, u) => (q, y, u))
          if alt matches .same then
            -- a value that alone changes nothing (the state after each line, `GT.sts`), in a record updating no data
            -- (`Item.updates`), reaches no register a line reads and no read of another record, so it changes nothing
            -- together with others either
            if σ.isEmpty && !(((g.th[t]?).bind (·.recs[i]?)).all (·.items.any Item.updates)) then
              inert := inert.insert (x, v)
            continue
          if specs ≥ specBound then
            res := { res with gap := some "speculation bound" }
            break
          specs := specs + 1
          if let .states xss' := alt then
            work := work ++ [(σ', x + 1, xss')]
            continue
          let rp := ({ runs := g.th.map (·.recs), val := fun _ _ _ => none } : Replay).keeping σ'
          let (gs, gap', o') := growAll La dom (some rp) warps fuel maxProgs
          res := { res with opened := res.opened || o' }
          if let some why := gap' then
            res := { res with gap := some why }
            break
          -- those whose writes can give the last speculated read its value,
          -- then those differing from `g` (`GS.differs`)
          let (yes, no) := gs.partition fun g' => g'.offers La fp (.num v)
          res := { res with polled := res.polled || no.any (·.polled) }
          todo := todo ++ yes ++ no.filter g.differs
        if res.gap.isSome then break
  -- the stall searches of the programs the loop did not walk whole (it ended at a gap or a bound)
  for (g, P, abs) in grown.toList.drop walked do
    if g.ended || !La.scheduled (g.th.toList.map (·.recs.toList)) !(g.th.any (·.stuck)) then continue
    if let some why ← tick { res with programs := seen.length } then
      return { res with stall := res.stall <|> some why, programs := seen.length }
    if progress res then
      let (sampled, hang) := P.hangs
        (fun D W => La.cancelsDone P D && (g.performs La dom P abs D W).isSome) (sample := true)
      res := { res with sourceSample := res.sourceSample || sampled }
      match hang with
      | some (some (D, waits, W)) =>
        res := { res with hangs := true, runs := res.runs ++ if res.room "hang" == 0 then [] else
          ((g.performs La dom P abs D W).map fun steps =>
            g.hangRuns La P abs finals D waits W steps (res.room "hang")).getD [] }
      | some none => pure ()
      | none => res := { res with stall := res.stall <|> some "stall search undecided" }
    else if !res.hangs then res := { res with stall := res.stall <|> some "stall search not run" }
    if need res then return { res with stopped := true, programs := seen.length }
  -- a paired lane's wait its caller does not try (`Launch.waits`): a hang that needs it is unsearched
  let untried := !La.waits.contains true && La.envs.any fun e => e.pair.isSome &&
    e.code.any fun (_, i) => i matches .dealloc .. | .relinquish
  return { res with programs := seen.length,
                    stall := res.stall <|> if untried && !res.hangs then some "a paired lane's wait not tried" else none }

end Lachesis

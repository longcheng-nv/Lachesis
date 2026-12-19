import Proofs.Kit.Facts

/-!
# Kernel proofs: one step of a line

A line's step is the model's `step`, which may have none (a fault, an unwritten operand, any condition `step` states).
Where it has one, `post_of_step` reads it: where the line's guard holds, its instruction's (`Instr.step`); where it
fails, no event and the next line. The tactics read a step off those definitions on the concrete line, so no
instruction has a case here:
* `kstep` (backward, below): after a valid step at a line, the record and state the instruction's step gave;
* `kprog` (forward, `Proofs/Kit/Kit.lean`): at a line whose registers were written, a valid step.
The forward direction needs a value for each choice a step takes from outside the thread (`Choice`); what it needs is
stated once, of the values' kinds (`Loaded.exists`, `exists_nat_lt`), and `simp` finds the rest from the step's own
conditions (a register computation's value from `AluOp.gives`, on the line's own operation).
-/

namespace Lachesis

set_option linter.unusedSectionVars false

variable {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L}

/-- A written register's value. -/
theorem num_reg {x : R} {n : Nat} (h : s.regs x = some n) : s.num env (.reg x) = n := by
  simp [TState.num, TState.val, h]

/-- A natural number at width `w`: its remainder modulo `2 ^ w`. -/
@[simp] theorem ofInt_natCast (w n : Nat) : ofInt w (n : Int) = n % 2 ^ w := by
  simp only [ofInt]; norm_cast

/-- A written register's value as an address `[x]` (`[x+0]`, `Src.disp`): its value at the register's width `w`. -/
theorem num_disp {x : R} {n w : Nat} (h : s.regs x = some n) : s.num env (.disp x w 0) = n % 2 ^ w := by
  simp [TState.num, TState.val, h]

/-- A register can hold the number any read value gives (`Loaded`). -/
@[simp] theorem Loaded.exists (k : Nat) (v : Val) : ∃ n, Loaded k v n := by
  cases v <;> simp [Loaded]

/-- A one-element floating-point computation's lane (`AluOp.lanes`): the exact operation on each operand's low `f.bits`
bits, saturated where `.sat` is set, rounded once into `f`. -/
theorem AluOp.lanes_flt_one (o : Float.Arith) (f : Float.Fmt) (m : Float.Mode) (ftz sat : Bool) (xs : List Nat) :
    (AluOp.flt o f 1 m ftz sat).lanes xs = some (f,
      [let x := o.eval m (xs.map fun x => f.ex ftz (x % 2 ^ f.bits))
       f.round m ftz false (if sat then x.sat else x)]) := by
  simp [AluOp.lanes, List.range_one, bits]

/-- PTX gives a one-element floating-point computation its `AluOp.apply` value (where `f.canon` is an `f.bits`-bit NaN
of `f`): the rounded value, or `f.canon` where PTX leaves the NaN open. -/
theorem AluOp.gives_flt_apply (o : Float.Arith) {f : Float.Fmt} (m : Float.Mode) (ftz sat : Bool) (xs : List Nat)
    (hc : f.canon < 2 ^ f.bits ∧ (f.model f.canon).isNaN = true) :
    (AluOp.flt o f 1 m ftz sat).gives xs ((AluOp.flt o f 1 m ftz sat).apply xs) = true := by
  have hl := AluOp.lanes_flt_one o f m ftz sat xs
  generalize (let x := o.eval m (xs.map fun x => f.ex ftz (x % 2 ^ f.bits))
    f.round m ftz false (if sat then x.sat else x)) = y at hl
  cases y with
  | none =>
    simp [AluOp.gives, AluOp.unspec, AluOp.apply, hl, bits, hc.1, Nat.mod_eq_of_lt hc.1, hc.2]
  | some r => simp [AluOp.gives, AluOp.unspec, hl]

/-- PTX gives a one-element `.f32` computation its `AluOp.apply` value. -/
theorem AluOp.gives_f32_apply (o : Float.Arith) (m : Float.Mode) (ftz sat : Bool) (xs : List Nat) :
    (AluOp.flt o Float.f32 1 m ftz sat).gives xs ((AluOp.flt o Float.f32 1 m ftz sat).apply xs) = true :=
  AluOp.gives_flt_apply o m ftz sat xs (by decide)

/-- PTX gives a one-element `.f32` computation some value: its rounded one, or a NaN where it leaves the NaN open. -/
theorem AluOp.exists_gives_f32 (o : Float.Arith) (m : Float.Mode) (ftz sat : Bool) (xs : List Nat) :
    ∃ n, (AluOp.flt o Float.f32 1 m ftz sat).gives xs n = true :=
  ⟨_, AluOp.gives_f32_apply o m ftz sat xs⟩

/-- Where a one-element floating-point computation rounds to `some r` (not an unspecified NaN), `r` is the one value
PTX gives (`AluOp.gives`). -/
theorem AluOp.gives_flt_some {o : Float.Arith} {f : Float.Fmt} {m : Float.Mode} {ftz sat : Bool} {xs : List Nat}
    {r y : Nat}
    (hr : f.round m ftz false (if sat then (o.eval m (xs.map fun x => f.ex ftz (x % 2 ^ f.bits))).sat
           else o.eval m (xs.map fun x => f.ex ftz (x % 2 ^ f.bits))) = some r) :
    (AluOp.flt o f 1 m ftz sat).gives xs y = true ↔ y = r := by
  have hl := AluOp.lanes_flt_one o f m ftz sat xs
  dsimp only at hl
  rw [hr] at hl
  simp [AluOp.gives, AluOp.unspec, AluOp.apply, hl]

/-- Where a one-element floating-point computation rounds to `none` (an unspecified NaN), PTX gives every `f.bits`-bit
NaN of `f` (`AluOp.gives`). -/
theorem AluOp.gives_flt_none {o : Float.Arith} {f : Float.Fmt} {m : Float.Mode} {ftz sat : Bool} {xs : List Nat}
    {y : Nat}
    (hr : f.round m ftz false (if sat then (o.eval m (xs.map fun x => f.ex ftz (x % 2 ^ f.bits))).sat
           else o.eval m (xs.map fun x => f.ex ftz (x % 2 ^ f.bits))) = none) :
    (AluOp.flt o f 1 m ftz sat).gives xs y = true ↔ y < 2 ^ f.bits ∧ (f.model y).isNaN = true := by
  have hl := AluOp.lanes_flt_one o f m ftz sat xs
  dsimp only at hl
  rw [hr] at hl
  simp [AluOp.gives, AluOp.unspec, hl, bits]
  intro h; rw [Nat.mod_eq_of_lt h]

/-- A rounded `.f32` value has 32 bits. -/
theorem Float.f32_round_lt {m : Float.Mode} {ftz sf : Bool} {x : Float.Ex} {r : Nat}
    (h : Float.f32.round m ftz sf x = some r) : r < 2 ^ 32 := by
  have hs : ∀ neg, Float.f32.sign neg ≤ 2 ^ 31 := by intro neg; cases neg <;> decide
  have hm : Float.f32.maxFin = 0x7F7FFFFF := by decide
  have hi : ∀ neg, Float.f32.inf neg = some (Float.f32.sign neg + 0x7F800000) := by intro neg; cases neg <;> decide
  cases x with
  | nan c => cases c <;> simp [Float.Fmt.round] at h; rw [← h]; decide
  | inf neg =>
    have := hs neg
    simp only [Float.Fmt.round, hi, hm] at h
    split at h <;> (simp only [Option.some.injEq] at h; omega)
  | num neg n d q =>
    have := hs neg
    simp only [Float.Fmt.round, hi, hm] at h
    split_ifs at h <;> (simp only [Option.some.injEq] at h; omega)

/-- Every value PTX gives a one-element `.f32` computation has 32 bits. -/
theorem AluOp.gives_f32_lt {o : Float.Arith} {m : Float.Mode} {ftz sat : Bool} {xs : List Nat} {y : Nat}
    (h : (AluOp.flt o Float.f32 1 m ftz sat).gives xs y = true) : y < 2 ^ 32 := by
  cases hr : Float.f32.round m ftz false
      (if sat then (o.eval m (xs.map fun x => Float.f32.ex ftz (x % 2 ^ Float.f32.bits))).sat
       else o.eval m (xs.map fun x => Float.f32.ex ftz (x % 2 ^ Float.f32.bits))) with
  | none => exact ((AluOp.gives_flt_none hr).1 h).1
  | some r => rw [(AluOp.gives_flt_some hr).1 h]; exact Float.f32_round_lt hr

/-- A valid step of an unguarded register computation: no event, and its destination gets a value PTX gives
(`AluOp.gives`). -/
theorem valid_alu_gives {o : AluOp} {d : R} {srcs : List (Src R)}
    (hc : env.code[s.pc]? = some (none, .alu o d srcs)) (h : Valid env s r s') :
    r = ⟨[], []⟩ ∧ ∃ n, o.gives (srcs.map (s.num env)) n = true ∧ s' = (s.set d n).adv := by
  obtain ⟨n, h⟩ := valid_line hc h
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, h⟩ := h
  rw [← TState.map_num_of_mapM hw] at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨⟨-, hg⟩, rfl, rfl⟩ := h
  exact ⟨rfl, n, hg, rfl⟩

-- an operation on no floating-point value has no elements, its value `AluOp.apply`'s
attribute [simp] AluOp.lanes

/-- A number below a positive bound exists (`havoc`'s value). -/
@[simp] theorem exists_nat_lt (n : Nat) : (∃ c, c < n) ↔ 0 < n := ⟨fun ⟨_, h⟩ => by omega, fun h => ⟨0, h⟩⟩

-- proved by `simp`, not `rfl`: a `rfl` lemma rewrites a step's guard condition but not its `Decidable` instance, which
-- then blocks `Option.guard_eq_some'`
@[simp] theorem AluOp.apply_mov (x : Nat) : AluOp.apply .mov [x] = x := by simp [AluOp.apply]

/-- **A line's step, where it has one**: where its guard holds, its instruction's; where it fails, no event and the
next line. -/
theorem post_of_step {g : Guard R} {i : Instr R} (h : ∃ c, step env s g i c = some (r, s')) :
    (g.eval env s = some true ∧ ∃ c, Instr.step env s i c = some (r, s')) ∨
      (g.eval env s = some false ∧ r = ⟨[], []⟩ ∧ s' = s.adv) := by
  obtain ⟨c, h⟩ := h
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, b, hb, h⟩ := h
  cases b
  · simp at h
    exact .inr ⟨hb, by aesop⟩
  · exact .inl ⟨hb, c, by simpa using h⟩

/-- A copy's or commit's destinations without a mask: the one window (`Env.dests`). -/
@[simp] theorem Env.dests_none (w : Win) : env.dests w none = [(w, some)] := rfl

/-- **The stepping tactic.** `kstep hcode hpc hv [lemmas]` closes the goal after a valid step `hv` from the line
`hpc : s.pc = k` of a code `hcode : env.code = …`: it reads the line off the code, takes the step's record and state
from `post_of_step` (each case of a guard) and the model's `Instr.step` on the line's instruction, reading its
registers' values from the annotation's hypothesis `hA` (unfolded first, where there is one), substitutes them,
and closes each case by `simp_all` with `lemmas` (the annotation's definitions), then `aesop` (an existential's
witnesses from the hypotheses). A case left open stays a goal. -/
syntax "kstep " term:max term:max term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| kstep $hcode $hpc $hv $[[$ls,*]]?) => do
    let ls := ls.getD ⟨#[]⟩
    let hA := Lean.mkIdent `hA
    `(tactic| (
      unfold Valid at $hv:term
      simp only [$hcode:term, $hpc:term, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, List.getElem?_nil, $ls,*] at $hv:term
      all_goals have hp := post_of_step $hv
      all_goals clear $hv:term
      all_goals try simp only [$ls,*] at $hA:ident
      all_goals try casesm* _ ∧ _, ∃ _, _
      all_goals try simp [Guard.eval, TState.val, Instr.step, loadStep, Env.elems_one, List.length_eq_one_iff, Option.bind_eq_some_iff,
        Option.map_eq_some_iff, AluOp.gives, AluOp.unspec, AluOp.arity, *] at hp
      all_goals try simp only [$ls,*] at *
      all_goals casesm* _ ∨ _, _ ∧ _, ∃ _, _
      all_goals (subst_vars; try simp_all [AluOp.apply_mov, $ls,*])
      all_goals try aesop))

/-! ## Reading a matrix instruction's step

A rendezvous (`meetStep`), a `tcgen05` instruction's (`tcStep`, `tcIssue`), an MMA's and a `tcgen05.ld`'s step, read
off their definitions: the record and state where the checks hold, the failed meeting where they do not; and what an
MMA's write carries: its packed words (`bits_pack`), D's element at a row and column (`Mma.outs_get`). -/

/-- **A rendezvous step, read**: the meeting's checks hold, the record the meeting's events then `rest` and the state
`s0` one meeting on; or they fail, the meeting alone and a fault. -/
theorem meetStep_cases {s s0 s' : TState R} {i : Instr R} {x : Nat} {ord ok : Bool} {mt : Meet}
    {rest : List (List (Ev L))} {r : StepOut L} (h : meetStep env s i x ord mt rest (some s0) ok = some (r, s')) :
    ((MeetOk s mt.1 && ok) = true ∧ r = ⟨syncEvs env s x ord mt ++ rest, []⟩ ∧
        s' = { s0 with meets := s0.meets + 1 }.adv) ∨
    ((MeetOk s mt.1 && ok) = false ∧ r = ⟨[[meetEv env s x mt.1]], []⟩ ∧ s' = { s with fault := true }) := by
  simp only [meetStep, Option.bind_eq_bind, Option.pure_def] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨-, -, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [Option.map_some, Option.getD_some, Option.some.injEq] at h
  cases hall : (MeetOk s mt.1 && ok)
  · simp only [hall, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
    exact .inr ⟨rfl, h.1.symm, h.2.symm⟩
  · simp only [hall, ↓reduceIte, Prod.mk.injEq] at h
    exact .inl ⟨rfl, h.1.symm, h.2.symm⟩

/-- An allocator step (`tcStep`): the performing lane's stages `rest` exist, and the rendezvous with them, then the
stages `after` every lane takes. -/
theorem tcStep_cases {s s' : TState R} {i : Instr R} {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev L)))}
    {after : List (List (Ev L))} {r : StepOut L} (h : tcStep env s i x mt rest after = some (r, s')) :
    ∃ rs', (if env.leads then rest () else some []) = some rs' ∧
      (((MeetOk s mt.1 && ArgOk x mt.1) = true ∧ r = ⟨syncEvs env s x false mt ++ (rs' ++ after), []⟩ ∧
          s' = { s with meets := s.meets + 1 }.adv) ∨
        ((MeetOk s mt.1 && ArgOk x mt.1) = false ∧ r = ⟨[[meetEv env s x mt.1]], []⟩ ∧
          s' = { s with fault := true })) := by
  unfold tcStep at h
  by_cases hl : env.leads = true
  · simp only [hl, ↓reduceIte] at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs', hrs, h⟩ := h
    exact ⟨rs', hrs, meetStep_cases h⟩
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    exact ⟨[], rfl, meetStep_cases h⟩

/-- A `tcgen05.ld`'s or `st`'s step (`tcIssue`): its issue, then the rendezvous, its unit `u` either way. -/
theorem tcIssue_cases {s s0 s' : TState R} {i : Instr R} {x : Nat} {mt : Meet} {c : AsyncOp}
    {u : List (Access L Nat .unit)} {r : StepOut L} (h : tcIssue env s i x mt c u s0 = some (r, s')) :
    ((MeetOk s mt.1 && ArgOk x mt.1) = true ∧
        r = ⟨[.issue c] :: syncEvs env s x false mt, [u]⟩ ∧ s' = { s0 with meets := s0.meets + 1 }.adv) ∨
      ((MeetOk s mt.1 && ArgOk x mt.1) = false ∧ r = ⟨[[.issue c], [meetEv env s x mt.1]], [u]⟩ ∧
        s' = { s with fault := true }) := by
  unfold tcIssue at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨r', s''⟩, hm, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rcases meetStep_cases hm with ⟨ho, rfl, rfl⟩ | ⟨ho, rfl, rfl⟩
  · exact .inl ⟨ho, by simp, rfl⟩
  · exact .inr ⟨ho, by simp, rfl⟩

/-- **A multiply's step, read**, for the multiply `x` the thread's registers give (`Env.mmaOf`): its form and
arithmetic, its reads and D's cells, the words written those `Mma.outs` gives, its record (one read per operand, one
write of D's cells) and the next line. -/
theorem mmaStep_cases {s s' : TState R} {k : MmaKind} {d a b i en : Src R} {o : Nat}
    {aT : Option Nat} {ms : List (Src R)} {cs : List (List Val × List Nat)} {r : StepOut L} {x : Mma}
    (hp : env.pair = none) (hx : env.mmaOf s k d o a aT b i ms en = some x)
    (h : Instr.step env s (.mma k d o a aT b i ms en) cs = some (r, s')) :
    x.ok ∧ ∃ vs ws, cs = [(vs, ws)] ∧ ∃ f, x.arith env.arch = some f ∧ ∃ rd, env.mmaReads x = some rd ∧ ∃ ds, env.mmaCells x = some ds ∧
      vs.length = rd.length ∧ ws.length = (x.outs f vs).length ∧
      (∀ p ∈ (x.outs f vs).zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)) ∧
      r = ⟨[[.issue (.mma x.d (x.m, x.n) (if x.aTmem then some x.a else none))]],
        [(rd.zip vs).map (fun ((fp, op), v) => ⟨fp, .read .weak (.feed op) v⟩) ++
          if ds.isEmpty then [] else [⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩]]⟩ ∧
      s' = s.adv := by
  have hs : env.sides = some [.own] := by simp [Env.sides, hp]
  simp only [Instr.step, Option.bind_eq_bind, hx, hs, Option.bind_some, List.length_singleton,
    Option.bind_eq_some_iff, guard, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, hok, f, hf, us, hus, rfl, rfl⟩ := h
  split at hok
  · rename_i hok'
    obtain ⟨⟨vs, ws⟩, rfl⟩ : ∃ c, cs = [c] := match cs, hok'.2 with
      | [c], _ => ⟨c, rfl⟩
    simp only [List.length_singleton, List.range_one, List.zip_cons_cons, List.zip_nil_left, List.mapM_cons,
      List.mapM_nil, List.getElem?_cons_zero, Side.own, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      guard, Option.pure_def, Option.some.injEq] at hus
    obtain ⟨u, ⟨rd, hrd, ds, hds, _, hg, rfl⟩, _, rfl, rfl⟩ := hus
    split at hg
    · rename_i hg'
      exact ⟨hok'.1, vs, ws, rfl, f, hf, rd, hrd, ds, hds, hg'.1, hg'.2.1, hg'.2.2, rfl, rfl⟩
    · cases hg
  · cases hok

/-- **A `tcgen05.ld`'s step, read**: the cells at its address, the values it takes (one 4-byte number each), and its
issue and rendezvous (`tcIssue`) with the unit reading them. -/
theorem tcLdStep_cases {s s' : TState R} {sh : TcShape} {ds : List R} {t : Src R} {o : Nat}
    {h : Nat} {mt : Meet} {cs : List (Val × Nat)} {r : StepOut L}
    (hv : Instr.step env s (.tcLd sh ds t o h) (mt, cs) = some (r, s')) :
    ∃ a, s.val env t = some a ∧ ∃ ls, env.tcCells sh ds.length ((a + o) % 2 ^ 32) h = some ls ∧
      cs.length = ds.length ∧ (∀ c ∈ cs, Loaded 4 c.1 c.2) ∧
      tcIssue env s (.tcLd sh ds t o h) ((a + o) % 2 ^ 32) mt .tcLd
        ((ls.zip cs).map fun (l, v, _) => ⟨[l], .read .weak (.feed .tmem) v⟩) ((ds.zip cs).foldl (fun t (d, _, n) => t.set d n) s) =
        some (r, s') := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨a, ha, ls, hls, x, hg, hv⟩ := hv
  simp only [guard] at hg
  split at hg
  · rename_i hc
    exact ⟨a, ha, ls, hls, hc.1, hc.2, hv⟩
  · cases hg

/-! ## Giving a matrix instruction's step

The converse readings, for progress: where the checks hold, the step a rendezvous, an allocator instruction, a
`tcgen05.ld` and an MMA have, from their definitions. -/

/-- **A line's valid step, given**: unguarded, the instruction's step. -/
theorem valid_of {i : Instr R} {c : Choice i}
    (hc : env.code[s.pc]? = some (none, i)) (hf : s.fault = false)
    (h : Instr.step env s i c = some (r, s')) : Valid env s r s' := by
  unfold Valid; rw [hc]
  exact ⟨c, by simp [step, hf, Guard.eval, h]⟩

/-- **A rendezvous step, given**: under a full mask with the meeting's checks holding, the meeting's events then `rest`,
one meeting on from `s0`. -/
theorem meetStep_some {s s0 : TState R} {i : Instr R} {x : Nat} {ord ok : Bool} {mt : Meet} {rest : List (List (Ev L))}
    {m : Src R} (hm : i.mask = some m) (hfull : s.val env m = some full) (hok : (MeetOk s mt.1 && ok) = true) :
    meetStep env s i x ord mt rest (some s0) ok =
      some (⟨syncEvs env s x ord mt ++ rest, []⟩, { s0 with meets := s0.meets + 1 }.adv) := by
  simp [meetStep, hm, hfull, hok, guard, full]

/-- **An allocator step, given** (`tcStep`): the performing lane's stages `rs'`, the meeting's checks holding. -/
theorem tcStep_some {s : TState R} {i : Instr R} {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev L)))}
    {after rs' : List (List (Ev L))} {m : Src R} (hrs : (if env.leads then rest () else some []) = some rs')
    (hm : i.mask = some m) (hfull : s.val env m = some full) (hok : (MeetOk s mt.1 && ArgOk x mt.1) = true) :
    tcStep env s i x mt rest after =
      some (⟨syncEvs env s x false mt ++ (rs' ++ after), []⟩, { s with meets := s.meets + 1 }.adv) := by
  unfold tcStep
  by_cases hl : env.leads = true
  · simp only [hl, ↓reduceIte] at hrs ⊢
    simp only [hrs, Option.bind_eq_bind, Option.bind_some]
    exact meetStep_some hm hfull hok
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrs ⊢
    subst hrs
    simp only [Option.bind_eq_bind, Option.bind_some, List.nil_append]
    exact meetStep_some hm hfull hok

/-- **A `tcgen05.ld`'s step, given**: its address register `a`, its cells, a 4-byte number for each register, the
meeting's checks holding at its address. -/
theorem tcLdStep_some {s : TState R} {sh : TcShape} {ds : List R} {t : Src R} {o h a : Nat} {mt : Meet}
    {cs : List (Val × Nat)} {ls : List L} (ht : s.val env t = some a)
    (hls : env.tcCells sh ds.length ((a + o) % 2 ^ 32) h = some ls)
    (hcs : cs.length = ds.length) (hL : ∀ c ∈ cs, Loaded 4 c.1 c.2)
    (hok : (MeetOk s mt.1 && ArgOk ((a + o) % 2 ^ 32) mt.1) = true) :
    ∃ s', Instr.step env s (.tcLd sh ds t o h) (mt, cs) =
      some (⟨[.issue .tcLd] :: syncEvs env s ((a + o) % 2 ^ 32) false mt,
        [(ls.zip cs).map fun (l, v, _) => ⟨[l], .read .weak (.feed .tmem) v⟩]⟩, s') := by
  simp only [Instr.step, Option.bind_eq_bind, ht, hls, Option.bind_some, guard]
  rw [if_pos ⟨hcs, hL⟩]
  simp only [Option.bind_some, tcIssue]
  rw [meetStep_some (by rfl) rfl hok]
  exact ⟨_, rfl⟩

/-- **A multiply's step, given**, for the multiply `x` the thread's registers give (`Env.mmaOf`): its form and
arithmetic hold, its reads and D's cells exist, and the values read and words written are as many as its reads and
outputs, each word 32 bits and the output where it has one. -/
theorem mmaStep_some {s : TState R} {k : MmaKind} {d a b i en : Src R} {o : Nat} {aT : Option Nat} {ms : List (Src R)}
    {vs : List Val} {ws : List Nat} {x : Mma} (hp : env.pair = none) (hx : env.mmaOf s k d o a aT b i ms en = some x)
    (hok : x.ok = true)
    {f : (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat} (hf : x.arith env.arch = some f)
    {rd : List (List L × AsyncOperand)} (hrd : env.mmaReads x = some rd) {ds : List L} (hds : env.mmaCells x = some ds)
    (h1 : vs.length = rd.length) (h2 : ws.length = (x.outs f vs).length)
    (h3 : ∀ p ∈ (x.outs f vs).zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)) :
    Instr.step env s (.mma k d o a aT b i ms en) [(vs, ws)] =
      some (⟨[[.issue (.mma x.d (x.m, x.n) (if x.aTmem then some x.a else none))]],
        [(rd.zip vs).map (fun ((fp, op), v) => ⟨fp, .read .weak (.feed op) v⟩) ++
          if ds.isEmpty then [] else [⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩]]⟩, s.adv) := by
  have hs : env.sides = some [.own] := by simp [Env.sides, hp]
  simp only [Instr.step, Option.bind_eq_bind, hx, hs, List.length_singleton, List.range_one, List.zip_cons_cons,
    List.zip_nil_left, List.mapM_cons, List.mapM_nil, List.getElem?_cons_zero, Side.own, guard, hok, and_self,
    ↓reduceIte, Option.pure_def, Option.bind_some, hf, hrd, hds]
  rw [if_pos ⟨h1, h2, h3⟩]
  rfl

/-- **The `jj`th 32-bit slice of words packed 32 bits apiece is the `jj`th word** (an MMA's one write of D, `Step`). -/
theorem bits_pack : ∀ (ws : List Nat), (∀ w ∈ ws, w < 2 ^ 32) → ∀ (jj w : Nat), ws[jj]? = some w →
    bits (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0) (32 * jj) 32 = w
  | [], _, _, _, h => by simp at h
  | w0 :: ws, hb, 0, w, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [bits, List.foldr_cons, Nat.mul_zero, pow_zero, Nat.div_one]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hb _ (by simp))]
  | w0 :: ws, hb, jj + 1, w, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := bits_pack ws (fun w hw => hb w (by simp [hw])) jj w h
    simp only [bits, List.foldr_cons] at ih ⊢
    generalize List.foldr (fun w acc => w + 2 ^ 32 * acc) 0 ws = F at ih ⊢
    have hF : (w0 + 2 ^ 32 * F) / 2 ^ 32 = F := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt (hb w0 (by simp)), Nat.zero_add]
    rw [show 32 * (jj + 1) = 32 + 32 * jj by omega, pow_add, ← Nat.div_div_eq_div_mul, hF, ih]

/-- **The flattening of lists of length `n`, at `n·r + c`**, is list `r`'s element `c`. -/
theorem flatten_getElem? {β : Type} {n : Nat} : ∀ {zs : List (List β)}, (∀ z ∈ zs, z.length = n) → ∀ {r c : Nat},
    c < n → zs.flatten[n * r + c]? = (zs[r]?).bind (·[c]?)
  | [], _, r, c, _ => by simp
  | z :: zs, hl, 0, c, hc => by
    simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero, Option.bind_some]
    rw [List.getElem?_append_left (by rw [hl z (by simp)]; exact hc)]
  | z :: zs, hl, r + 1, c, hc => by
    simp only [List.flatten_cons, List.getElem?_cons_succ]
    have hz := hl z (by simp)
    rw [Nat.mul_succ, List.getElem?_append_right (by rw [hz]; omega), hz,
      show n * r + n + c - n = n * r + c by omega]
    exact flatten_getElem? (fun z' hz' => hl z' (by simp [hz'])) hc

/-- **A single CTA's MMA D element at row `r`, column `c`**, without accumulation and with every row written:
`f` on A's row `r` and B's column `c`, each cut from the value read. -/
theorem Mma.outs_get {x : Mma} {f : (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    {vs : List Val} {vA vB r c : Nat} {ea eb : { xs : List Nat // xs.length = x.kind.k }} (hacc : x.accumulate = false)
    (hrows : x.rows = List.range x.m) (hA : vs[0]? = some (.num vA)) (hB : vs[1]? = some (.num vB)) (hr : r < x.m)
    (hc : c < x.n)
    (hea : ea.1 = (List.range x.kind.k).map fun k => bits (vA / 2 ^ (x.kind.k * (8 * x.kind.bytes) * r) %
      2 ^ (x.kind.k * (8 * x.kind.bytes))) (8 * x.kind.bytes * k) (8 * x.kind.bytes))
    (heb : eb.1 = (List.range x.kind.k).map fun k => bits (vB / 2 ^ (x.kind.k * (8 * x.kind.bytes) * c) %
      2 ^ (x.kind.k * (8 * x.kind.bytes))) (8 * x.kind.bytes * k) (8 * x.kind.bytes)) :
    (x.outs f vs)[x.n * r + c]? = some (f ea eb 0) := by
  obtain ⟨la, pa⟩ := ea
  obtain ⟨lb, pb⟩ := eb
  dsimp only at hea heb
  subst hea heb
  unfold Mma.outs
  simp only [hacc, hrows, hA, Bool.false_eq_true, ↓reduceIte, List.flatMap_def]
  rw [flatten_getElem? (n := x.n) (fun z hz => by rcases List.mem_map.1 hz with ⟨⟨_, _⟩, _, rfl⟩; simp) hc]
  simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_range hr, List.getElem?_range hc,
    Option.map_some, Option.bind_some, Nat.zero_add, Option.bind_eq_bind]
  simp only [Nat.div_one, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, Nat.add_zero, hB]
  rfl

/-- **A `W`-bit cut, then a `b`-bit slice inside it at `a`**, is the slice of the whole. -/
theorem bits_mod (x W a b : Nat) (h : a + b ≤ W) : x % 2 ^ W / 2 ^ a % 2 ^ b = x / 2 ^ a % 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < b
  · have : i + a < W := by omega
    simp [hi, this]
  · simp [hi]

/-- **A 16-bit slice at byte `p`** is bytes `p` and `p + 1`. -/
theorem half_bytes (x p : Nat) : x / 2 ^ (8 * p) % 2 ^ 16 = x / 256 ^ p % 256 + 256 * (x / 256 ^ (p + 1) % 256) := by
  rw [show (2 : Nat) ^ 16 = 256 * 256 from rfl, Nat.mod_mul, Nat.pow_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

/-! ## An MMA's words

What the converse readings need of the MMA's write: every D element its arithmetic gives is a 32-bit word. -/

/-- An element of a list zipped with its own image under `g`: `g` of its first. -/
theorem mem_zip_map {α β : Type} {l : List α} {g : α → β} {p : α} {v : β} (h : (p, v) ∈ l.zip (l.map g)) :
    v = g p := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · rfl
    · exact ih h

/-- An `f32` rounding gives a 32-bit word: a finite value's bits, or an infinity's. -/
theorem roundD_f32 {s q : Int} {v : Nat} (h : Numerics.roundD Float.f32 s q = some v) : v < 2 ^ 32 := by
  have hm : Float.f32.maxFin = 2139095039 := by decide +kernel
  have hs : ∀ n, Float.f32.sign n ≤ 2147483648 := by intro n; cases n <;> decide +kernel
  have hi : ∀ n, (Float.f32.inf n).all (· < 2 ^ 32) = true := by intro n; cases n <;> decide +kernel
  unfold Numerics.roundD at h
  dsimp only at h
  rw [hm] at h
  rw [show (2 : ℕ) ^ 32 = 4294967296 from rfl]
  split_ifs at h
  all_goals (try (simp only [Option.some.injEq] at h; subst h))
  all_goals first
    | omega
    | (have := hs (decide (s < 0)); omega)
    | (have := hi (decide (s < 0)); rw [h] at this; simpa using this)

/-- A fold whose every step stays below `B`, from below `B`, ends below it. -/
theorem foldlM_lt {α : Type} {g : Nat → α → Option Nat} {B : Nat} (hg : ∀ c x v, g c x = some v → v < B) :
    ∀ {l : List α} {c v : Nat}, c < B → l.foldlM g c = some v → v < B
  | [], c, v, hc, h => by simp at h; omega
  | x :: l, c, v, hc, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c', hc', h⟩ := h
    exact foldlM_lt hg (hg c x c' hc') h

/-- A D element with an `f32` D is a 32-bit word (`Numerics.dot`: every chunk rounds into D's format), from a
32-bit C element. -/
theorem dot_lt {K : Numerics.Key} (hK : K.d = Float.f32) {p : Numerics.Arch}
    {a b : { xs : List Nat // xs.length = K.k }} {c v : Nat} (hc : c < 2 ^ 32) (hv : Numerics.dot K p a b c = some v) :
    v < 2 ^ 32 := by
  unfold Numerics.dot at hv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨ps, -, hv⟩ := hv
  refine foldlM_lt (fun c' y v' hv' => ?_) hc hv
  unfold Numerics.addChunk at hv'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv'
  obtain ⟨dc, -, hv'⟩ := hv'
  rw [hK] at hv'
  exact roundD_f32 hv'

/-- A measured path's function is `Numerics.dot` (`Key.check`). -/
theorem check_dot {K : Numerics.Key} {g : (a b : { xs : List Nat // xs.length = K.k }) → Nat → Option Nat}
    (h : K.check = .ok g) : ∃ p, g = Numerics.dot K p := by
  unfold Numerics.Key.check at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · cases h

/-- **An MMA's D element with an `f32` D is a 32-bit word** (`Mma.arith`: D's format is `.f32` on every path it
gives), from a 32-bit C element. -/
theorem arith_lt {x : Mma} {arch : Nat} {f : (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    (h : x.arith arch = some f) {a b : { xs : List Nat // xs.length = x.kind.k }} {c v : Nat} (hc : c < 2 ^ 32)
    (hv : f a b c = some v) : v < 2 ^ 32 := by
  unfold Mma.arith at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ea, -, eb, -, u, -, h⟩ := h
  revert h
  cases hk : Numerics.Key.check
    { instr := .tc, a := ea, b := eb, c := Float.f32, d := Float.f32, k := x.kind.k, arch := arch } with
  | error e => intro h; simp [Except.toOption] at h
  | ok g =>
    intro h
    simp only [Except.toOption, Option.some.injEq] at h
    subst h
    obtain ⟨p, rfl⟩ := check_dot hk
    exact dot_lt rfl hc hv

/-- **The multiply's D elements are 32-bit words**: every `f32` D element `Mma.outs` gives, without accumulation. -/
theorem outs_lt {x : Mma} {arch : Nat} {f : (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    (hf : x.arith arch = some f) (hacc : x.accumulate = false) {vs : List Val} {v : Nat}
    (h : some v ∈ x.outs f vs) : v < 2 ^ 32 := by
  unfold Mma.outs at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨_, -, _, -, h⟩ := h
  simp only [hacc, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, rfl, h⟩ := h
  exact arith_lt hf (by simp) h

end Lachesis

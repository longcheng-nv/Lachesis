import Tools.Runner
import Lean.Data.Json

/-!
# The front end over its corpus

`lake exe frontcorpus`, run from `Lachesis/`, checks the front end in two ways and exits 1 if either fails. It is an
untrusted tool.

* **The marked kernels decode.** Each kernel that `kernels/index.json` marks `central` is decoded by
  `decodeKernelText` and gets one line: `DECODED`, with the decode's warnings (`Runner.warnings`), or the reason it
  does not decode. A marked kernel that does not decode fails the check, except that one `refusedCentral` names passes
  when it is refused by name.
* **The probes** (`Tools/ReadProbes.tsv`) hold a statement for every spelling the table reads, generated from the
  table, each with the code the front end gave it when frozen. The check generates them again and compares each frozen
  statement's code with the front end's current code. A slip in one form then changes one probe: a dropped offset, a
  swapped operand, a lost qualifier, a wrong width or scope, which comparing whole programs can miss.

`--freeze FILE` writes the probes generated now; `--jobs N` (default 16) runs `N` generations at once. The kernels and
litmus files supply qualifier spellings to start the generation from; `evtchk` judges the litmus files.
-/

namespace Lachesis.Corpus
open Lachesis Lachesis.Front

/-! ## Register numbering

A probe's code is printed with its registers renumbered by first appearance in one fixed traversal (the launch's special
registers first, then the code's lines in order, each instruction's registers in constructor order), so the frozen code
does not depend on how the front end numbers registers. -/

variable {m : Type → Type} [Monad m] {R R' : Type}

def src (f : R → m R') : Src R → m (Src R')
  | .reg r => Src.reg <$> f r
  | .imm n => pure (.imm n)
  | .shared n => pure (.shared n)
  | .disp r w k => (fun r => Src.disp r w k) <$> f r

def srcs (f : R → m R') (xs : List (Src R)) : m (List (Src R')) := xs.mapM (src f)
def osrc (f : R → m R') (o : Option (Src R)) : m (Option (Src R')) := o.mapM (src f)
def body (f : R → m R') (b : LoopBody R) : m (LoopBody R') :=
  b.mapM fun (o, d, xs) => do pure (o, ← f d, ← srcs f xs)

/-- Every register of an instruction through `f`, in constructor order. -/
def instr (f : R → m R') : Instr R → m (Instr R')
  | .ld s sp k ds a => do pure (.ld s sp k (← ds.mapM f) (← src f a))
  | .ldNc k ds a => do pure (.ldNc k (← ds.mapM f) (← src f a))
  | .st s sp k a vs => do pure (.st s sp k (← src f a) (← srcs f vs))
  | .alu o d xs => do pure (.alu o (← f d) (← srcs f xs))
  | .havoc w d xs => do pure (.havoc w (← f d) (← srcs f xs))
  | .approx g ftz d xs => do pure (.approx g ftz (← f d) (← srcs f xs))
  | .unpack w ds a => do pure (.unpack w (← ds.mapM f) (← src f a))
  | .clcQuery d h ok fld => do pure (.clcQuery (← f d) (← src f h) ok fld)
  | .bra t => pure (.bra t)
  | .brx i ts => do pure (.brx (← f i) ts)
  | .fence x => pure (.fence x)
  | .atom s sp k o d a xs => do pure (.atom s sp k o (← f d) (← src f a) (← srcs f xs))
  | .red s sp k n o a xs => do pure (.red s sp k n o (← src f a) (← srcs f xs))
  | .mbInit a n => do pure (.mbInit (← src f a) (← src f n))
  | .mbInval a => do pure (.mbInval (← src f a))
  | .arrive s sp d a n tx => do pure (.arrive s sp (← f d) (← src f a) (← src f n) (← src f tx))
  | .mbTx e sc sp a tx => do pure (.mbTx e sc sp (← src f a) (← src f tx))
  | .test sc d a ph x h => do pure (.test sc (← f d) (← src f a) ph (← src f x) (← osrc f h))
  | .waitLoop o sc d a ph x b p pos h => do
    pure (.waitLoop o sc (← f d) (← src f a) ph (← src f x) (← body f b) (← f p) pos (← osrc f h))
  | .spin s sp k d a t sg n p pos => do
    pure (.spin s sp k (← f d) (← src f a) t sg (← src f n) (← f p) pos)
  | .casSpin s sp k d a xs t sg n p pos => do
    pure (.casSpin s sp k (← f d) (← src f a) (← srcs f xs) t sg (← src f n) (← f p) pos)
  | .bar b n w => do pure (.bar (← src f b) (← src f n) w)
  | .cluArrive s => pure (.cluArrive s)
  | .cluWait => pure .cluWait
  | .barWarp x => do pure (.barWarp (← src f x))
  | .shfl md d p a b c x => do pure (.shfl md (← f d) (← f p) (← src f a) (← src f b) (← src f c) (← src f x))
  | .vote md d a ng x => do pure (.vote md (← f d) (← src f a) ng (← src f x))
  | .elect d p x => do pure (.elect (← f d) (← f p) (← src f x))
  | .redux o d a x => do pure (.redux o (← f d) (← src f a) (← src f x))
  | .activemask d => do pure (.activemask (← f d))
  | .mapa d a b => do pure (.mapa (← f d) (← src f a) (← src f b))
  | .cpBulk dw sw d s sz mb cm g => do
    let sz ← match sz with
      | .bytes k => do pure (Span.bytes (← src f k))
      | .tile cs => do pure (Span.tile (← srcs f cs))
    pure (.cpBulk dw sw (← src f d) (← src f s) sz (← osrc f mb) (← osrc f cm) g)
  | .tryCancel a mb cm => do pure (.tryCancel (← src f a) (← src f mb) (← osrc f cm))
  | .cpReduce d s k o n => do pure (.cpReduce (← src f d) (← src f s) (← src f k) o n)
  | .stAsync d xs mb => do pure (.stAsync (← src f d) (← srcs f xs) (← src f mb))
  | .cpAsync d s k n => do pure (.cpAsync (← src f d) (← src f s) k (← src f n))
  | .groupCommit b => pure (.groupCommit b)
  | .asyncWait x => pure (.asyncWait x)
  | .cpArrive i mb => do pure (.cpArrive i (← src f mb))
  | .mma k d o a aT b i ms en => do
    pure (.mma k (← src f d) o (← src f a) aT (← src f b) (← src f i) (← srcs f ms) (← src f en))
  | .tcCp d o sd => do pure (.tcCp (← src f d) o (← src f sd))
  | .commit mb cm => do pure (.commit (← src f mb) (← osrc f cm))
  | .alloc a n => do pure (.alloc (← src f a) (← src f n))
  | .dealloc t n => do pure (.dealloc (← src f t) (← src f n))
  | .relinquish => pure .relinquish
  | .tcLd sh ds t o h => do pure (.tcLd sh (← ds.mapM f) (← src f t) o h)
  | .tcSt sh t o h xs => do pure (.tcSt sh (← src f t) o h (← srcs f xs))
  | .tcWait s => pure (.tcWait s)
  | .ldmatrix tr ds a => do pure (.ldmatrix tr (← ds.mapM f) (← src f a))
  | .stmatrix tr a xs => do pure (.stmatrix tr (← src f a) (← srcs f xs))
  | .prefetchMap a => do pure (.prefetchMap (← src f a))
  | .mmaSync e c ds as_ bs cs => do pure (.mmaSync e c (← ds.mapM f) (← srcs f as_) (← srcs f bs) (← srcs f cs))
  | .setmaxnreg => pure .setmaxnreg
  | .exit => pure .exit
  | .trap => pure .trap

/-- A register's canonical number: its place in the order of first appearance. -/
def ren (r : Nat) : StateM (Array Nat) Nat := do
  let s ← get
  match s.idxOf? r with
  | some i => pure i
  | none => modify (·.push r); pure s.size

/-- A code with its leading registers (`first`: the launch's special registers), renumbered, printed. -/
def canon (first : List Nat) (code : List (Guard Nat × Instr Nat)) : String :=
  let go : StateM (Array Nat) (List Nat × List (Guard Nat × Instr Nat)) := do
    let a ← first.mapM ren
    let c ← code.mapM fun (g, i) => do
      let g ← g.mapM fun (p, b) => do pure (← ren p, b)
      pure (g, ← instr ren i)
    pure (a, c)
  reprStr (go.run' #[])

/-- Per line, for a difference's report: the code renumbered, one string per line. -/
def canonLines (first : List Nat) (code : List (Guard Nat × Instr Nat)) : List String :=
  let go : StateM (Array Nat) (List (Guard Nat × Instr Nat)) := do
    let _ ← first.mapM ren
    code.mapM fun (g, i) => do
      let g ← g.mapM fun (p, b) => do pure (← ren p, b)
      pure (g, ← instr ren i)
  (go.run' #[]).map reprStr


/-- The files under `dir` with extension `ext`, sorted. -/
def filesIn (dir : System.FilePath) (ext : String) : IO (List System.FilePath) := do
  if !(← dir.pathExists) then return []
  let fs ← dir.walkDir
  return (fs.filter (·.extension == some ext)).toList.mergeSort (·.toString ≤ ·.toString)

/-- The files of the kernels `index.json` marks `central`. -/
def centralFiles (index : System.FilePath) : IO (List String) := do
  let some j := (Lean.Json.parse (← IO.FS.readFile index)).toOption | return []
  let some ks := (j.getObjValD "kernels").getArr?.toOption | return []
  return ks.toList.filterMap fun k =>
    if (k.getObjValD "central").getBool?.toOption == some true then (k.getObjValD "file").getStr?.toOption else none

/-- The marked kernels the front end refuses by name: Triton's SM100 descriptor matmul, among the kernels studied, which
edits tensor maps. -/
def refusedCentral : List String := ["triton-descriptor-sm100.ptx"]

/-! ## Probes (`--freeze`, the check)

The probes cover every spelling the table reads. For each table entry, a first reading is found by asking the entry's
form: the reader's message names a qualifier set the form needs (`need`), or reports a missing operand, which is filled
with each of `shapes` in turn. From that reading come variants: each value of every set the form asked for
(`Rest.asked`) in place of the reading's own, or none of the set, and each shape at each operand position. A variant
is a probe where the front end reads it in `probeKernel`. -/

/-- The kernel a probe is read in: registers of each width and a predicate, a global and a shared variable, a label, a
branch table. -/
def probeKernel (stmt : String) : String :=
  ".version 9.0\n.target sm_103a\n.address_size 64\n" ++
  ".global .align 16 .b8 g[256];\n.shared .align 16 .b8 s[256];\n.visible .entry k(.param .u64 kp)\n{\n" ++
  "  .reg .b16 %h<64>;\n  .reg .b32 %r<64>;\n  .reg .b64 %rd<64>;\n  .reg .b128 %q<64>;\n  .reg .pred %p<64>;\n" ++
  "L:\n  T: .branchtargets L;\n  " ++ stmt ++ "\n  ret;\n}\n"

/-- `probeKernel`'s names, for reading one statement on its own (`readStmt`). -/
def probeEnv : Names :=
  let var := fun (x : String) (sp : Space) => (x, Bind.var { name := x, space := sp, base := 0, size := 256, align := 16 })
  let regs : List (String × PTX.Ty) := [("%h", .b 16), ("%r", .b 32), ("%rd", .b 64), ("%q", .b 128), ("%p", .pred)]
  let frame := [var "g" .global, var "s" .shared] ++
    regs.zipIdx.flatMap fun ((f, t), j) => (List.range 64).map fun i => (s!"{f}{i}", Bind.reg (64 * j + i) t)
  { name := fun x => frame.lookup x, sreg := fun s => (launchedNames.idxOf? s).map (1000 + ·) }

/-- The operand shapes tried at position `i`, its registers numbered apart from other positions'. -/
def shapes (i : Nat) : List String :=
  let r := fun (f : String) (k : Nat) => s!"{f}{10 * i + 1 + k}"
  let vec := fun (f : String) (m : Nat) => "{" ++ ", ".intercalate ((List.range m).map (r f)) ++ "}"
  [r "%r" 0, r "%rd" 0, r "%h" 0, r "%p" 0, r "%q" 0, "!" ++ r "%p" 0, r "%p" 0 ++ "|" ++ r "%p" 1,
   r "%r" 0 ++ "|" ++ r "%p" 0, "_|" ++ r "%p" 0, "_", "1", "4", "16", "32", "0f3F800000", "0d3FF0000000000000", "g",
   "s", "L", "T", s!"({r "%rd" 0})", s!"[{r "%rd" 0}]", s!"[{r "%rd" 0}+8]", s!"[{r "%r" 0}]", "[g]",
   "[g+8]", "[s]", "[s+8]", s!"[{r "%rd" 0}, {vec "%r" 2}]", vec "%r" 2, vec "%r" 4, vec "%rd" 2, vec "%rd" 4,
   vec "%h" 2, vec "%h" 4]

/-- A statement's text: the entry, its qualifiers (types last, as most syntax lines spell them), its operands. -/
def stmtText (e : String) (bag opds : List String) : String :=
  let op := e :: bag.filter (PTX.types.lookup · |>.isNone) ++ bag.filter (PTX.types.lookup · |>.isSome)
  ".".intercalate op ++ (if opds.isEmpty then "" else " " ++ ", ".intercalate opds) ++ ";"

/-- A statement read on its own against `probeEnv`: what its form asked for, or the reader's message. -/
def probeRun (e : String) (bag opds : List String) : Except String (List (List String)) := do
  let some ts := lex (stmtText e bag opds) | throw "lex"
  let some st := Stmt.of ts | throw "not a statement"
  let ((_, _, r), _) ← (readStmt table probeEnv st).run {}
  pure r.asked.toList

/-- The names a `need` lists in its message (`no what, one of .a .b: …`). -/
def needNames (m : String) : List String :=
  match (m.splitOn ", one of .").drop 1 with
  | s :: _ => ((s.splitOn ": `").headD "").splitOn " ."
  | [] => []

/-- An entry's first reading from `bag` and `opds`: its qualifiers, operands and asked sets; at most `fuel` steps deep
and as many runs as the budget (the state) allows. -/
def firstReading (e : String) : Nat → List String → List String →
    StateM Nat (Option (List String × List String × List (List String)))
  | 0, _, _ => pure none
  | fuel + 1, bag, opds => do
    let n ← get
    if n == 0 then return none
    set (n - 1)
    match probeRun e bag opds with
    | .ok asked => pure (some (bag, opds, asked))
    | .error m =>
      let ns := needNames m
      let tries := if !ns.isEmpty then ns.map fun x => (bag ++ [x], opds)
        else if (m.splitOn "an operand missing").length > 1 then (shapes opds.length).map fun x => (bag, opds ++ [x])
        else []
      for (b, o) in tries do
        if let some r ← firstReading e fuel b o then return some r
      return none

/-- An entry's statements from a first reading found from the qualifiers `bag0`, each with what it varies (its key):
the reading itself, each asked set's every value in place of the reading's (or added) and none of it, each shape at
each operand position. -/
def entryStmts (e : String) (bag0 : List String) : List (String × String) :=
  match (firstReading e 24 bag0 []).run' 2000 with
  | none => []
  | some (bag, opds, asked) =>
    let sets := asked.eraseDups
    let swap := fun (set : List String) (x : String) => match bag.findIdx? set.contains with
      | some j => bag.set j x
      | none => bag ++ [x]
    let qs := sets.flatMap fun set => (s!"no .{set.headD ""}", bag.filter (!set.contains ·)) :: set.map fun x => (s!".{x}", swap set x)
    let os := (List.range opds.length).flatMap fun i => (shapes i).map fun x => (s!"operand {i} {x}", opds.set i x)
    ("reading", stmtText e bag opds) :: qs.map (fun (k, b) => (k, stmtText e b opds)) ++ os.map fun (k, o) => (k, stmtText e bag o)

/-- The qualifiers every statement of the corpus spells after its table entry (`lookupForm`), each entry's once: the
first readings' starting points, besides none. -/
def corpusBags (texts : List String) : List (String × List String) :=
  (texts.flatMap fun t => (t.splitOn "\n").filterMap fun l =>
    let w := ((l.trimAscii.toString.splitOn " ").filter (· != "")).filter (!·.startsWith "@")
    match w.head? with
    | some op => if op.startsWith "." || op.endsWith ":" || op.startsWith "/" then none else
      let parts := (op.replace ";" "").splitOn "."
      (lookupForm table parts).map fun (_, qs) => (".".intercalate (parts.take (parts.length - qs.length)), qs)
    | none => none).eraseDups

/-- One line of reader code, on one line. -/
def oneLine (s : String) : String := " ".intercalate ((s.replace "\n" " ").splitOn " " |>.filter (· != ""))

/-- A probe statement's code as the reader reads it in `probeKernel`, or its message. -/
def probeCode (stmt : String) : Except String String := do
  let d ← decodeKernelText (probeKernel stmt)
  pure (" ; ".intercalate ((canonLines (List.range d.sregs.length) d.body).map oneLine))

/-- The probes: for each entry and each thing a statement varies, the first statement the reader reads, with its code;
and the entries with none. Starting points: none, and the qualifiers of every statement of `texts` (`corpusBags`). -/
def probes (jobs : Nat) (texts : List String) : IO (List (String × String × String) × List String) := do
  let es := (table.map (·.1)).eraseDups
  let seeds := es.map (·, []) ++ corpusBags texts
  let mut got : Std.HashMap (String × String) (String × String) := {}
  for wave in (List.range ((seeds.length + jobs - 1) / jobs)).map fun w => (seeds.drop (w * jobs)).take jobs do
    let ts : List (String × Task (List (String × String × String))) := wave.map fun (e, b) =>
      (e, Task.spawn fun _ => (entryStmts e b).filterMap fun (k, st) =>
        match probeCode st with | .ok c => some (k, st, c) | .error _ => none)
    for (e, t) in ts do
      for (k, st, c) in t.get do
        if !got.contains (e, k) then got := got.insert (e, k) (st, c)
  let ps := (got.toList.map fun ((e, _), (st, c)) => (e, st, c)).mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.1 ≤ b.2.1
  let ps := ps.eraseDups
  return (ps, es.filter fun e => !ps.any (·.1 == e))

end Lachesis.Corpus

open Lachesis Lachesis.Front Lachesis.Corpus in
def main (args : List String) : IO UInt32 := do
  let (jobs, args) := match args with
    | "--jobs" :: n :: rest => (n.toNat!, rest)
    | rest => (16, rest)
  let out ← IO.getStdout
  let root : System.FilePath := ".."
  let kernels ← filesIn (root / "kernels") "ptx"
  let litmus ← filesIn (root / "litmus") "litmus"
  let texts ← (kernels ++ litmus).mapM IO.FS.readFile
  if let ["--freeze", f] := args then
    let (ps, unread) ← probes jobs texts
    IO.FS.writeFile f ("# Tools/Corpus.lean's probes (`frontcorpus --freeze`): entry, statement, the front end's code\n" ++
      String.join (ps.map fun (e, st, c) => s!"{e}\t{st}\t{c}\n"))
    out.putStrLn s!"{ps.length} probes over {(ps.map (·.1)).eraseDups.length} entries; no first reading: {unread}"
    return 0
  -- the marked kernels
  let central ← centralFiles (root / "kernels" / "index.json")
  let mut failed := 0
  for f in kernels do
    let name := f.fileName.getD ""
    if !central.contains name then continue
    let line := match decodeKernelText (← IO.FS.readFile f) with
      | .ok d => "DECODED" ++ Runner.warnings d.warned
      | .error w => (if w.startsWith "refused" then "REFUSED\t" else "NOTCOV\t") ++ w.take 300
    let ok := line.startsWith "DECODED" || refusedCentral.contains name && line.startsWith "REFUSED"
    if !ok then failed := failed + 1
    out.putStrLn s!"{if ok then "" else "FAIL "}{line.takeWhile (· != '\t')}\t{f}{(line.dropWhile (· != '\t')).toString}"
  out.putStrLn s!"SUMMARY\tcentral kernels\t{central.length}, {failed} failing"
  -- the probes
  let (ps, unread) ← probes jobs texts
  let frozen := ((← IO.FS.readFile "Tools/ReadProbes.tsv").splitOn "\n").filterMap fun l => match l.splitOn "\t" with
    | [e, st, c] => some (e, st, c)
    | _ => Option.none
  let now := ps.map fun (_, st, c) => (st, c)
  let mut changed := 0
  for (e, st, c) in frozen do
    -- a frozen probe the generation does not produce is decoded alone
    let c' := match now.lookup st with
      | some c' => c'
      | Option.none => match probeCode st with | .error m => m | .ok c' => c'
    if c' != c then
      changed := changed + 1
      out.putStrLn s!"CHANGED\t{e}\t{st}\n    frozen: {c.take 300}\n    now:    {c'.take 300}"
  let fresh := now.filter fun (st, _) => !frozen.any (·.2.1 == st)
  for (st, _) in fresh do out.putStrLn s!"NEW\t{st}"
  out.putStrLn s!"SUMMARY\tprobes\t{frozen.length} frozen, {changed} changed, {fresh.length} new; no first reading: {unread}"
  return if failed == 0 && changed == 0 then 0 else 1

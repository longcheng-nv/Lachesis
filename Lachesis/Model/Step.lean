import Model.Model
import Model.Numerics
import Model.Approx

/-!
# The thread step

This module defines one thread's step at one instruction, and what is judged of a program built from such steps.

`step env s g i c` executes the line `(g, i)` at the thread's pc in state `s`, on choice `c`, and gives the record it
emits and the state it leaves, or none. `Instr.step` has one arm per instruction (`Syntax.lean`'s `Instr`). A record
(`StepOut`) holds the thread's own events, stage by stage, and the work of each unit its issues start. Each read carries
the value it read, so a record is all the thread exchanges with the rest of the execution. A choice (`Choice`) is what
the step takes from outside the thread, such as the value each read returns; its type depends on the instruction's
constructor alone. `Valid env s r s'`, the relation everything else is stated over, holds when some choice gives
`(r, s')`. It holds for no thread that has exited, since no instruction is at its pc.

Warp-synchronous instructions are rendezvous: each lane meets the other lanes of its warp at an instance, arrives at
the instance's word, and waits until the word counts every participant the launch gives (`syncEvs`, `meetStep`).
Completion is the memory model's own, so the model has no separate rendezvous relation. An exited thread never
arrives, so a rendezvous that needs it hangs (D-EX).

A program (`Prog`) gives each thread's environment and the launch's layout. Its executions are those whose events are
its threads' runs' events (`Prog.Executes`). What is judged of it is whether it is undefined (`Prog.Undefined`),
whether it hangs (`Prog.Hangs`), and whether it is safe (`Prog.Safe`).
-/

namespace Lachesis

set_option linter.unusedSectionVars false

/-- An atomic operation with its operands; none unless their number is the operation's: two for `cas`, one for the
others (S:27533–27543). -/
def AtomUpd.of : AtomOp → List Nat → Option AtomUpd
  | .alu o, [b] => some (.alu o b)
  | .exch, [b] => some (.exch b)
  | .cas, [b, c] => some (.cas b c)
  | .inc, [b] => some (.inc b)
  | .dec, [b] => some (.dec b)
  | _, _ => none

/-- An `mbarrier.init` count in its range (S:29127–29130). -/
def mbCount (n : Nat) : Option MbCount := if h : 0 < n ∧ n < 2 ^ 20 then some ⟨n, h⟩ else none

/-- The state that an `mbarrier.arrive` returns on reading `v`. Bit 63 is the parity of the phase it captured, the phase
before its arrive-on (S:29480–29484); the other bits are `n`, the step's choice.

Departure from PTX (choice, looser): D-TK. The state's bit 63 is the captured phase's parity, and a wait on a state
tests the phase of that parity (`Phase.odd`). PTX leaves the state's contents to the implementation, and has the state
name the phase it was returned in, the current or the immediately preceding one. PTX: S:29482–29483 ("Contents of the
state operand are implementation specific"), S:29895–29898. Basis: a choice that matches the machines: on the B300 and
the H200, states answer by the parity in bit 63 and name no phase (`hardware/ledger/decided.md`, F-mbarrier-10; on the
B300, T1404 and T1417). Within PTX's window (S:29910–29914), the parity names the phase exactly. Open: a state from
another object, or from no arrive, is undefined in PTX; here it answers by its bit 63, as on the machines. Tests:
`litmus/mbarrier/token-high-word-one-pending`. -/
def Phase.state (v : Val) (n : Nat) : Nat := n % 2 ^ 63 + 2 ^ 63 * (v.phase % 2)

/-! ## Values a step takes -/

/-- The register value that a read of `k` bytes gives: the low `k` bytes of the number read (a read of leftover contents
returns a number, `Exec.Returns`). Any value for an object's state, whose load is undefined (`Exec.Invalid`), or for
the checker's `.leftover` (some number, `Check.onLeftover`). -/
def Loaded (k : Nat) : Val → Nat → Prop
  | .num n, v => v = n % 2 ^ (8 * k)
  | _, _ => True

instance (k : Nat) (v : Val) (n : Nat) : Decidable (Loaded k v n) := by
  cases v <;> simp only [Loaded] <;> infer_instance

/-! ## `tcgen05.mma`'s operands

This section states an MMA's descriptors and geometry; its arithmetic is in `Model/Numerics.lean` (D15, D37). -/

def MmaKind.k : MmaKind → Nat | .f16 => 16 | .f8f6f4 => 32
def MmaKind.bytes : MmaKind → Nat | .f16 => 2 | .f8f6f4 => 1

/-- The element type that an instruction descriptor's code names under the kind (Table 51, S:40011–40016): under
`kind::f16`, 0 is f16 and 1 is bf16; under `kind::f8f6f4`, 0 is E4M3. E5M2 and the 6- and 4-bit types have no measured
arithmetic (`Numerics`, D15). -/
def MmaKind.elt : MmaKind → Nat → Option Float.Fmt
  | .f16, 0 => some Float.f16
  | .f16, 1 => some Float.bf16
  | .f8f6f4, 0 => some Float.e4m3
  | _, _ => none

/-- A shared memory matrix descriptor, by Table 49's fields (S:39875–39968): the matrix start address, the leading and
stride dimension byte offsets, the matrix base offset, and the swizzling mode as its span in bytes. -/
structure Desc where
  start : Nat
  leading : Nat
  stride : Nat
  base : Nat
  swizzle : Nat

/-- The descriptor a 64-bit value gives. The start address and the leading and stride offsets come from bits 0–14, 16–30
and 32–45, as 16 times their fields; each field is `matrix-descriptor-encode`'s 14 bits, so bits 14 and 30 are zero
(S:39967). The base offset comes from bits 49–51, and the span from bits 61–63 (code 0 none, 2 128 bytes, 4 64, 6 32;
S:39954–39963). None outside PTX's fixed bits: bit 15 zero (S:39889–39893), bit 31 zero (S:39907–39911), bits 46–48
`0b001` (S:39920–39924), bits 54–60 zero (S:39948–39952, its "0xb00000000" read as seven zero bits), and no swizzling
code 3, 5 or 7 (S:39965).

Departure from PTX (stricter): D229. Three valid descriptor forms are not read, so a descriptor in one of them gives
none and its instruction has no step: an absolute leading address (bit 52, S:39932–39938), `lut::b`'s offset (bit 53,
S:39940–39946), and 128-byte swizzling with 32-byte atoms (code 1, S:39960). PTX: S:39932–39946, S:39960. Basis:
`Desc.address` places only the relative offset and the other four swizzling modes. The absolute mode is `sm_103a`'s
(S:40008), and `lut::b` belongs to `.decompress::lut::b` (S:39972, S:44079–44095), which the front end does not decode.
In every production kernel studied, each descriptor has bits 52 and 53 clear and swizzling code 2. -/
def Desc.of (x : Nat) : Option Desc := do
  guard (bits x 14 2 == 0 && bits x 30 2 == 0 && bits x 46 3 == 1 && bits x 52 9 == 0)
  let w ← match bits x 61 3 with | 0 => some 0 | 2 => some 128 | 4 => some 64 | 6 => some 32 | _ => none
  pure ⟨16 * bits x 0 15, 16 * bits x 16 15, 16 * bits x 32 14, bits x 49 3, w⟩

/-- The byte address of element `(r, k)` of `e`-byte elements in PTX's canonical layouts (S:39490–39644), then swizzled
(Table 50): `L xor 16·((L/128 − base) mod (span/16))`. -/
def Desc.address (d : Desc) (mnMajor : Bool) (e r k : Nat) : Nat :=
  let w := d.swizzle
  let L := if mnMajor then
      if w = 0 then d.start + e * (r % (16 / e)) + d.stride * (r / (16 / e)) + 16 * (k % 8) + d.leading * (k / 8)
      else d.start + e * (r % (w / e)) + d.leading * (r / (w / e)) + w * (k % 8) + d.stride * (k / 8)
    else if w = 0 then d.start + d.stride * (r / 8) + 16 * (r % 8) + d.leading * (e * k / 16) + e * k % 16
    else d.start + d.stride * (r / 8) + w * (r % 8) + e * k
  if w = 0 then L else L ^^^ (16 * ((L / 128 + 8 - d.base) % (w / 16)))

/-- An instruction descriptor of `.kind::f16` or `.kind::f8f6f4`, by the fields of Table 51 the model reads
(S:40017–40226): D's type, A's and B's types, whether A and B are transposed (their major-ness, S:43050–43056), and N
and M (S:42514–42685). -/
structure IDesc where
  (dtype atype btype : Nat)
  (transA transB : Bool)
  (n m : Nat)

/-- The instruction descriptor a 32-bit value gives: D's type from bits 4–5, A's and B's from bits 7–9 and 10–12, the
transposes from bits 15 and 16, N from bits 17–22 (`N >> 3`) and M from bits 24–28 (`M >> 4`) (S:40071–40189). None
unless the other fields are zero: the reserved bits 6 and 23 (S:40086–40092, S:40174–40180) and, for these kinds,
saturation (bit 3, S:40058–40064) and, at K = 16 or 32, the K-dimension bit 29 (S:40191–40208). The sparsity selector
(bits 0–1) applies only when sparse (S:40039–40046).

Departure from PTX (stricter): D182. An instruction descriptor that is sparse (bit 2), negates A or B (bits 13, 14),
selects `.kind::f8f6f4`'s K = 64 (bit 29, S:38917–38927, S:40210–40211) or sets the maximum shift that `.ws` reads
(bits 30–31) gives none, so its `tcgen05.mma` has no step. PTX: S:40052–40056, S:40124–40144, S:40191–40225. Basis:
`Numerics.dot` has no negation, and the records measure no K = 64 path. `.sp` and `.ws` are refused by name. No
production kernel studied sets these bits in `idesc`. -/
def IDesc.of (x : Nat) : Option IDesc := do
  guard (bits x 2 2 == 0 && bits x 6 1 == 0 && bits x 13 2 == 0 && bits x 23 1 == 0 && bits x 29 3 == 0)
  pure ⟨bits x 4 2, bits x 7 3, bits x 10 3, bits x 15 1 == 1, bits x 16 1 == 1, 8 * bits x 17 6, 16 * bits x 24 5⟩

/-- An MMA's operands at issue: its instruction descriptor's fields, its kind, whether A is in Tensor Memory, D's Tensor
Memory address, A's address or descriptor, B's descriptor, `enable-input-d`, and the words of the disable-output-lane
mask. -/
structure Mma extends IDesc where
  kind : MmaKind
  aTmem : Bool
  d : Nat
  a : Nat
  b : Nat
  accumulate : Bool
  masks : List Nat

namespace Mma

/-- The forms read beyond those of the descriptors (`Desc.of`, `IDesc.of`). Outside them the MMA has no step, so the
program is undefined there. On one CTA:

* An A in Tensor Memory only for `.kind::f16`, M = 128, K-major, at lane 0.
* M of 64 or 128.
* N up to 256 in steps of 8, or of 16 for an MN-major 8-bit B (Table 48, S:38700–38944; Table 63, S:42596–42609).
* D at lane 0, or for M = 64 at lane 16, with its N columns there (`dRow`).
* No mask, or one word per 32 lanes (S:44181–44189).

Open: D's lane is a reading. PTX gives Layouts D and F as figures (S:42996–43032), and says in words only that the
half-lane layouts, F among them, keep one lane alignment across A and D (S:42949–42952). The B300 placed an M = 64 D at
lane 16 in each sub-partition's upper 16 lanes as at lane 0 in its lower 16 (T1146), and no record tried another lane.

Spanning `k` CTAs (`.cta_group::k`, `Env.sides`), each CTA's unit computes its `M/k` rows. The paired forms read are M
128 or 256 with N a multiple of 16 (Table 48, S:38700–38944), `.kind::f16`, A K-major, no mask, an A in Tensor Memory
only at M = 256 (each CTA's half is then the one-CTA M = 128 form), and D at lane 0 with its columns there (`dAt`).
Each placement is a reading: PTX gives the paired layouts by figure only (S:42958–42990). The B300 settled them for
`.kind::f16`: in 12 modes, an odd issuer and an N-major B included, every cell lay where `dAt` and `Env.mmaReads` place
it (T1544). Another kind (f8f6f4) and an MN-major A are not read until a hardware run settles them. Refused by name in
the front end: the mask under `.cta_group::2`, whose eight words PTX maps to no CTA (S:44181–44189); on the B300, bit
`128·c + L` disabled CTA `c`'s lane `L` (T1547).

Departure from PTX (stricter): D135. An A in Tensor Memory is read only for `.kind::f16` at M = 128 per CTA, K-major,
from lane 0. PTX: S:42385, S:42719–42830, S:42996–43008. Basis: `Env.mmaReads` places A's row `r` at lane `r`, two
16-bit elements to a cell, which is Layout D's placement for 16-bit elements; no other placement is modeled. -/
def ok (x : Mma) (k : Nat := 1) : Bool :=
  let step := 8 * k * (if x.kind == .f8f6f4 && x.transB then 2 else 1)
  (!x.aTmem || x.kind == .f16 && x.m == 128 * k && !x.transA && tmemLane x.a == 0 && tmemCol x.a + 8 ≤ tmemCols) &&
  (k == 1 && (x.m == 64 || x.m == 128) || k == 2 && (x.m == 128 || x.m == 256) && x.kind == .f16 && !x.transA &&
    x.masks.isEmpty) && step ≤ x.n && x.n ≤ 256 && x.n % step == 0 &&
  (if x.m == 64 then tmemLane x.d == 0 || tmemLane x.d == 16 else tmemLane x.d == 0) &&
  tmemCol x.d + (if k == 2 && x.m == 128 then x.n / 2 else x.n) ≤ tmemCols && (x.masks.isEmpty || x.masks.length == 4)

/-- How many lanes past D's address D's row `r` lies (S:42996–43050): `32·(r/16) + r mod 16` for an M = 64 D, and `r`
for an M = 128 D. -/
def dRow (x : Mma) (r : Nat) : Nat := if x.m == 64 then 32 * (r / 16) + r % 16 else r

/-- The lane and column, past D's address, of a CTA's local row `r` and column `n`, for an MMA spanning `k` CTAs. On one
CTA it is `(dRow r, n)`, and likewise for each CTA's half of a paired M = 256 D (Layout A, S:42958–42965: CTA `c`'s
lane `L` holds D's row `128·c + L`). A paired M = 128 D (Layout B, S:42966–42973) holds its CTA's 64 rows of N columns
at lane `r + 64·h` and column `n mod N/2`, where `h = n / (N/2)`; the B300 placed every cell so (T1544's modes 3, 9
and 10). -/
def dAt (x : Mma) (r n : Nat) (k : Nat := 1) : Nat × Nat :=
  if k == 2 && x.m == 128 then (r + 64 * (n / (x.n / 2)), n % (x.n / 2)) else (x.dRow r, n)

/-- The rows of D that a CTA's unit writes, for an MMA spanning `k` CTAs: of its `M/k` rows (Layouts A and B, `dAt`),
those whose lane the disable-output-lane mask leaves enabled ("If a bit in the mask is 1, then the corresponding lane
in the Tensor Memory for the resultant matrix D will not be updated", S:44171–44180). A paired MMA has no mask
(`ok`). -/
def rows (x : Mma) (k : Nat := 1) : List Nat :=
  (List.range (x.m / k)).filter fun r => let l := tmemLane x.d + x.dRow r; !(x.masks.getD (l / 32) 0).testBit (l % 32)

/-- The measured arithmetic of the path on architecture `arch` (`Numerics.Key.check`, D15). A's and B's types come from
the instruction descriptor's bits 7–9 and 10–12, C's and D's from bits 4–5 (1 is f32; the records measure no other
accumulator), and K from the kind. None on a path the records leave open, where the MMA has no step. -/
def arith (x : Mma) (arch : Nat) :
    Option ((a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat) := do
  let a ← x.kind.elt x.atype
  let b ← x.kind.elt x.btype
  guard (x.dtype = 1)
  ({ instr := .tc, a, b, c := Float.f32, d := Float.f32, k := x.kind.k, arch } : Numerics.Key).check.toOption

/-- D's elements, row by row over `rows`, N to a row, from the values of `Env.mmaReads`' reads: A, then the `k` CTAs'
B reads in order, then C when accumulating. Each value is packed little-endian, 8 bits a byte and 32 bits a cell. Each
element of D is `f` (MMA-Sim) of A's row, B's column and C's element (+0 without accumulation). Column `n` of B is
column `n mod (N/k)` of CTA `n / (N/k)`'s read (`Mma.ok` makes N a positive multiple of k; S:42387, T1544). An element
is none (any 32-bit word) where a nonfinite value enters (D37) or a value used is no number (an object's state or the
checker's leftover contents). -/
def outs (x : Mma) (f : (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat) (vs : List Val)
    (k : Nat := 1) : List (Option Nat) :=
  let w := 8 * x.kind.bytes
  let ks := List.range x.kind.k
  let cols := x.n / k
  (x.rows k).zipIdx.flatMap fun (r, i) => (List.range x.n).map fun n => do
    let a ← (← vs[0]?).part (x.kind.k * w) r
    let b ← (← vs[1 + n / cols]?).part (x.kind.k * w) (n % cols)
    let c ← if x.accumulate then (← vs[1 + k]?).part 32 (i * x.n + n) else some 0
    f ⟨ks.map fun k => bits a (w * k) w, Numerics.operand_length⟩
      ⟨ks.map fun k => bits b (w * k) w, Numerics.operand_length⟩ c

end Mma

/-- The Tensor Memory cells of `m` lanes by `c` columns from address `a` (`tmemAt`), lane by lane; none where one is no
location (`Env.locate`). An allocation of `k` units grants, and a deallocation frees, every lane's `32·k` columns
("When a column is allocated, all 128 lanes of the column are allocated", S:38655–38656; 128 lanes, S:38618–38619). An
MMA's A in Tensor Memory covers its M lanes' K·bytes/4 columns (`Env.mmaReads`), and a `tcgen05.cp` writes eight
columns of 128 lanes (`cpWords`). -/
def Env.span (env : Env R L) (a m c : Nat) : Option (List L) :=
  ((List.range m).flatMap fun r => (List.range c).map (tmemAt a r)).mapM (env.locate (.sp .tmem) 1)

/-- **A CTA that a `tcgen05` operation spans** (`Env.sides`), as the thread names its places. `sh` maps the thread's
shared address `a` to the window and address in that CTA (through `mapa` for another CTA, S:20536–20553). `tm` maps the
thread's Tensor Memory cell to the CTA's cell at the same lane and column (through `Pair.peer` for the peer). -/
structure Side (L : Type) where
  sh : Nat → Option (Win × Nat)
  tm : L → Option L

/-- The thread's own CTA. -/
abbrev Side.own : Side L := ⟨fun a => some (.sp .shared, a), some⟩

/-- **The CTAs the kernel's `tcgen05` operations span** (its one `.cta_group`, S:41557), in order: the thread's own CTA
alone, or its pair, the even CTA first (S:40984–40990, `Env.pair`), whichever CTA issues. On the B300 an odd issuer's
MMA placed every cell as an even issuer's did (T1544's mode 6). None where the thread has no rank. -/
def Env.sides (env : Env R L) : Option (List (Side L)) :=
  match env.pair with
  | none => some [.own]
  | some p => do
    let r ← env.rank env.window
    pure ([0, 1].map fun h => ⟨fun a => (env.mapa a (route true r h)).map (.cluster, ·), if h == r % 2 then some else p.peer⟩)

/-- The cells of D that an MMA spanning `k` CTAs writes in the CTA whose cells `tm` names: one 32-bit Tensor Memory cell
per element (S:38627–38641), row by row over `Mma.rows`, N to a row, placed by `Mma.dAt`. None where one is no cell. -/
def Env.mmaCells (env : Env R L) (x : Mma) (tm : L → Option L := some) (k : Nat := 1) : Option (List L) :=
  ((x.rows k).mapM fun r => (List.range x.n).mapM fun n => do
    tm (← env.locate (.sp .tmem) 1 (tmemAt x.d (x.dAt r n k).1 (x.dAt r n k).2))).map List.flatten

/-- An MMA's reads by the unit of the `h`-th CTA it spans (`Env.sides`), in order, each with its footprint and operand.

* A: that CTA's `M/k` rows. In Tensor Memory, K·bytes/4 32-bit cells a row (`Env.span`, S:38618–38641, `.tmem`);
  otherwise K elements' bytes a row, through its descriptor (S:39864–39968), in that CTA's shared memory (`.src`).
* B: its N columns in consecutive groups of `N/k` (`Mma.outs`), one read per CTA in the CTAs' order, at B's descriptor
  (`.src`), so each read's bytes lie in one CTA (`Exec.ctaOf`). B lies "in the current CTA's shared memory and
  optionally in peer CTA" (S:42387), split as T1544 measured.
* D: when accumulating on rows written, its cells (`mmaCells`, `.acc`).

None where a descriptor is outside the forms read (`Desc.of`) or a read reaches nothing. -/
def Env.mmaReads (env : Env R L) (x : Mma) (ss : List (Side L) := [.own]) (h : Nat := 0) :
    Option (List (List L × AsyncOperand)) := do
  let e := x.kind.bytes
  let c ← ss[h]?
  let sh (c : Side L) (d : Nat) (tr : Bool) (m : Nat) := (Desc.of d).bind fun dc => ((List.range m).flatMap fun r =>
    (List.range x.kind.k).flatMap fun k => (List.range e).map fun j => env.window + dc.address tr e r k + j).mapM
      fun a => do let (w, a) ← c.sh a; env.locate w 1 a
  let as ← if x.aTmem then (do (← env.span x.a (x.m / ss.length) (x.kind.k * e / 4)).mapM c.tm).map (·, .tmem)
    else (sh c x.a x.transA (x.m / ss.length)).map (·, .src)
  let bs ← ss.mapM fun c => (sh c x.b x.transB (x.n / ss.length)).map (·, .src)
  let cs ← if x.accumulate then (env.mmaCells x c.tm ss.length).map fun ds => if ds.isEmpty then [] else [(ds, .acc)]
    else pure []
  pure (as :: bs ++ cs)

/-- The MMA that a `tcgen05.mma` issues from state `s`, from its operands' values (`Instr.mma`); none where the
instruction descriptor is outside the forms read (`IDesc.of`). A Tensor Memory address, D's or an A's there, is 32
bits ("the 32-bit address", S:38627–38641, S:44150–44152), so its offset is added modulo `2^32`. -/
def Env.mmaOf (env : Env R L) (s : TState R) (k : MmaKind) (d : Src R) (o : Nat) (a : Src R) (aT : Option Nat)
    (b i : Src R) (ms : List (Src R)) (en : Src R) : Option Mma := do
  let a ← s.val env a
  pure
    { kind := k, aTmem := aT.isSome, d := ((← s.val env d) + o) % 2 ^ 32,
      a := match aT with | some o' => (a + o') % 2 ^ 32 | none => a,
      b := (← s.val env b), toIDesc := (← IDesc.of ((← s.val env i) % 2 ^ 32)), accumulate := (← s.val env en) != 0,
      masks := (← ms.mapM (s.val env)) }

/-- `tcgen05.cp.128x256b`'s words (`Instr.tcCp`, S:42254–42256): row `r` of 128 (a lane) by word `j` of its eight 32-bit
words (a column), row by row. The copy reads and writes them in this order. -/
def cpWords : List (Nat × Nat) := (List.range 128).flatMap fun r => (List.range 8).map (r, ·)

/-- What a rendezvous step takes: the instance it meets, and what its arrival at the instance's word and its wait there
read. -/
abbrev Meet := Offers × Val × Val

/-- The values a step of instruction `i` takes from outside the thread, by the instruction's constructor alone (no
operand plays a part): the value each read returns, a meeting's instance, and the register values no read fixes
(`Loaded`). -/
@[reducible] def Choice {R : Type} : Instr R → Type
  | .st .. | .unpack .. | .clcQuery .. | .bra _ | .brx .. | .fence _ | .mbInit .. | .mapa .. | .groupCommit _ | .asyncWait _
    | .prefetchMap _ | .exit | .trap => Unit
  | .test .. | .mbInval _ | .mbTx .. | .cpAsync .. | .stAsync .. => Val
  | .red .. | .commit .. | .tcCp .. => List Val
  | .ld .. | .ldNc .. => List (Val × Nat)
  | .atom .. | .arrive .. => Val × Nat
  | .mma .. => List (List Val × List Nat)
  | .waitLoop .. | .cpArrive .. => Val × Val
  | .cpBulk .. => List (Val × Val)
  | .tryCancel .. => Nat × List Val
  | .cpReduce .. => Val × List Val
  | .spin .. | .casSpin .. => Val × Val × Nat
  | .bar .. => Meet × Val × Val
  | .cluArrive _ | .cluWait | .setmaxnreg => Meet × Val
  | .dealloc .. => Meet × Val × Val × Val × Bool
  | .relinquish => Meet × Val × Val × Bool
  | .barWarp _ | .shfl .. | .vote .. | .redux .. | .tcSt .. | .tcWait _ | .stmatrix .. => Meet
  | .elect .. => Meet × Nat
  | .activemask _ | .havoc .. | .alu .. => Nat
  | .approx g ftz _ _ => Float.ApproxChoice g ftz
  | .alloc .. => Meet × Val × Nat × Val × Val × Val × Val × Bool
  | .tcLd .. | .ldmatrix .. => Meet × List (Val × Nat)
  | .mmaSync .. => Meet × List Nat

variable {R L : Type} [DecidableEq R]

/-! ## The step

**Records.** An instruction with no access (`alu`, `havoc`, `unpack`, `clcQuery`, `bra`, `brx`) emits the empty record.
Work that lands at several CTAs is one unit per destination, each with its own issue (`Env.dests`).

**Choices.** A step's choice holds the value each read reads; the register values no read fixes (a load's where the
word read is an object's state, `Loaded`; the state an `mbarrier.arrive` returns; `activemask`'s mask; a `havoc`'s
result; a register computation's value, any of its width where PTX leaves it open, `AluOp.gives`); the value
`tcgen05.mma` writes; a meeting's instance; and `elect.sync`'s leader. A location is never a choice (`Env.locate`,
`Env.bytes`). Reading a register never written faults (D82, `TState.val`): no choice gives a step. Nor does any choice
give a step to a meeting whose membermask is not full (`meetStep`), and a meeting whose checks fail (`MeetOk`, `ArgOk`,
`Env.matrixOk`) leaves its thread no step after it. A program whose admitted execution reaches any of these is
undefined (`Prog.Undefined`).

**Strength.** An access carries the strength of its instruction (`Strength`, decoded once by the front end); a fence
carries its order (`FOrd`).

**Codes.** An atomic update is `Upd.atom` with its typed operands (`AtomUpd.of`; no step on a wrong arity), each cut to
the instruction type's `k` bytes, as in a compare-and-swap loop. A constant is converted at its use (S:2410–2412); a
wider register is ill-formed there (ptxas 13.3 reports "Arguments mismatch"). A recognized polling loop's exit is its
test (`Cond.cmp`) on the read's `8 * k` bits.

**Footprints.** A vector load is one read per element, all at one stage (`Env.elems`). A copy's unit (`cp.async`,
`cp.async.bulk{.tensor}`) reads its source bytes and copies them to its destination bytes, one footprint each
(`Env.bytes`; a bulk copy's pairs, `Env.copies`). A `cp.async` whose `src-size` `m` is below `k` reads and copies `m`
bytes and writes zeros to the other `k − m` (S:20880–20884), as a tile load writes zeros to its elements out of bounds
(S:4522–4524).

**Asynchronous copies and completions.** A copy's record is its issues alone, one per destination (`Env.dests`: a
multicast's CTAs; `AsyncOp.cpAsync`, `bulkMb`, `bulkGroup`). Each unit's work is the read, the copy and, on an
mbarrier, the complete-tx signal. `try_cancel`'s unit writes the response and signals (`AsyncOp.tryCancel`; the
response is on the issue). `cp.async.mbarrier.arrive`'s unit is its signal (`AsyncOp.cpArrive`): an arrive-on, or
without `.noinc` a complete-tx of 1, the record's second stage then being the thread's weak transaction (`Upd.mbInc`;
no `.sem`, S:6943–6947; D-CPTX at `Instr.cpArrive`). A commit, a completion wait and `cp.async.wait_all` (a commit, then
a wait for group 0) emit `Ev.commitGroup` and `Ev.asyncWait`, which `Exec.TrackedByArm` reads. `mbarrier.expect_tx` and
`mbarrier.complete_tx` are the thread's relaxed read-modify-writes of the object (`Instr.mbTx`: `Upd.mb 0 tx` and
`Upd.mb 0 (-tx)`).

**Rendezvous.** A warp-synchronous instruction (`shfl`, `vote`, `elect`, `redux`, `bar.warp.sync`, `mma.sync`,
`ldmatrix`, `stmatrix`, the CTA and cluster barriers, and `tcgen05`'s `.sync.aligned` instructions) is a rendezvous
(`syncEvs`, `meetStep`). The lane meets (`meetEv`) at its warp's instance of the lane's next meeting (`Env.meet`),
carrying its offer; the lanes must be at one line (`MeetOk`) with the full membermask (`Instr.mask`; D-WARP). It then
arrives at the instance's word and waits until the word counts every participant the launch gives (`Env.peers`). A
cluster barrier then arrives at its round's word and waits until that counts the cluster's threads (`Env.cluSize`). A
CTA barrier arrives at the barrier's one word, whose state counts the phase's arrivals, and waits until the phase it
joined completes (`barEvs`); the `.arrive` forms do not wait there, and `barrier.cluster.wait` waits without arriving.
A rendezvous's choice holds the instance it meets, that is each lane's offer, which the program's executions read off
the warp-mates' records (`Prog.Met`), and what its arrivals and waits read. Each step computes its answer and its
checks from the instance (`MeetOk`, `ArgOk`, `Env.matrixOk`). Completion is the memory model's own
(`Exec.WaitsSatisfied`, `Exec.Atomicity`, `Exec.HangAt`), so the model has no rendezvous relation. An instance is
numbered by the lane's own count of its meetings (`TState.meets`), and a cluster barrier's round by the thread's own
arrives and waits (`TState.clu`), so a collective or barrier in a loop meets at a fresh instance or round each time it
runs. A CTA barrier's phase is its word's, which counts every participant's arrivals (S:26702–26710).

**The exit** ends the thread and performs no access (S:6910–6917). It meets no instance and arrives at no barrier, yet
a rendezvous still waits for it, since it counts every participant the launch gives; so a rendezvous that needs an
exited thread hangs (D-EX, `syncEvs`). -/

/-- A lane's meeting at its warp's instance of its next meeting (`Env.meet`), offering its line and `x` and reading
instance `i`. -/
def meetEv (env : Env R L) (s : TState R) (x : Nat) (i : Offers) : Ev L :=
  .meet (env.meet s.meets) { site := s.pc, arg := x } i

/-- **A rendezvous**, its first two stages. First the lane meets at its warp's instance of its `n`-th meeting
(`Env.meet`; `n` is its count, `TState.meets`; all lanes at one line, `MeetOk`, D-WARP), exchanging offers, and
arrives at the instance's word. Then it waits until the word counts every participant the launch gives (`Env.peers`:
S:17324–17330, S:26852–26854, S:28382–28384, S:28691–28692, S:41560–41561; a barrier's lanes first wait for their
warp, S:26702–26703, S:26913–26914). The arrival releases and the wait acquires (`ord`) for `bar.warp.sync`, which
alone among these instructions orders memory (S:26861–26863). Otherwise both are weak: a warp collective orders no
memory, and a barrier orders by its own steps (`barEvs`, and the cluster barrier's arrive and wait). The word's
arrivals and wait are object accesses, so they are atomic with each other whatever their strength (`Exec.AtomicWith`),
and the wait returns after the arrivals it counts (`Exec.WaitRf`).

Departure from PTX (looser): D-BW. `bar.warp.sync`'s arrival and wait are a release and an acquire at CTA scope, so its
order composes with what follows: a lane's later release carries the other lanes' earlier accesses to a thread outside
the warp. PTX guarantees ordering only "among threads participating in barrier". PTX: S:26861–26864. Basis: an order
from hardware, provisional. On the B300, the H200 and the A100, after a full-mask `bar.warp.sync` that lane 0 reached at
one site and the other lanes at another, lane 0's `st.release.gpu` never let another CTA read a lane's earlier store
stale, while a relaxed flag did (T1097, T1103). On the A100 the release's clean result may reflect its delay alone.
These runs used only a full mask, a GPU-scope release and a consumer in another CTA. A `.release.cta` arrive read by
another warp of the CTA, the common case in kernels, never left a lane's store unseen either (T979, on all three
machines; T981, for Tensor Memory, and T1543, with lanes meeting at two sites, on the B300: 0 of 352,358,400 other-lane
reads per configuration and build). These runs do not separate the release from a relaxed arrive, which compiles alike
and was as clean wherever it ran, on the B300 and the H200; so they refute nothing. Their controls fired in T979 on the
H200 and the A100, not the B300, and in T1543 on the B300 (lane 0 publishing before the meet: 97–100% of reads stale).
For a `.release.cluster` arrive read in a peer CTA, the record is T1132. Tests:
`litmus/collectives/bar-warp-sync-full-mask-then-lane-0-release-flag-payload-stale` (a whole warp at one site; unseen,
its relaxed twin allowed) and `litmus/collectives/bar-warp-sync-full-mask-then-lane-0-release-cta-global-flag-*`
(T1543's case with a whole warp at one site; unseen, its relaxed twin bad). The two-lane reduction of T1097,
`litmus/collectives/bar-warp-sync-cross-site-then-lane-0-release-flag-payload-stale` (unseen, its relaxed twin allowed),
names the mask 3, a partial membermask, and is refused.

Departure from PTX (choice, stricter): D-EX. An exit arrives nowhere. A rendezvous waits for every participant the
launch gives, exited or not, so one that needs an exited thread never completes: it hangs, at a warp collective or at
a CTA or cluster barrier, counted or not. PTX instead says that "Barriers exclusively waiting on arrivals from exited
threads are always released" (S:26586–26588), and its barriers and collectives wait for "non-exited threads"
(S:28559–28561). The launch's participants are the program's threads (`Prog.Launch`): a place a litmus test does not
list runs no thread, so it is neither waited for nor exited. PTX: S:26586–26588, S:26702–26706, S:26910–26917,
S:17324–17326, S:28382–28384, S:28559–28561. Basis: simplicity: an exit releases nothing at any barrier or shuffle. A
hang is a bad verdict, which still meets an `allowed` litmus expectation, though the hanging program's outcome is not
admitted. The machines do release where PTX says: `bar.sync 0` and `barrier.cluster` after a whole warp exited, on the
H200 (T1051); `shfl.sync` after lanes exited (T1163, T1166); and `bar.warp.sync` after a named member exited (T1409).
They hold a counted barrier that needs an exited warp (T054, T095, T1051) and, on the B300, an uncounted one after warp
0's exit in a kernel with `tcgen05` allocation code. One production kernel studied exits before a rendezvous in its
original text: in CUTLASS example 77's backward sum-OdO kernel, rows past the query length branch to the final `ret`
past three full-mask shuffles, which the model judges a possible hang; the copy studied joins the shuffles instead. -/
def syncEvs (env : Env R L) (s : TState R) (x : Nat) (ord : Bool) (mt : Meet) : List (List (Ev L)) :=
  let l := env.meet s.meets
  [[meetEv env s x mt.1, .acc ⟨[l], .rmw (if ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none mt.2.1⟩],
   [.acc ⟨[l], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached env.peers)) mt.2.2⟩]]

/-- A rendezvous step of instruction `i`, which has a step only where its membermask is the full one (`Instr.mask`;
D-WARP at `MeetOk`). Where the meeting's checks hold (`MeetOk`, and `ok`, the instruction's own: `ArgOk`,
`Env.matrixOk`), it emits `syncEvs` and then the instruction's own stages `rest`, and leaves `s'` one meeting on; `s'`
is none for a fault after the rendezvous (D-SH). Where the checks fail, it emits the meeting alone and faults. -/
def meetStep (env : Env R L) (s : TState R) (i : Instr R) (x : Nat) (ord : Bool) (mt : Meet)
    (rest : List (List (Ev L))) (s' : Option (TState R)) (ok : Bool := true) : Option (StepOut L × TState R) := do
  let m ← i.mask
  guard ((← s.val env m) % 2 ^ 32 = full)
  pure (if MeetOk s mt.1 && ok then
      (⟨syncEvs env s x ord mt ++ rest, []⟩, (s'.map fun s' => { s' with meets := s'.meets + 1 }.adv).getD { s with fault := true })
    else (⟨[[meetEv env s x mt.1]], []⟩, { s with fault := true }))

/-- `nCols` in allocation units (`unitCols`), where it is a power of 2 in [32, 512] ("If .exclusive is not specified,
the operand nCols must be a power of 2, in the range [32, 512]", S:41472–41473); none otherwise. -/
def nUnits (n : Nat) : Option Nat := if n ∈ [32, 64, 128, 256, 512] then some (n / unitCols) else none

/-- A step of an allocator instruction (`tcgen05.alloc`, `dealloc` or `relinquish_alloc_permit`, all `.sync.aligned`,
S:41560–41566). The lane meets at its warp's instance, offering `x` (`meetStep`). The meeting is checked by `MeetOk`
(one line), by `ArgOk` (one `nCols`; a deallocation's lanes offer the pair `Nat.pair nCols taddr`, so they also agree
on one `taddr`), and by the instruction's own operands (an allocation's destination, S:41515–41516). The warp performs
the one operation: "one warp from the CTA must perform the allocation and de-allocation" (S:41549–41551). Its lowest
launched lane (`Env.leads`) performs it on the CTA's allocator (`Env.alloc`) and on the cells, at the stages `rest`,
while the other lanes only meet; where `rest` is none, the operation has no step. (`rest` is a function, so the other
lanes build no span.) Then every lane takes the stages `after`. The launch fixes the performing lane without reading
the instance. Open: that text, with S:38650–38652 and S:40997–40998, reads both as one warp doing both operations and
as one warp for each; the model takes the second, so any warp of the CTA may free what another allocated.

An allocation "blocks" until its columns are there (S:41445–41451), and the warp executes it once, each lane waiting
"until all threads in the warp execute the same" instruction (S:41560–41561). So after its allocation the performing
lane arrives once more at the instance's word, and every lane waits for that arrival (the performing lane's wait is
answered by its own). No lane runs on past an allocation still waiting for room
(`litmus/tcgen05/alloc-blocked-warp-mate-waits-hangs`). These accesses are weak, like the rendezvous's (D-TL).

With `.cta_group::2` (`Env.pair`), two warps, one in each CTA of the pair, "collectively perform the operation"
(S:40995–41007). The allocation is the even CTA's: a reading, since PTX names no performer; on hardware the leader goes
first (T696, T710, T753). Its performing lane takes one base free in both CTAs' allocators (T765) and grants both CTAs'
cells (`Side.tm`). It then hands the base to the odd CTA through the pair's hand-over byte in the even CTA's shared
memory (`Pair.hand`): a reading too, since PTX names no channel; ptxas uses a hidden mbarrier there (T294), and a
blocked call chose its base before returning (T872). The even CTA's lane waits until the byte is empty, puts `b + 1`
(at most 16) and, as a choice, waits until the byte is empty again. The odd CTA's performing lane waits until the byte
is full, writes `32·b` at its own destination and empties the byte. The byte's accesses are relaxed at cluster scope,
so the hand-over orders nothing else: the B300 never showed an earlier store overtaken, but neither did its control,
so no order is taken (T1545).

Looser, an open corner (`SURFACE.md`, "A paired grant's room"): each of the grant's two allocator updates waits for
room on its own CTA's allocator (`Cond.room`), not for one base free in both. So where each CTA has the columns free
but no aligned range is free in both (complementary holes, left by crossed paired frees: T761, D-PB), the grant never
comes, and the first update, where the lane waits, answers on its own CTA's state: no stall is found (`Exec.HangAt`).
PTX blocks the allocation until "the requested amount of Tensor Memory becomes available for allocation"
(S:41445–41451) for the pair together (S:41000–41007), and on hardware such grants were withheld until a rescue (T648,
T658).

A paired `dealloc` or `relinquish_alloc_permit` is each CTA's own, on its allocator and its cells. The peer's accesses
of those cells, a paired MMA's included, are ordered before the free or race it: the two warps "must synchronize Tensor
Memory accesses before attempting to collectively deallocate" (S:41456–41462). Each lane may then, as a choice, wait
until the peer CTA's allocator shows the operation performed there too (`Env.peerWait`; `dealloc` "may block to
collectively perform the deallocation with the other peer CTA's warp", S:41456–41462). So a program whose peer
performs the operation only after a release this CTA makes later may hang
(`litmus/tcgen05/paired-relinquish-flag-before-peer-deadlock`, `paired-dealloc-flag-before-peer-deadlock`).

Departure from PTX (choice, stricter): D-DT. A deallocation's lanes name one allocation. Each lane offers its `taddr`
with `nCols`, so lanes giving two addresses fault as lanes giving two `nCols` do (S:41568–41569), and the performing
lane's check (`Upd.eval`) covers every lane's address. PTX asks of each lane's `taddr` that it "must point to a previous
Tensor Memory allocation" (S:41454–41455) and states no rule on its uniformity; the warp performs one deallocation
(S:41549–41551). PTX: S:41452–41455, S:41568–41569. Basis: simplicity: one comparison of offers, rather than each lane's
address checked against the allocator. At each of the 11 `tcgen05.dealloc` sites in the production kernels studied,
every lane loads `taddr` from one shared word at a warp-uniform address. No record runs lanes with two addresses.
Tests: `litmus/tcgen05/dealloc-lanes-two-taddr` (unseen).

Departure from PTX (choice, looser): D-DA. An allocation writes its address at the performing lane's `dst` alone,
though every lane's `dst` must still lie in `.shared::cta`. PTX writes it "at the location specified by address operand
dst" without saying whose. PTX: S:41445–41448. Basis: one warp performs one allocation. At each of the 10
`tcgen05.alloc` sites in the production kernels studied, `dst` is a shared variable's address plus a constant offset,
or a lane-0 broadcast.

Departure from PTX (choice, stricter): D-TL. A warp's rendezvous orders no memory, except `bar.warp.sync`'s: its
instance word's accesses are weak (`syncEvs`), and a CTA or cluster barrier orders by its own steps. So another lane's
Tensor Memory access comes after the performing lane's grant or before its free, and another lane's read of the
address after the performing lane's store, only through synchronization (`bar.warp.sync`, a barrier or an mbarrier),
not through the instruction's `.sync` alone. That `.sync` "causes the executing thread to wait until all threads in the
warp execute the same instruction" (S:41560–41561). PTX: S:41560–41561. Basis: simplicity: no meeting orders memory.
Every one of the 33 `tcgen05.alloc` sites in all the kernels studied synchronizes the warp before another lane's
access, with `bar.sync`, `bar.warp.sync`, `barrier.sync`, or `barrier.cluster.arrive` and `wait`.

Departure from PTX (both): D-TW. An allocator instruction is ordinary, and so is each of an allocation's accesses: its
read-modify-write of the allocator, its grant and the performing lane's weak store of the address. So program order
carries it to the thread's later instructions, a barrier among them, without a `tcgen05.fence::before_thread_sync`; that
is the looser half. PTX orders a synchronous `tcgen05` instruction only with `tcgen05` instructions (S:41118–41121), and
gives the allocator's shared-memory accesses only "same-address ordering with respect to non-tcgen05 instructions"
(S:41123–41124). Being ordinary, the instruction also loses part of the order PTX gives it with the thread's `tcgen05`
instructions (S:41118–41121); that is the stricter half. It passes nothing to a later `tcgen05.commit`, completion wait
or before-fence except through an after-fence (`CausalPo`, D-ORD), and its grant passes nothing to a later asynchronous
`tcgen05` operation. So a thread that allocates and then stores to or computes into the columns with no after-fence
between races its grant, where PTX orders the pair (`litmus/tcgen05/alloc-then-own-st-no-after-fence-races`). An earlier
before-fence passes program order on to it, as to every ordinary instruction, while an earlier commit, completion wait
or after-fence passes nothing (D-ORD). So a thread's own `tcgen05.ld` or `tcgen05.st` reaches its `tcgen05.dealloc` only
through the before-fence, where PTX orders the pair (S:41118–41121). PTX: S:41118–41124. Basis: the looser half is an
order from hardware, provisional; the stricter half is a choice. On the B300 (ptxas 12.9 and 13.0–13.3), a peer warp
never read the address slot's earlier value after the allocating warp's `bar.sync` (0 of 8.88 million trials), while a
control in which the warp arrived before allocating did in about every trial (T631). That result is as compiled: every
build stores the address with a plain store before the barrier, so the code itself forbids the outcome. It is one
machine, so the order is provisional. For `dealloc`, on the B300 with one-warp CTAs sharing an SM's columns, which the
model keeps apart (`Env.alloc`), MMAs completed through their commit's mbarrier before the free never reached the next
CTA granted the columns, while pending ones did, though that contrast may reflect the delay after completion (T1540).
For `relinquish_alloc_permit`, no record separates the order from admission. The checker decides neither test, since
warps of 32 threads exceed its search; it decides their two-lane reduction
(`litmus/tcgen05/alloc-address-before-barrier-read-after-two-lanes`: no fault found, the outcome forbidden). Open: the
text also reads the store as "a weak memory operation" (S:41571–41572) to which "the standard memory consistency model
synchronization mechanisms also apply" (S:41248–41250), so that a barrier orders it; under that reading, the looser half
is PTX's own for the address store. Tests: `litmus/tcgen05/alloc-address-before-barrier-read-after`,
`alloc-after-barrier-address-race-calibration`. -/
def tcStep (env : Env R L) (s : TState R) (i : Instr R) (x : Nat) (mt : Meet) (rest : Unit → Option (List (List (Ev L))))
    (after : List (List (Ev L)) := []) : Option (StepOut L × TState R) := do
  meetStep env s i x false mt ((← if env.leads then rest () else some []) ++ after) (some s) (ArgOk x mt.1)

/-- A paired allocator instruction's wait, which a lane may take as a choice (`blk`): "the first warp to perform the
operation could block until the second warp in the Peer CTA also performs the operation" (S:40995–41007). It is a weak
read of the peer CTA's allocator (`Pair.peer` of its own, `la`), returning `w` once `c` holds of it; unpaired, there is
none. As a weak blocking read, it lies in time after the write it reads (`Exec.WaitRf`) but adds no causality edge.

Departure from PTX (choice, both): D-PB. The wait ends on the peer allocator's state, not on a pairing of the two CTAs'
operations. PTX pairs each operation of one warp with one of the peer CTA's warp, the first blocking until the second
"also performs the operation" (S:40995–41007; `dealloc` "may block to collectively perform the deallocation with the
other peer CTA's warp", S:41456–41462). Looser, an open corner: a CTA's second `relinquish_alloc_permit` finds the
peer's allocator relinquished by its first (`Cond.relinquished`) and never waits, where it has no peer operation to pair
with and PTX lets it block for good. Stricter: a free waits for the same allocation's free at the peer (`Cond.freed`),
not for the peer warp's next paired free, where PTX's warp blocks only until the peer's warp performs the deallocation.
So frees of two allocations in crossed order (CTA 0 freeing A then B, CTA 1 B then A) may each wait for the peer's later
one and hang, where PTX, pairing each CTA's n-th paired free with the peer's n-th, blocks neither (pairing the frees of
one allocation, it blocks too); and a later allocation of the same columns at the peer holds the wait again. PTX:
S:40995–41007, S:41456–41462. Basis: each half changes only whether a program hangs. The looser half needs a CTA to
relinquish twice; the stricter half needs a CTA to free two paired allocations, or to allocate its pair's columns again
while one of its warps still waits in their free. None of the 22 production kernels studied has a paired form, and no
proved kernel is paired. FlashAttention 4's two-CTA causal kernel with cluster launch control, outside those 22, decodes
with paired forms but carries no claim here, and each of its CTAs allocates, relinquishes and frees once. -/
def Env.peerWait (env : Env R L) (la : L) (blk : Bool) (c : Cond) (w : Val) : List (List (Ev L)) :=
  if blk then (env.pair.bind (·.peer la)).toList.map fun p => [.acc ⟨[p], .read .weak (.wait c) w⟩] else []

/-- A step of `tcgen05.ld` or `tcgen05.st`. The lane issues its part of the warp's access (`c`, with its unit's accesses
`u`), then meets at its warp's instance (`meetStep`, offering the address `x`), waiting for the warp's lanes to execute
the instruction ("causes the executing thread to wait until all threads in the warp execute the same tcgen05.ld
instruction before resuming execution", S:41891–41893, S:42083–42085). The issue is the record's first event, as a
unit's issuer must be (`Prog.evAt`). -/
def tcIssue (env : Env R L) (s : TState R) (i : Instr R) (x : Nat) (mt : Meet) (c : AsyncOp) (u : List (Access L Nat .unit))
    (s' : TState R) : Option (StepOut L × TState R) := do
  let (r, s'') ← meetStep env s i x false mt [] (some s') (ArgOk x mt.1)
  pure (⟨[.issue c] :: r.own, [u]⟩, s'')

/-- The cells that a lane's `tcgen05.ld` or `tcgen05.st` of `n` registers reaches from address `a`: register `j`'s lies
`sh.off`'s lanes and columns past `a` (`tmemAt`). None where a cell lies outside its warp's chunk, or where no cell is
there (`Env.locate`). Warp `w` of a warpgroup reaches lanes `32·w … 32·w + 31` alone ("A lane of the Tensor Memory can
be accessed by a single warp in the warpgroup", S:41652–41675; the warpgroup's four warps, `wgThreads`). -/
def Env.tcCells (env : Env R L) (sh : TcShape) (n a h : Nat) : Option (List L) :=
  (List.range n).mapM fun j =>
    let (r, c) := sh.off env.lane j h
    let b := tmemAt a r c
    if tmemLane b / 32 = env.tid % wgThreads / 32 then env.locate (.sp .tmem) 1 b else none

/-- A matrix instruction's own check of its instance, besides its one line (`.aligned`: all threads in the warp execute
the same instruction, S:34857–34860, S:35114–35117; `MeetOk`). Every supplier lane `0 … 8·n − 1` present must offer a
16-byte-aligned `.shared::cta` row of 16 bytes (S:34919–34924, S:35174–35175). Higher lanes' addresses are unused above
sm_75 (S:34871–34915, S:34919–34921), and the front end refuses sm_75 and below (`Front.targetsOf`). The case "Or if
any thread in the warp has exited" (S:34862, S:35119–35120) needs no check: an exited lane never arrives, so its mates
hang at `syncEvs` (D-EX). A lane whose supplier lane is absent from the launch (`Env.matrixCells` gives none) faults
after the rendezvous, as under D-SH. -/
def Env.matrixOk (env : Env R L) (n : Nat) (i : Offers) : Bool :=
  (List.finRange 32).all fun q => decide (8 * n ≤ q.val) || (i q).all fun o =>
    (env.bytes (.sp .shared) 16 16 o.arg).isSome

/-- The 2-byte shared cells that a lane's `ldmatrix` or `stmatrix` of `n` `.m8n8.b16` matrices reaches from the
instance's row addresses (`matrixCoord`, S:34886–34935, S:35130–35185); none where a supplier lane it accesses is absent
from `i`. -/
def Env.matrixCells (env : Env R L) (trans : Bool) (n : Nat) (i : Offers) : Option (List (List L)) :=
  (List.range n).flatMapM fun m =>
    (List.finRange 2).mapM fun h =>
      let (q, off) := matrixCoord env.lane trans m h
      if hq : q < 32 then (i ⟨q, hq⟩).bind fun o => env.bytes (.sp .shared) 2 2 (o.arg + off) else none

/-- A lane's four `D` elements for `mma.sync` on path `x`, each the measured `f` (MMA-Sim) of its row of `A`, its column
of `B` and its element of `C`, from the lane's own registers `cs` (S:33078–33460, S:34188–34189). `D`'s elements, and
`C`'s, lie as a tile's halves do (`matrixCoord`, 16-bit columns). `A`'s and `B`'s elements are read by 16-bit half,
from the registers offered at the one lane and half whose `matrixCoord` is the element's: `A`'s four registers, then
`B`'s two. `A`'s `m`-th is an 8×8 tile at rows `8·(m % 2) …` and columns `8·(m / 2) …`; `B`'s `m`-th is one at rows
`8·m …`, transposed. A 32-bit element is two halves, the low one first. None where a lane that supplies an element
offers nothing at the instance (the step faults, D-SH). An element is none, any word, where a nonfinite value enters it
(D37). -/
def mmaSyncOuts (env : Env R L) (x : Numerics.Key)
    (f : (a b : { xs : List Nat // xs.length = x.k }) → Nat → Option Nat) (cs : List Nat) (i : Offers) :
    Option (List (Option Nat)) :=
  let half := fun (tr : Bool) (reg r c : Nat) => do
    let [(q, h)] := (List.finRange 32 ×ˢ List.finRange 2).filter fun (q, h) => matrixCoord q tr 0 h == (r, 2 * c)
      | none
    pure (bits (← i q).arg (32 * reg + 16 * h.val) 16)
  let line := fun (get : Nat → Option Nat) => (List.range x.k).mapM fun k =>
    if x.a.bits = 32 then do pure (cat 16 (← get (2 * k + 1)) (← get (2 * k))) else get k
  let w := x.c.bits
  let c := cs.flatMap fun y => (List.range (32 / w)).map fun j => bits y (w * j) w
  ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Nat × Fin 2)).zipIdx.mapM fun ((m, h), j) => do
    let (row, col) := matrixCoord env.lane false m h
    let a ← line fun k => half false (2 * (k / 8) + row / 8) (row % 8) (k % 8)
    let b ← line fun k => half true (4 + k / 8) (k % 8) (col / 2)
    pure (f ⟨(List.range x.k).map (a.getD · 0), Numerics.operand_length⟩
      ⟨(List.range x.k).map (b.getD · 0), Numerics.operand_length⟩ (c.getD j 0))

/-- A CTA barrier step, after its warp's rendezvous, at the barrier's word `l`. The lane arrives with its weight `w`,
naming count `k` at a phase of `n` threads (`Upd.bar`, `weight`) and reading the barrier's state `u`; the arrival is a
release. For `.sync` (`wait`), the lane then waits until the phase the arrival joined completes (`Cond.past`: "wait for
non-exited threads of all other warps participating in the barrier to arrive", S:26702–26706); the wait is an acquire.
Both are at CTA scope, since each CTA has its own barriers (S:26685–26686); PTX gives them no `.sem`. So an arrival
synchronizes with a wait on the same barrier (S:7273–7274) through the release and acquire patterns and the word's
history (`Exec.Obs`): "prior memory accesses requested by this thread are performed relative to all threads
participating in the barrier". And the wait holds back the thread's later events: "no new memory access is requested
by this thread before the barrier completes" (S:26712–26716, `Exec.Enables`).

Departure from PTX (choice, looser): D-BAR. The word's history runs across the barrier's phases, so an arrival
synchronizes with every wait that reads the word after it, a later phase's included. PTX performs a thread's prior
accesses for "all threads participating in the barrier" when the phase it joined completes, and the barrier is then
"reinitialized" (S:26709–26716). PTX: S:26709–26716. Basis: simplicity: one synchronization rule for every object's
word (the mbarrier's, D-OBJ, and the cluster barrier's). S:7273–7274 names "the same barrier" and no phase. On the
B300, a store before round A's `barrier.arrive` was never read stale after round B's `barrier.sync` (0 of 19.4 million
trials per configuration, T1468), though the record cannot tell the arrive's order from the relay's; no record tests a
load before the earlier phase, or a fault. Open: `litmus/collectives/counted-barrier-later-phase-does-not-publish`
(unseen; judged clean), and in `Tests/Ends.lean`, `war_phase_publishes` (a load before the earlier phase, a store
after the later) and `lifetime_phase_hidden` (a peer-lifetime fault hidden, S:1666–1669, T734). Tests:
`litmus/collectives/barrier-arrive-round-a-relayed-flag-to-round-b-load` (unseen). -/
def barEvs (l : L) (k n w : Nat) (wait : Bool) (u v : Val) : List (List (Ev L)) :=
  [[.acc ⟨[l], .rmw (.strong (.relaxed, .release) .cta) (.bar k n w) none u⟩]] ++
    if wait then [[.acc ⟨[l], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]] else []

/-- A load of `ds.length` elements of `k` bytes at the address that `a` holds, in window `sp` (`Env.elems`): each
element is one read `ev` of the value chosen, and its register gets the number read (`Loaded`). -/
def loadStep (env : Env R L) (s : TState R) (sp : Win) (k : Nat) (ds : List R) (a : Src R) (cs : List (Val × Nat))
    (ev : List L → Val → Ev L) : Option (StepOut L × TState R) := do
  let ls ← env.elems sp k ds.length (← s.val env a)
  guard (cs.length = ds.length ∧ ∀ c ∈ cs, Loaded k c.1 c.2)
  pure (⟨[(ls.zip cs).map fun (l, v, _) => ev l v], []⟩, ((ds.zip cs).foldl (fun t (d, _, n) => t.set d n) s).adv)

/-- Instruction `i`'s step from `s` on choice `c`: the record it emits and the state it leaves. An access reaches the
bytes that `Env.bytes` gives for its address operand's value (`Env.elems` for a load's or store's elements, `Env.mbar`
for an mbarrier object). There is no step where:

* an address reaches nothing, a misaligned one for example (the program is undefined there, `Prog.Undefined`);
* an arity is wrong, a register computation's value is not one PTX gives (`AluOp.gives`), or a register value is not
  the number read (`Loaded`);
* a recognized loop's premise fails, or the instruction is `trap`, which aborts the kernel;
* a meeting's membermask is not full (`meetStep`, D-WARP), or, as a fault after the meeting, its checks fail
  (`MeetOk`, `ArgOk`, `Env.matrixOk`) or a `shfl`'s source lane offers nothing (D-SH, `Instr.shfl`);
* a CTA barrier's name is not one of the 16 (`TState.barId`) or its count is not one PTX gives (`Env.barCount`), or
  the cluster barrier's arrive and wait do not alternate (D-CW, `Instr.cluArrive`);
* `get_first_ctaid`'s response has its success bit clear (S:30511–30512);
* `mapa`'s address is not in the cluster's shared window (S:20546–20547), or its rank is outside the cluster
  (S:20551–20553);
* `activemask`'s choice is not a 32-bit mask with the lane's own bit (S:28512–28524);
* an mbarrier count is outside [1, 2^20 − 1] (S:29127–29130, S:29474–29475);
* a bulk copy's or reduction's size is not a multiple of 16 (S:21219–21220, S:21485–21486); a bulk copy from
  `.shared::cta` to `.shared::cluster` names the executing CTA's shared memory as its destination (S:21241–21242); or a
  tile load's mbarrier lies outside its destination's CTA, or with `.cta_group::2` outside its pair (`route`,
  S:22387–22393);
* a paired `mma`, `tcgen05.cp` or `alloc` has no peer (`Env.sides`, `Pair.peer`; a paired `dealloc` or
  `relinquish_alloc_permit` is its own CTA's, D-PB);
* `havoc`'s value is wider than its destination;
* an allocator instruction's `nCols` is no power of 2 in [32, 512] (`nUnits`); its launch has no allocator (or, for a
  `setmaxnreg`, no warpgroup word, `Env.wg`); an allocation's base does not fit what it read (`Val.fits`); or the cells
  an allocation grants, or a deallocation's address frees, are no locations (`Env.span`);
* an MMA is outside the forms read (`Mma.ok`), is on a path the records leave open (`Mma.arith`), reads or writes no
  location, or writes values `Mma.outs` does not give; an MMA's or a `tcgen05.cp`'s descriptor is outside the forms
  read (`IDesc.of`, `Desc.of`); or a `tcgen05.cp`'s word or cell is no location;
* a `tcgen05.ld`'s or `st`'s cell is outside the Tensor Memory, or in a lane its warp may not access (`Env.tcCells`:
  "A lane of the Tensor Memory can be accessed by a single warp in the warpgroup", S:41651–41675; the program is
  undefined there), or a `tcgen05.ld`'s values are not one per register;
* an `ldmatrix` or `stmatrix` register list has a count other than 1, 2 or 4 (S:34864, S:35121), or `ldmatrix`'s
  loaded `.b16` pairs are not two per register (S:34886–34893, S:35130–35137);
* an `mma.sync`'s register lists or the values chosen have another count or width than its types give
  (S:33078–33460), the values are not `mmaSyncOuts`', or its path is unmeasured (D15);
* an operand reads an absent register (D82, `TState.val`).

A deallocation at an address of the Tensor Memory that holds no allocation does step; its update is undefined
(`Upd.eval`, `Invalid`). -/
def Instr.step (env : Env R L) (s : TState R) : (i : Instr R) → Choice i → Option (StepOut L × TState R)
  | .ld sem sp k ds a, cs => loadStep env s sp k ds a cs fun l v => .acc ⟨l, .read sem .ret v⟩
  | .ldNc k ds a, cs => loadStep env s (.sp .global) k ds a cs fun l v => .acc ⟨l, .nc v⟩
  | .stAsync a xs mb, v => do
    guard (1 < env.cluSize ∧ (xs.length = 1 ∨ xs.length = 4))
    let dst ← s.val env a
    let bar ← s.val env mb
    let rank ← env.rank dst
    guard (rank < env.cluSize ∧ env.rank bar = some rank)
    let ls ← env.elems .cluster 4 xs.length dst
    let lm ← env.mbar .cluster bar
    let vals ← xs.mapM (s.val env)
    let writes := (ls.zip vals).map fun (l, x) =>
      (⟨l, .write .weak (x % 2 ^ 32)⟩ : Access L Nat .unit)
    let done : Access L Nat .unit := Access.signal lm (.mb 0 (-(4 * xs.length : Nat) : Int)) v
    pure (⟨[[.issue .storeMb]], [writes ++ [done]]⟩, s.adv)
  | .st sem sp k a xs, () => do
    let ls ← env.elems sp k xs.length (← s.val env a)
    let xs ← xs.mapM (s.val env)
    pure (⟨[(ls.zip xs).map fun (l, x) => .acc ⟨l, .write sem (x % 2 ^ (8 * k))⟩], []⟩, s.adv)
  | .alu o d srcs, n => do
    guard (srcs.length = o.arity ∧ o.gives (← srcs.mapM (s.val env)) n)
    pure (⟨[], []⟩, (s.set d n).adv)
  | .havoc w d srcs, n => do
    let _ ← srcs.mapM (s.val env)
    guard (n < 2 ^ w)
    pure (⟨[], []⟩, (s.set d n).adv)
  | .approx g _ d srcs, c => do
    let vals ← srcs.mapM (s.val env)
    guard (srcs.length = g.arity)
    let n ← Float.stepApprox vals c
    pure (⟨[], []⟩, (s.set d n).adv)
  | .unpack w ds a, () => do
    let x ← s.val env a
    pure (⟨[], []⟩, (ds.zipIdx.foldl (fun t (d, i) => t.set d (bits x (i * w) w)) s).adv)
  | .clcQuery d h ok fld, () => do
    let x ← s.val env h
    let b := x.testBit ok
    let v ← match fld with | none => pure b.toNat | some (pos, len) => guard b; pure (bits x pos len)
    pure (⟨[], []⟩, (s.set d v).adv)
  | .bra t, () => pure (⟨[], []⟩, { s with pc := t })
  | .brx idx ts, () => do
    let t ← ts[(← s.val env (.reg idx)) % 2 ^ 32]?
    pure (⟨[], []⟩, { s with pc := t })
  | .fence f, () => pure (⟨[[.fence f]], []⟩, s.adv)
  | .atom sem sp k o d a srcs, (u, n) => do
    let l ← env.bytes sp k k (← s.val env a)
    let x ← AtomUpd.of o ((← srcs.mapM (s.val env)).map (· % 2 ^ (8 * k)))
    guard (Loaded k u n)
    pure (⟨[[.acc ⟨l, .rmw sem (.atom x k) (some .ret) u⟩]], []⟩, (s.set d n).adv)
  | .red sem sp k m o a srcs, us => do
    let ls ← env.elems sp k m (← s.val env a)
    let ys ← srcs.mapM (s.val env)
    let xs ← (List.range m).mapM fun i => AtomUpd.of o (ys.map (bits · (8 * k * i) (8 * k)))
    guard (us.length = m)
    pure (⟨[((ls.zip xs).zip us).map fun ((l, x), u) => .acc ⟨l, .rmw sem (.atom x k) none u⟩], []⟩, s.adv)
  | .mbInit a n, () => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    let c ← mbCount ((← s.val env n) % 2 ^ 32)
    pure (⟨[[.acc ⟨l, .fresh c⟩]], []⟩, s.adv)
  | .mbInval a, v => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    pure (⟨[[.acc ⟨l, .rmw .weak .inval none v⟩]], []⟩, s.adv)
  | .arrive sem sp d a k tx, (v, n) => do
    let l ← env.mbar sp (← s.val env a)
    let c ← mbCount ((← s.val env k) % 2 ^ 32)
    pure (⟨[[.acc ⟨l, .rmw sem (.mb c.1 (((← s.val env tx) % 2 ^ 32 : Nat) : Int)) (some .ret) v⟩]], []⟩,
      (s.set d (Phase.state v n)).adv)
  | .mbTx e sc sp a tx, v => do
    let l ← env.mbar sp (← s.val env a)
    let x : Int := ((← s.val env tx) % 2 ^ 32 : Nat)
    pure (⟨[[.acc ⟨l, .rmw (.strong (.relaxed, .relaxed) sc) (.mb 0 (if e then x else -x)) none v⟩]], []⟩, s.adv)
  | .test sc d a ph p hint, v => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    let _ ← hint.mapM (s.val env)
    let c := Cond.parity (ph.odd (← s.val env p))
    pure (⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test c) v⟩]], []⟩, (s.set d (if c.eval v = some true then 1 else 0)).adv)
  | .waitLoop o sc d a ph q body p pos hint, (v, w) => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    let _ ← hint.mapM (s.val env)
    let s1 ← iter env s d body 1
    guard (Exits env p pos s1 && (iter env s d body 0).any (!Exits env p pos ·))
    let c := Cond.parity (ph.odd (← s.val env q))
    pure (⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test c) v⟩], [.acc ⟨l, .read (.strong o sc) (.wait c) w⟩]], []⟩,
      s1.adv)
  | .spin sem sp k d a t sg n p pos, (u, w, x) => do
    let l ← env.bytes sp k k (← s.val env a)
    let n ← s.val env n
    guard (Loaded k w x)
    pure (⟨[[.acc ⟨l, .read sem .ret u⟩],
            [.acc ⟨l, .read sem (.wait (.cmp t (8 * k) sg n pos)) w⟩]], []⟩,
      ((s.set d x).set p (AluOp.apply (.setp t (8 * k) sg) [x, n])).adv)
  | .casSpin sem sp k d a srcs t sg n p pos, (u, w, x) => do
    let l ← env.bytes sp k k (← s.val env a)
    let ops := (← srcs.mapM (s.val env)).map (· % 2 ^ (8 * k))
    let (b, c) ← (match ops with | [b, c] => some (b, c) | _ => none)
    let n ← s.val env n
    guard (Loaded k w x)
    let e := Cond.cmp t (8 * k) sg n pos
    pure (⟨[[.acc ⟨l, .rmw sem (.cas b c k e) (some .ret) u⟩],
            [.acc ⟨l, .rmw sem (.atom (.cas b c) k) (some (.wait e)) w⟩]], []⟩,
      ((s.set d x).set p (AluOp.apply (.setp t (8 * k) sg) [x, n])).adv)
  | i@(.bar b n wait), (mt, u, v) => do
    let id ← s.barId env b
    let k := (← s.val env n) % 2 ^ 32
    let c ← env.barCount k wait
    meetStep env s i id.val false mt (barEvs (env.bar id) k c (weight env) wait u v) (some s) (ArgOk id.val mt.1)
  | i@(.cluArrive o), (mt, u) => do
    guard (s.clu % 2 = 0)
    meetStep env s i 0 false mt
      [[.acc ⟨[env.round (s.clu / 2)], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none u⟩]]
      (some { s with clu := s.clu + 1 })
  | i@.cluWait, (mt, w) => do
    guard (s.clu % 2 = 1)
    meetStep env s i 0 false mt
      [[.acc ⟨[env.round (s.clu / 2)], .read (.strong .acquire .cluster) (.wait (.reached env.cluSize)) w⟩]]
      (some { s with clu := s.clu + 1 })
  | i@(.barWarp _), mt => meetStep env s i 0 true mt [] (some s)
  | i@(.shfl md d p a b c _), mt => do
    let x := (← s.val env a) % 2 ^ 32
    let (j, ok) := shflSrc md env.lane (← s.val env b) (← s.val env c)
    meetStep env s i x false mt [] ((mt.1 ⟨j % 32, Nat.mod_lt _ (by decide)⟩).map fun o =>
      (s.set d o.arg).set p (if ok then 1 else 0))
  | i@(.vote md d a neg _), mt => do
    let x := if ((← s.val env a) != 0) != neg then 1 else 0
    meetStep env s i x false mt [] (some (s.set d (voteOf md mt.1)))
  | i@(.redux o d a _), mt => do meetStep env s i ((← s.val env a) % 2 ^ 32) false mt [] (some (s.set d (reduxOf o mt.1)))
  | i@(.elect d p _), (mt, x) => do
    guard (x < 32 ∧ env.lanes.testBit x)
    let l := ((List.finRange 32).findSome? fun j => (mt.1 j).map (·.arg)).getD x
    guard (s.elected = none ∨ s.elected = some x)
    meetStep env s i x false mt [] (some { (s.set d l).set p (if l = env.lane.val then 1 else 0) with elected := some l })
  | .activemask d, n => do
    guard (n.testBit env.lane && decide (n < 2 ^ 32))
    pure (⟨[], []⟩, (s.set d n).adv)
  | .mapa d a b, () => do
    let v ← env.mapa (← s.val env a) (← s.val env b)
    pure (⟨[], []⟩, (s.set d v).adv)
  | .cpBulk dw sw dst src sz mb cm g, vs => do
    let dst ← s.val env dst
    let src ← s.val env src
    let mb ← mb.mapM (s.val env)
    guard (sw = .sp .shared ∧ dw = .cluster → (env.locate (.sp .shared) 1 dst).isNone)
    guard (sz matches .tile _ → ∀ m ∈ mb, (do pure (route g (← env.rank dst) (← env.rank m))) = env.rank m)
    let ps ← env.copies s dw sw dst src sz
    let (cp, fl) := ps.partition (·.1.isSome)
    let ls ← (cp.filterMap (·.1)).mapM (env.locate sw 1)
    let ds := env.dests dw (← cm.mapM (s.val env))
    guard (vs.length = ds.length)
    let us ← (ds.zip vs).mapM fun ((dw, ad), v, w) => do
      let ld ← cp.mapM fun p => do env.locate dw 1 (← ad p.2)
      let lf ← fl.mapM fun p => do env.locate dw 1 (← ad p.2)
      let sg ← mb.mapM fun m => do
        let a ← ad m
        let a ← if g then env.mapa a (route g (← env.rank a) (← env.rank m)) else pure a
        pure (Access.signal (← env.mbar dw a) (.mb 0 (-ps.length)) w)
      pure ([⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩] ++ sg.toList ++ if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩])
    pure (⟨[us.map fun _ => .issue (if mb.isSome then .bulkMb else .bulkGroup)], us⟩, s.adv)
  | .tryCancel a mb cm, (r, ws) => do
    let a ← s.val env a
    let mb ← s.val env mb
    let ds := env.dests (.sp .shared) (← cm.mapM (s.val env))
    guard (ws.length = ds.length)
    let us ← (ds.zip ws).mapM fun ((dw, ad), w) => do
      let la ← env.bytes dw 16 16 (← ad a)
      let lm ← env.mbar dw (← ad mb)
      pure [⟨la, .write .weak r⟩, .signal lm (.mb 0 (-16)) w]
    pure (⟨[us.map fun _ => .issue (.tryCancel r)], us⟩, s.adv)
  | .cpReduce dst src k o n, (v, us) => do
    let k := (← s.val env k) % 2 ^ 32
    guard (k % 16 = 0 ∧ 0 < n ∧ us.length = k / n)
    let ld ← env.bytes (.sp .global) 16 k (← s.val env dst)
    let ls ← env.bytes (.sp .shared) 16 k (← s.val env src)
    let es ← us.zipIdx.mapM fun (u, j) => do
      let a ← AtomUpd.of o [(v.part (8 * n) j).getD 0]
      pure ⟨(ld.drop (n * j)).take n, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom a n) none u⟩
    pure (⟨[[.issue .bulkGroup]], [⟨ls, .read .weak (.feed .src) v⟩ :: es]⟩, s.adv)
  | .cpAsync dst src k n, v => do
    let m := (← s.val env n) % 2 ^ 32
    guard (m ≤ k)
    let ld ← env.bytes (.sp .shared) k k (← s.val env dst)
    let src ← s.val env src
    let rd ← if m = 0 then pure [] else do
      let ls ← env.bytes (.sp .global) k m src
      pure [⟨ls, .read .weak (.feed .src) v⟩, ⟨ld.take m, .copy 0⟩]
    pure (⟨[[.issue .cpAsync]], [rd ++ (if m < k then [⟨ld.drop m, .write .weak 0⟩] else [])]⟩, s.adv)
  | .cpArrive inc mb, (v, w) => do
    let lm ← env.mbar (.sp .shared) (← s.val env mb)
    let own := if inc then [[.acc ⟨lm, .rmw .weak .mbInc none v⟩]] else []
    pure (⟨[.issue .cpArrive] :: own, [[.signal lm (if inc then .mb 0 (-1) else .mb 1 0) w]]⟩, s.adv)
  | .groupCommit b, () => pure (⟨[[.commitGroup b]], []⟩, s.adv)
  | .asyncWait d, () => pure (⟨[[.asyncWait d]], []⟩, s.adv)
  | .mma k d o a aT b i ms en, cs => do
    let x ← env.mmaOf s k d o a aT b i ms en
    let ss ← env.sides
    guard (x.ok ss.length ∧ cs.length = ss.length)
    let f ← x.arith env.arch
    let us ← ((List.range ss.length).zip cs).mapM fun (h, vs, ws) => do
      let rs ← env.mmaReads x ss h
      let ds ← env.mmaCells x (← ss[h]?).tm ss.length
      let es := x.outs f vs ss.length
      guard (vs.length = rs.length ∧ ws.length = es.length ∧ ∀ p ∈ es.zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2))
      pure ((rs.zip vs).map (fun ((fp, op), v) => (⟨fp, .read .weak (.feed op) v⟩ : Access L Nat .unit)) ++
        if ds.isEmpty then [] else [⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩])
    pure (⟨[us.map fun _ => .issue (.mma x.d (x.m, x.n) (if x.aTmem then some x.a else none))], us⟩, s.adv)
  | .tcCp d o sd, vs => do
    let a := ((← s.val env d) + o) % 2 ^ 32
    let dc ← Desc.of (← s.val env sd)
    let ss ← env.sides
    guard (vs.length = ss.length)
    let us ← (ss.zip vs).mapM fun (c, v) => do
      let ls ← (cpWords.mapM fun (r, j) => do
        let (w, a) ← c.sh (env.window + dc.address false 4 r j); env.bytes w 4 4 a).map List.flatten
      let cs ← (← env.span a tmemLanes 8).mapM c.tm
      pure [(⟨ls, .read .weak (.feed .src) v⟩ : Access L Nat .unit), ⟨cs, .copy 0⟩]
    pure (⟨[us.map fun _ => .issue (.tcCp a)], us⟩, s.adv)
  | .commit mb cm, ws => do
    let mb ← s.val env mb
    let ds := env.dests .cluster (← cm.mapM (s.val env))
    guard (ws.length = ds.length)
    let us ← (ds.zip ws).mapM fun ((dw, ad), w) => do
      pure [(.signal (← env.mbar dw (← ad mb)) (.mb 1 0) w : Access L Nat .unit)]
    pure (⟨[us.map fun _ => .issue .commit], us⟩, s.adv)
  | i@(.alloc a n), (mt, v, b, u, w, w', pv, blk) => do
    let n ← s.val env n
    let k ← nUnits n
    let la ← env.alloc
    let l := env.meet s.meets
    let ld ← env.bytes (.sp .shared) 4 4 (← s.val env a)
    let ss ← env.sides
    let hand (c : Cmp) (x : Nat) : List (List (Ev L)) := env.pair.toList.map fun p =>
      [.acc ⟨[p.hand], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) (.num x)⟩]
    let put (x : Nat) : List (List (Ev L)) := env.pair.toList.map fun p => [.acc ⟨[p.hand], .write (.strong .relaxed .cluster) x⟩]
    let mine : List (Ev L) := [.acc ⟨ld, .write .weak (unitCols * b)⟩]
    tcStep env s i n mt (fun _ => do
      if (env.pair.isSome && (env.rank env.window).any (· % 2 == 1)) then
        pure (hand .ne (b + 1) ++ [mine] ++ put 0 ++ [[.acc ⟨[l], .rmw .weak .rendezvousArrive none w⟩]])
      else
        let vs := [v, pv].take ss.length
        guard (vs.all (·.fits b k))
        let ls ← ss.mapM (·.tm la)
        let cs ← ss.mapM fun c => do (← env.span (unitCols * b) tmemLanes (unitCols * k)).mapM c.tm
        pure ((ls.zip vs).map (fun (l, x) => [.acc ⟨[l], .rmw .weak (.alloc b k) (some (.wait (.room k))) x⟩]) ++
          [[.acc ⟨cs.flatten, .rmw .weak (.alloc b k) none u⟩], mine] ++ hand .eq 0 ++ put (b + 1) ++
          (if blk then hand .eq 0 else []) ++ [[.acc ⟨[l], .rmw .weak .rendezvousArrive none w⟩]]))
      [[.acc ⟨[l], .read .weak (.wait (.reached (env.peers + 1))) w'⟩]]
  | i@(.dealloc t n), (mt, v, u, w, blk) => do
    let t ← s.val env t
    let n ← s.val env n
    let k ← nUnits n
    let la ← env.alloc
    tcStep env s i (Nat.pair n t) mt (fun _ => do
      let cs ← env.span t tmemLanes (unitCols * k)
      pure [[.acc ⟨[la], .rmw .weak (.dealloc t k) none v⟩, .acc ⟨cs, .rmw .weak (.dealloc t k) none u⟩]])
      (env.peerWait la blk (.freed t k) w)
  | i@(.relinquish), (mt, v, w, blk) => do
    let la ← env.alloc
    tcStep env s i 0 mt (fun _ => some [[.acc ⟨[la], .rmw .weak .relinquish none v⟩]])
      (env.peerWait la blk .relinquished w)
  | i@(.tcLd sh ds t o h), (mt, cs) => do
    let a := ((← s.val env t) + o) % 2 ^ 32
    let ls ← env.tcCells sh ds.length a h
    guard (cs.length = ds.length ∧ ∀ c ∈ cs, Loaded 4 c.1 c.2)
    tcIssue env s i a mt .tcLd ((ls.zip cs).map fun (l, v, _) => ⟨[l], .read .weak (.feed .tmem) v⟩)
      ((ds.zip cs).foldl (fun t (d, _, n) => t.set d n) s)
  | i@(.tcSt sh t o h xs), mt => do
    let a := ((← s.val env t) + o) % 2 ^ 32
    let ls ← env.tcCells sh xs.length a h
    let xs ← xs.mapM (s.val env)
    tcIssue env s i a mt .tcSt ((ls.zip xs).map fun (l, x) => ⟨[l], .write .weak (x % 2 ^ 32)⟩) s
  | i@(.tcWait b), mt => meetStep env s i 0 false mt [[.asyncWait (if b then .tcSt else .tcLd)]] (some s)
  | i@(.ldmatrix tr ds a), (mt, cs) => do
    guard (ds.length ∈ [1, 2, 4] ∧ cs.length = 2 * ds.length ∧ ∀ c ∈ cs, Loaded 2 c.1 c.2)
    let (rest, s') := match env.matrixCells tr ds.length mt.1 with
      | some ls =>
        ([(ls.zip cs).map fun (fp, v, _) => .acc ⟨fp, .read .weak .ret v⟩],
         some (ds.zipIdx.foldl (fun t (d, m) =>
           t.set d (cat 16 (cs.getD (2 * m + 1) (.num 0, 0)).2 (cs.getD (2 * m) (.num 0, 0)).2)) s))
      | none => ([], none)
    meetStep env s i (← s.val env a) false mt rest s' (env.matrixOk ds.length mt.1)
  | i@(.stmatrix tr a xs), mt => do
    guard (xs.length ∈ [1, 2, 4])
    let ws := (← xs.mapM (s.val env)).flatMap fun w => [bits w 0 16, bits w 16 16]
    let (rest, s') := match env.matrixCells tr xs.length mt.1 with
      | some ls => ([(ls.zip ws).map fun (fp, v) => .acc ⟨fp, .write .weak v⟩], some s)
      | none => ([], none)
    meetStep env s i (← s.val env a) false mt rest s' (env.matrixOk xs.length mt.1)
  | .prefetchMap a, () => do
    let _ ← env.tmap (← s.val env a)
    pure (⟨[], []⟩, s.adv)
  | i@(.mmaSync elt acc ds as_ bs cs), (mt, ws) => do
    let x := Numerics.Key.sync elt acc env.arch
    let f ← x.check.toOption
    let w := acc.bits
    guard (ds.length = w / 8 ∧ as_.length = 4 ∧ bs.length = 2 ∧ cs.length = w / 8 ∧ ws.length = 4 ∧ ∀ v ∈ ws, v < 2 ^ w)
    let es := mmaSyncOuts env x f (← cs.mapM (s.val env)) mt.1
    guard (es.all fun es => (es.zip ws).all fun (e, v) => e.all (· == v))
    let outs := if w = 32 then ws else [cat 16 (ws.getD 1 0) (ws.getD 0 0), cat 16 (ws.getD 3 0) (ws.getD 2 0)]
    meetStep env s i ((← (as_ ++ bs).mapM (s.val env)).foldr (fun x a => bits x 0 32 + 2 ^ 32 * a) 0) false mt []
      (es.map fun _ => (ds.zip outs).foldl (fun t (d, v) => t.set d v) s)
  | i@.setmaxnreg, (mt, u) => do
    let l ← env.wg
    meetStep env s i 0 false mt [[.acc ⟨[l], .rmw .weak (.wg s.pc (env.tid % wgThreads) env.wgLanes) none u⟩]] (some s)
  | .exit, () => pure (⟨[[.exit]], []⟩, { s with pc := env.code.length })
  | .trap, () => none

/-- **The step** of line `(g, i)`: its instruction's step when its guard holds, and an empty step when the guard fails.
None after a meeting's checks failed, or where a register it reads has no value (D82). A lane whose guard fails joins
no rendezvous, so mates that disagree with it about the guard wait for it and hang, unless it reaches the line again
later at the same count and meets them there. PTX calls the behavior undefined at an `.aligned` instruction
(S:26734–26737, S:26939–26942, S:41563–41566); this is an open corner (D-WARP at `MeetOk`). A guard false for every
lane is fine. -/
def step (env : Env R L) (s : TState R) (g : Guard R) (i : Instr R) (c : Choice i) : Option (StepOut L × TState R) := do
  guard (s.fault = false)
  if ← g.eval env s then Instr.step env s i c else pure (⟨[], []⟩, s.adv)

/-- **The thread relation**: some choice for the instruction at the thread's pc gives record `r` and state `s'`. -/
def Valid (env : Env R L) (s : TState R) (r : StepOut L) (s' : TState R) : Prop :=
  match env.code[s.pc]? with
  | some (g, i) => ∃ c : Choice i, step env s g i c = some (r, s')
  | none => False

/-! ## Executions of a program

An execution of runs is any execution whose events are the runs' events, each once (`Prog.Executes`). The execution
adds only identities, so no event stands for a position past the runs.

Three things are judged of a program: whether an admitted execution leaves a thread where no step is valid
(`Prog.Undefined`); whether runs stopped anywhere stall (`Prog.Hangs`); and whether it is safe (`Prog.Safe`): not
undefined, every run bounded, nothing going wrong in runs stopped anywhere (`Exec.Wrong`), no complete run faulty
(`Exec.Faulty`), and no hang. -/

/-- A run from `s` to `s'` emitting `rs`. -/
def Run (env : Env R L) : TState R → List (StepOut L) → TState R → Prop
  | s, [], s' => s' = s
  | s, r :: rs, s'' => ∃ s', Valid env s r s' ∧ Run env s' rs s''

/-- An event of a program's execution, named by its position: a location's initial value (each byte's, S:6873–6876);
event `j` of stage `k` of record `i` of thread `t`; or event `j` of unit `u` of record `i` of thread `t`. -/
inductive Name (Th L : Type)
  | init (l : L)
  | own (t : Th) (i k j : Nat)
  | unit (t : Th) (i u j : Nat)
  deriving DecidableEq

/-- A program: each thread's environment and CTA, each CTA's cluster, each location's initial value, the layout (each
location's space and home CTA), and what a `try_cancel`'s response says. -/
structure Prog (Th Cta Clu L R : Type) where
  env : Th → Env R L
  cta : Th → Cta
  clu : Cta → Clu
  init : L → Val
  space : L → Space
  home : L → Cta
  /-- What a `try_cancel`'s response says: PTX's "16-byte opaque value" (S:30373–30376) as the front end lays it out
  (D75, `Front.clcAnswer`). `none` means no response of this launch; `some none`, the request failed; `some (some c)`,
  it cancelled cluster `c` (S:30342–30343). There is no default: a run past a request answered `none` is not scheduled
  (`Scheduled`), so every program states its launch's responses; a decoded program's are the front end's
  (`Front.Decoded.answer`, `KLaunch.prog`). -/
  answer : Nat → Option (Option Clu)

variable {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta]
  [Inhabited Clu] [Inhabited L]

/-- The identities of a program's executions: a record is a thread's and its position in the thread's run. -/
abbrev ids (Th Cta Clu L : Type) [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta]
    [Inhabited Clu] [Inhabited L] : Ids :=
  { Th, Rec := Th × Nat, Cta, Clu, Loc := L }


/-- Event `j` of stage `k` of record `i` of thread `t`, if the runs have it. -/
def ownAt (runs : Th → List (StepOut L)) (t : Th) (i k j : Nat) : Option (Ev L) :=
  ((runs t)[i]?).bind fun r => (r.own[k]?).bind (·[j]?)

namespace Prog

variable (P : Prog Th Cta Clu L R) (runs : Th → List (StepOut L))

/-- The event at a position of the runs, naming events by position; none past the runs. Unit `u`'s issuer is its
record's `u`th event of stage 0, since a step's record with unit work begins with one issue per unit
(`Proofs/Kit/StepFacts.lean`'s `Prog.Executes.issuer`). A copy's source is its unit's event at the position it names. -/
def evAt : Name Th L → Option (Event (ids Th Cta Clu L) (Name Th L))
  | .init l => some (.init l (P.init l))
  | .own t i k j => (ownAt runs t i k j).map (.own t (t, i) k)
  | .unit t i u j => ((runs t)[i]?).bind fun r => ((r.unit[u]?).bind (·[j]?)).map fun b =>
    .unit (.own t i 0 u) ⟨b.fp, b.op.mapR (.unit t i u)⟩

/-- `G` is an execution of the runs: its events are the runs' events, each once (`name`); its records are ordered as in
the runs, and its layout is the program's; its reads-from and coherence are its own. -/
def Executes {E : Type} (G : Exec (ids Th Cta Clu L) E) : Prop :=
  ∃ name : E → Name Th L, Function.Injective name ∧ (∀ n, (P.evAt runs n).isSome → ∃ e, name e = n) ∧
    (∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name)) ∧ (G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) ∧
    G.cta = P.cta ∧ G.clu = P.clu ∧ G.space = P.space ∧ G.home = P.home ∧ G.answer = P.answer

/-- Record `i` of thread `t` cancelled the launch of cluster `c` (S:30336–30344): one of its issues is a `try_cancel`'s
whose response says so (`AsyncOp.tryCancel`, `answer`). -/
def Cancels (t : Th) (i : Nat) (c : Clu) : Prop :=
  ∃ r j, ownAt runs t i 0 j = some (.issue (.tryCancel r)) ∧ P.answer r = some (some c)

/-- **The scheduler**, read off the runs. Each response is one the launch can give (`answer`). A cancelled cluster "has
not started running yet" (S:30336–30337), so its threads have no record. And "no other successful response from other
clusterlaunchcontrol.try_cancel operations from the same grid will contain that id" (S:30342–30344), so no other record
cancels it. Which cluster a request cancels, and whether it fails, PTX leaves open, and so does this definition. -/
def Scheduled : Prop :=
  (∀ t i j r, ownAt runs t i 0 j = some (.issue (.tryCancel r)) → (P.answer r).isSome) ∧
  ∀ t i c, P.Cancels runs t i c →
    (∀ t' i', P.Cancels runs t' i' c → t' = t ∧ i' = i) ∧ ∀ t', P.clu (P.cta t') = c → runs t' = []

/-- **The grid ran** (S:1707–1710: a kernel "is executed as a batch of threads organized as a grid of clusters"):
each thread's run is a run of its thread relation from the initial state that has exited, unless a request cancelled
its cluster's launch (S:30336–30337), the one way a cluster of the grid does not run. -/
def Complete : Prop :=
  ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ (Exited (P.env t) s ∨ ∃ t' i, P.Cancels runs t' i (P.clu (P.cta t)))

/-- **The warp instances**, read off the runs: every meeting reads the instance its location names. Lane `q` offers `o`
there exactly when a thread of lane `q` has a meeting there offering `o`. In a prefix of the runs, a lane not there yet
offers nothing, but a wait that returned has counted every participant's arrival (`Step.syncEvs`). -/
def Met : Prop :=
  ∀ t i k j l x ins, ownAt runs t i k j = some (.meet l x ins) → ∀ (q : Fin 32) o, ins q = some o ↔
    ∃ t' i' k' j' y, ownAt runs t' i' k' j' = some (.meet l o y) ∧ (P.env t').lane = q

/-- **Runs of the threads**, which `Undefined`, `Hangs` and `Safe` range over: each thread's is a run of its thread
relation from the initial state, stopped anywhere; their meetings read the instances read off them (`Met`); and they
are scheduled (`Scheduled`), so no thread of a cluster a request cancels runs. -/
def Runs : Prop := (∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) ∧ P.Met runs ∧ P.Scheduled runs

/-- The runs leave a thread in a state where no step is valid, before exiting. -/
def Stuck : Prop :=
  ∃ t s, Run (P.env t) (P.env t).start (runs t) s ∧ ¬Exited (P.env t) s ∧ ∀ r s', ¬Valid (P.env t) s r s'

/-- **The launch's participants**, the front end's premise (`Env.ctaSize`, `Env.cluSize`, `Env.wgLanes`). Each thread's
`ctaSize` is 32 for each warp of its CTA that holds a program thread; its `cluSize` is the number of program threads in
its cluster; and its `wgLanes` holds the program threads of its warpgroup by index modulo `wgThreads`. Its warpgroup is
its CTA's `⌊tid / wgThreads⌋`th, `tid` being its index in its CTA (`Env.tid`). So its `lanes` are the lanes of the
program's threads in its warp, a warp's threads being numbered in sequence (S:1656–1658). A litmus program's threads
are the ones it lists; a judgment of a program built by hand assumes this premise where it reads the widths. -/
def Launch [Fintype Th] : Prop :=
  ∀ t, (P.env t).ctaSize = 32 * ((Finset.univ.filter fun t' => P.cta t' = P.cta t).image fun t' => (P.env t').tid / 32).card ∧
    (P.env t).cluSize = (Finset.univ.filter fun t' => P.clu (P.cta t') = P.clu (P.cta t)).card ∧
    ∀ k : Fin wgThreads, (P.env t).wgLanes.testBit k.val ↔
      ∃ t', P.cta t' = P.cta t ∧ (P.env t').tid / wgThreads = (P.env t).tid / wgThreads ∧ (P.env t').tid % wgThreads = k.val

/-- The program is undefined: an admitted execution of runs of its threads (`Runs`) leaves a thread where no step is
valid (D82); from there it behaves arbitrarily. -/
def Undefined : Prop :=
  ∃ runs, P.Runs runs ∧ P.Stuck runs ∧ ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes runs G ∧ G.Admitted

/-- **The program hangs**: runs of its threads (`Runs`) have an execution that stops for good at the done events `D`
(`Exec.HangAt`, which admits the done events; the execution itself need not be admitted), and every thread whose events
are all done has exited or had its cluster cancelled by a done request. So a thread that merely stopped early, or never
started, is not where a run stops for good; nor is a thread of a cluster that a request not yet made would cancel,
since a cluster not cancelled starts (D-FAIR; S:30336–30337 cancels only "a cluster that has not started running
yet"). A thread waiting forever is where a run stops, whatever follows its wait (a `trap`, or a step never valid). A
thread looping forever without waiting is not (`Exec.HangAt`, D-FAIR): `Hangs` states no livelock, which `Safe`'s
bound excludes. -/
def Hangs : Prop :=
  ∃ runs, P.Runs runs ∧ ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E) (D : E → Prop), P.Executes runs G ∧ G.HangAt D ∧
    ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ ((∀ e, G.thOf e = some t → D e) → Exited (P.env t) s ∨
      ∃ e t' q r, D e ∧ G.ev e = .own t' q 0 (.issue (.tryCancel r)) ∧ P.answer r = some (some (P.clu (P.cta t))))

/-- **A safe program**, under D-FAIR (`Exec.HangAt`). Nothing is undefined (`Undefined`). Some `n` bounds every admitted
execution of runs of the threads (`Runs`): each thread has made at most `n` steps, nothing has gone wrong
(`Exec.Wrong`), and, where the runs are complete, nothing is faulty (`Exec.Faulty`). The faults judged only on complete
runs are a remote access outside its CTA's lifetime and an object held at the end, since a run stopped early would show
them even where its later steps would avoid them. And the program does not hang (`Hangs`). Everything else reads runs
stopped anywhere, so a fault or hang that no complete run reaches is seen, such as one past a wait that never answers,
at a line no run passes. The bound makes a fair run end or wait. A loop that never waits and never ends, including a
loop polling another thread that the front end does not recognize as a wait (`Front/Loop.lean`), has admitted runs of
every length (a prefix of a run is one), so its program is never safe, though `Hangs` states no livelock. That a
complete run exists, what it outputs, and that the program's widths are its threads' (`Launch`, which every kernel
launch meets: `Proofs/Kit/Launch.lean`) are stated beside this definition, not in it. -/
def Safe : Prop :=
  ¬P.Undefined ∧
    (∃ n, ∀ runs, P.Runs runs →
      ∀ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes runs G → G.Admitted →
        (∀ t, (runs t).length ≤ n) ∧ ¬G.Wrong ∧ (P.Complete runs → ¬G.Faulty)) ∧
    ¬P.Hangs

end Prog

end Lachesis

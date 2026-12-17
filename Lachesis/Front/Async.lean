import Front.Memory

/-!
# Asynchronous copies, Tensor Memory and matrices

The table's entries for the bulk and tensor copies and their groups, `cp.async`, `cp.reduce`, the `tcgen05` family,
cluster launch control, and the warp-level matrix instructions. Each entry cites its instruction's syntax block.
-/

namespace Lachesis.Front

/-! ## Bulk copies and Tensor Core -/

def completion : R Bool := need "completion" [("mbarrier::complete_tx::bytes", true), ("bulk_group", false)]

/-- `cp.async.bulk{.weak}.dst.src.completion{.multicast::cluster} [dst], [src], size{, [mbar]}{, ctaMask}`
(S:21101–21210): `Instr.cpBulk`, in PTX's directions. A copy to `.shared::cta` or `.shared::cluster` from `.global`,
or to `.shared::cluster` from `.shared::cta`, completes on an mbarrier in the destination's window; one to `.global`
from `.shared::cta` is in the bulk async-group. `.multicast::cluster` takes only `.shared::cluster` from `.global`,
with a 16-bit `ctaMask`. -/
def cpBulk : Form := do
  refuseQ (· == "relaxed") "cp.async.bulk.relaxed.scope (S:21117)"
  ignore ["weak"] "the copy's one semantics (S:21104, S:21139, S:21175, S:21193)"
  let dw ← need "destination" bulkWins
  let sw ← need "source" bulkWins
  let mbQ ← completion
  let mc ← flag "multicast::cluster"
  let dir := match dw, sw, mbQ with
    | .sp .shared, .sp .global, true | .cluster, .sp .global, true | .cluster, .sp .shared, true
    | .sp .global, .sp .shared, false => true
    | _, _, _ => false
  if !dir || (mc && !(dw == .cluster && sw == .sp .global)) then throw "not covered: cp.async.bulk in this direction"
  let d ← mem dw
  let s ← mem sw
  let k ← src (.b 32)
  let mb ← if mbQ then some <$> mem dw else pure none
  let cm ← if mc then some <$> src (.b 16) else pure none
  pure (.ins [.cpBulk dw sw d s (.bytes k) mb cm false])

/-- `cp.async.bulk.tensor.Nd.dst.src{.tile}.completion{.cta_group::k}{.multicast::cluster}` (S:22215–22405): a tile,
the box at the coordinates `[map, {c, …}]` names (`Span.tile`), with the map's address on the global side. A load to
`.shared::cta` or `.shared::cluster` from `.global` completes on an mbarrier, which with `.cta_group::2` may be in the
destination's CTA or its peer (`Instr.cpBulk`'s `g`, S:22387–22393). A store to `.global` from `.shared::cta` is in the
bulk async-group. Refused by name: the `im2col` modes, and a store with `.cta_group::2`, which is ill-formed because
`.cta_group` needs the mbarrier completion (S:22387). -/
def cpTensor : Form := do
  refuseQ (· == "relaxed") "cp.async.bulk.relaxed.scope (S:21117)"
  refuseQ (fun q => q.startsWith "override::" || q.startsWith "im2col::w" || q == "im2col_no_offs::w" || q.startsWith "tile::")
    "cp.async.bulk.tensor .override, im2col::w, gather4 or scatter4, or an OOB-NaN or 96-byte-swizzle map (S:22101, S:4758, S:4539, S:4529, S:5155)"
  let dim ← need "dimension" [("1d", 1), ("2d", 2), ("3d", 3), ("4d", 4), ("5d", 5)]
  let dw ← need "destination" bulkWins
  let sw ← need "source" bulkWins
  ignore ["tile"] "the load mode assumed when absent (S:22399)"
  refuseQ (["im2col", "im2col_no_offs"].contains ·) "cp.async.bulk.tensor's im2col modes (S:22232, S:22273)"
  let g := (← oneOf ["cta_group::1", "cta_group::2"]) == some "cta_group::2"
  let mbQ ← completion
  let mc ← flag "multicast::cluster"
  if mc && !(dw == .cluster && sw == .sp .global) then throw "not covered: cp.async.bulk.tensor's multicast in this direction"
  let tile : R (Src Reg × List (Src Reg)) := do
    let .mem [m, .vec cs] ← next | throw "a tensor map and its coordinates expected"
    if cs.length != dim then refuse "ill-formed: coordinates of another dimension (S:22224-22274)"
    pure (← srcOf (.b 64) m, ← cs.mapM (srcOf (.b 32)))
  match dw, sw, mbQ with
  | .sp .shared, .sp .global, true | .cluster, .sp .global, true =>
    let d ← mem dw
    let (m, cs) ← tile
    let mb ← mem dw
    let cm ← if mc then some <$> src (.b 16) else pure none
    pure (.ins [.cpBulk dw (.sp .global) d m (.tile cs) (some mb) cm g])
  | .sp .global, .sp .shared, false =>
    if g then refuse "ill-formed: .cta_group without an mbarrier (S:22387)"
    let (m, cs) ← tile
    let s ← mem sw
    pure (.ins [.cpBulk (.sp .global) sw m s (.tile cs) none none false])
  | _, _, _ => throw "not covered: cp.async.bulk.tensor in this direction"

/-- `cp.async.bulk.commit_group` (S:23020–23065) where `bulk`, else `cp.async.commit_group` (S:20885–21000). -/
def groupCommit (bulk : Bool) : Form := pure (.ins [.groupCommit bulk])

/-- `cp.async.bulk.wait_group{.read} N` (S:23066–23115) where `bulk`, else `cp.async.wait_group N` (S:20885–21000). -/
def groupWait (bulk : Bool) : Form := do
  let rd ← if bulk then flag "read" else pure false
  let some n ← natLit? (← next) | throw "a constant expected"
  pure (.ins [.asyncWait (if rd then .groupRead n else .group bulk n)])

/-- A `tcgen05` instruction's required `.cta_group::1` or `.cta_group::2`: whether it is paired. PTX makes the value
the kernel's: "all tcgen05 instructions within a kernel must specify the same value of .cta_group" (S:41557;
`kernelGroup`). The kernel's value gives each step its pair (`Env.pair`), so the instruction carries no operand for
it. -/
def group : R Bool := need "cta group" [("cta_group::1", false), ("cta_group::2", true)]

/-- A statement's `.cta_group::k`, where it names one: `tcgen05`'s (`group`) or a tensor copy's (S:22387–22393). -/
def Stmt.ctaGroup (s : Stmt) : Option String := s.op.find? (·.startsWith "cta_group::")

/-- The `.cta_group` of a kernel's `tcgen05` statements: paired where they name `.cta_group::2`. Refused by name: a
kernel naming both (S:41557). -/
def kernelGroup (ss : List Stmt) : Except String Bool := do
  let gs := (ss.filterMap fun s => if s.op.head? == some "tcgen05" then s.ctaGroup else none).eraseDups
  if gs.length > 1 then throw "refused: ill-formed: tcgen05 instructions of both .cta_group::1 and .cta_group::2 in one kernel (S:41557)"
  pure (gs == ["cta_group::2"])

/-- `tcgen05.mma.cta_group::k.kind [d], a, b, idesc{, disable-output-lane}, en` (S:43944–43960), with A in Tensor
Memory (`[a]`) or given by its descriptor: `Instr.mma`. Refused by name: `.kind::tf32` and `.kind::i8` (D190), a
negated `enable-input-d`, and, under `.cta_group::2`, the disable-output-lane mask, whose eight words PTX maps to no
CTA (S:44181–44189).

Departure from PTX (stricter): D190. `tcgen05.mma` with `.kind::tf32` or `.kind::i8` is refused by name. PTX:
S:43954, S:44037 (the kinds). Basis: every `tcgen05` form of the production kernels studied decodes without them, and
the kinds read (`MmaKind`) are those MMA-Sim's function is taken for (D15). -/
def tcMma : Form := do
  let g ← group
  let some k ← need "kind" [("kind::f16", some MmaKind.f16), ("kind::f8f6f4", some .f8f6f4), ("kind::tf32", none),
      ("kind::i8", none)] | refuse "tcgen05.mma .kind::tf32 and .kind::i8 (D190)"
  let (d, dk) ← tmem
  let (a, aT) ← match ← next with
    | o@(.mem _) => do let (t, k) ← tmemOf o; pure (t, some k)
    | o => do pure (← srcOf (.b 64) o, none)
  let b ← src (.b 64)
  let i ← src (.b 32)
  let (ms, en) ← match ← next with
    | .vec zs => do
      if zs.length != (if g then 8 else 4) then refuse "ill-formed: disable-output-lane has 4 elements, 8 with .cta_group::2 (S:44181-44190)"
      if g then refuse "tcgen05.mma.cta_group::2's disable-output-lane, whose eight words PTX maps to no CTA (S:44181-44189)"
      pure (← zs.mapM (srcOf (.b 32)), ← predSrc)
    | o => do pure ([], ← predSrcOf o)
  if en.2 then refuse "a negated enable-input-d"
  pure (.ins [.mma k d dk a aT b i ms en.1])

/-- `tcgen05.commit.cta_group::k.mbarrier::arrive::one.shared::cluster{.multicast::cluster}.b64 [mb]{, ctaMask}`
(S:45111–45156): `Instr.commit`, `.multicast::cluster` taking a 16-bit CTA mask. Refused by name: a generic barrier
address. -/
def tcCommit : Form := do
  let _ ← group
  need "completion" [("mbarrier::arrive::one", ())]
  let mc ← flag "multicast::cluster"
  let w ← mbSpace [("shared::cluster", .cluster)]
  let mb ← mem w
  pure (.ins [.commit mb (← if mc then some <$> src (.b 16) else pure none)])

/-! ## Asynchronous copies -/

/-- `cp.async.{ca,cg}.shared{::cta}.global [dst], [src], cp-size{, src-size}` (S:20856–20884): `Instr.cpAsync`.
`.cg` copies 16 bytes; `src-size` is `cp-size` where none is given; a prefetch size is a hint (`prefetchSize`).
Refused by name: the predicate `ignore-src` (S:20886–20889). -/
def cpAsync : Form := do
  let cg ← need "cache operator" [("ca", false), ("cg", true)]
  need "destination" [("shared", ()), ("shared::cta", ())]
  need "source" [("global", ())]
  prefetchSize (.sp .global)
  let d ← mem (.sp .shared)
  let s ← mem (.sp .global)
  let some k := (← natLit? (← next)).filter ([4, 8, 16].contains ·) | throw "cp.async's size is 4, 8 or 16"
  if cg && k != 16 then throw "cp.async.cg copies 16 bytes (S:20858-20859)"
  let n ← match ← next? with
    | some (.word w) =>
      if (← read).name w matches some (.reg _ .pred) then refuse "cp.async's ignore-src (S:20886-20889)"
      else srcOf (.u 32) (.word w)
    | some o => srcOf (.u 32) o
    | none => pure (.imm k)
  pure (.ins [.cpAsync d s k n])

/-- `cp.async.wait_all`, read as the two lines it "is equivalent to: `cp.async.commit_group; cp.async.wait_group 0;`"
(S:21036–21039). -/
def asyncWaitAll : Form := pure (.ins [.groupCommit false, .asyncWait (.group false 0)])

/-- `cp.async.mbarrier.arrive{.noinc}.shared{::cta}.b64 [mb]` (S:29751–29769). -/
def asyncArrive : Form := do
  let noinc ← flag "noinc"
  let w ← mbSpace ctaShared
  pure (.ins [.cpArrive (!noinc) (← mem w)])

/-- `cp.reduce.async.bulk.global.shared::cta.bulk_group.op.type [dst], [src], size` (S:21425–21460; the `.global`
row, S:21531–21545): `Instr.cpReduce`. Its type and operation are read as `atom`'s (`atomOp`, with the floats `.f32`,
`.f64`, `.f16` and `.bf16`), always preserving subnormals (S:21500–21503; `.f64` supports them, S:11208–11209).
Refused by name: `.min` and `.max` on `.f16` and `.bf16` (S:21531–21545). -/
def cpReduce : Form := do
  refuseQ (fun q => ["shared::cluster", "relaxed", "tensor"].contains q)
    "cp.reduce.async.bulk to .shared::cluster, with .sem.scope or .L2::cache_hint, or .tensor (S:21432, S:22656)"
  need "destination" [("global", ())]
  need "source" [("shared::cta", ())]
  need "completion" [("bulk_group", ())]
  let q := (← getThe Rest).quals
  if let (some o, some t) := (q.find? (["min", "max"].contains ·), q.find? (["f16", "bf16"].contains ·)) then
    refuse s!"cp.reduce.async.bulk.{o}.{t} (S:21531-21545)"
  let (t, _, o) ← atomOp ["f32", "f64", "f16", "bf16"] (fun _ => some false) false
  let d ← mem (.sp .global)
  let s ← mem (.sp .shared)
  let k ← src (.u 32)
  pure (.ins [.cpReduce d s k o (t.width / 8)])

/-- `prefetch.tensormap [a]` (S:19065–19080), generic addressing: `Instr.prefetchMap`. -/
def prefetchMap : Form := do need "kind" [("tensormap", ())]; pure (.ins [.prefetchMap (← mem .generic)])

/-- Plain `prefetch.global.L1/L2 [a]` (S:19050–19136). Evaluate the
address under the original guard, into an inaccessible temporary. No
load value, synchronization or cache state is exposed. D-PFG requires
valid global targets. The distinct .valid_addr and eviction variants
are deliberately left unread. Tensor maps retain their own validity check. -/
def prefetch : Form := do
  if !(← flag "global") then return ← prefetchMap
  need "cache level" [("L1", ()), ("L2", ())]
  let a ← mem (.sp .global)
  pure (.ins [.alu .mov (← freshReg) [a]])

/-! ## Tensor Memory -/

/-- The `.cta_group::k.sync.aligned` qualifiers of `tcgen05.alloc.cta_group::k.sync.aligned.shared::cta.b32 [dst],
nCols`, `tcgen05.dealloc.cta_group::k.sync.aligned.b32 taddr, nCols` and
`tcgen05.relinquish_alloc_permit.cta_group::k.sync.aligned` (S:41435–41439, S:41606–41620), read by `tcAlloc`,
`tcDealloc` and `tcRelinquish`. -/
def ctaGroupSync : R Unit := do
  let _ ← group
  syncAligned
def tcAlloc : Form := do
  ctaGroupSync
  if !(← flag "shared::cta") then refuse "a generic tcgen05.alloc destination (S:41435; no form reads one)"
  need "type" [("b32", ())]
  let a ← mem (.sp .shared)
  pure (.ins [.alloc a (← src (.b 32))])
def tcDealloc : Form := do
  ctaGroupSync
  need "type" [("b32", ())]
  let t ← src (.b 32)
  pure (.ins [.dealloc t (← src (.b 32))])
def tcRelinquish : Form := do ctaGroupSync; pure (.ins [.relinquish])

/-- The `tcgen05.ld` and `st` shapes, each with its registers per repeat (Tables 59, 61, S:41764–41826). Refused by
name: `.16x64b` and `.16x128b`, which no production kernel studied or litmus test uses. -/
def tcShapes : List (String × Option (TcShape × Nat)) :=
  [("32x32b", some (.s32x32b, 1)), ("16x256b", some (.s16x256b, 4)), ("16x32bx2", some (.s16x32bx2, 1)),
   ("16x64b", none), ("16x128b", none)]

/-- `tcgen05.ld.sync.aligned.shape.num.b32 r, [taddr]{, half}` and `tcgen05.st.sync.aligned.shape.num.b32 [taddr]{, half},
r` (S:41686–41757, S:41191–41200). The vector has the size the shape and repeat give, at most 128 registers, and
`.16x32bx2`'s half-split offset is an immediate. Refused by name: `.pack::16b` and `.unpack::16b`. -/
def tcLdSt (isLd : Bool) : Form := do
  syncAligned
  let some (sh, per) ← need "shape" tcShapes |
    refuse "tcgen05.ld/st .16x64b and .16x128b (S:39398-39443; no in-scope kernel or litmus test uses them)"
  let num ← need "repeat" ((List.range 8).map fun i => (s!"x{2 ^ i}", 2 ^ i))
  refuseQ (["pack::16b", "unpack::16b"].contains ·)
    "tcgen05.ld .pack::16b, tcgen05.st .unpack::16b (S:41686-41689; no in-scope kernel uses them)"
  need "type" [("b32", ())]
  let half : Option Opd → R Nat := fun o => match o with
    | none => if sh == .s16x32bx2 then throw "a half-split offset expected" else pure 0
    | some o => do match ← natLit? o with
      | some v => if sh != .s16x32bx2 then throw "a half-split offset only at .16x32bx2" else pure v
      | none => throw "a half-split offset other than a non-negative immediate"
  let n := per * num
  if n > 128 then refuse "ill-formed: a tcgen05.ld/st vector past 128 registers (Tables 59, 61, S:41764-41826)"
  if isLd then
    let xs ← vecOf n (← next)
    let ds ← xs.mapM (dstOf (.bits 32))
    let (t, k) ← tmem
    pure (.ins [.tcLd sh ds t k (← half (← next?))])
  else
    let (t, k) ← tmem
    let h? ← if sh == .s16x32bx2 then some <$> next else pure none
    let xs ← vecOf n (← next)
    pure (.ins [.tcSt sh t k (← half h?) (← xs.mapM (srcOf (.b 32)))])

/-- `tcgen05.wait::ld.sync.aligned`, `tcgen05.wait::st.sync.aligned` (S:42131–42133): `Instr.tcWait`. -/
def tcWait (st : Bool) : Form := do
  syncAligned
  pure (.ins [.tcWait st])

/-- `tcgen05.fence::before_thread_sync`, `::after_thread_sync` (S:41255–41265). -/
def tcFence (f : Fence) : Form := pure (.ins [.fence f])

/-- `tcgen05.cp.cta_group::k.128x256b [taddr], s-desc` (S:42240–42320): `Instr.tcCp`. Refused by name: the other
shapes. -/
def tcCp : Form := do
  let _ ← group
  if !(← need "shape" [("128x256b", true), ("4x256b", false), ("128x128b", false)]) then
    refuse "tcgen05.cp shapes other than .128x256b (S:42246-42250; no in-scope kernel or litmus test uses them)"
  let (t, k) ← tmem
  pure (.ins [.tcCp t k (← src (.b 64))])

/-! ## Cluster launch control, matrices, control -/

/-- `clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes{.multicast::cluster::all}.b128
[addr], [mbar]` (S:30321–30474): `Instr.tryCancel`. `clusterlaunchcontrol.query_cancel` (S:30475–30534; `clcQuery`)
reads the response's fields (`Front.clcField`, `clcSuccess`) from the 128-bit handle (`Instr.clcQuery`):
`is_canceled.pred.b128 p, h`, `get_first_ctaid::d.b32.b128 r, h` and `get_first_ctaid.v4.b32.b128 {x, y, z, w}, h`.
A `get_first_ctaid` query takes no step where the success bit is clear (S:30511–30512), and `w` is any 32-bit value
(S:30506). -/
def clcTry : Form := do
  need "async" [("async", ())]
  need "state space" [("shared::cta", ())]
  need "completion" [("mbarrier::complete_tx::bytes", ())]
  let mc ← flag "multicast::cluster::all"
  need "type" [("b128", ())]
  let a ← mem (.sp .shared)
  let mb ← mem (.sp .shared)
  let csize := (← read).cluster
  pure (.ins [.tryCancel a mb (if mc then some (.imm (2 ^ csize - 1)) else none)])

def clcQuery : Form := do
  let q ← need "query" [("is_canceled", none), ("get_first_ctaid::x", some (some PTX.Dim3.x)),
    ("get_first_ctaid::y", some (some .y)), ("get_first_ctaid::z", some (some .z)), ("get_first_ctaid", some none)]
  let v4 ← flag "v4"
  let t ← ty ["pred", "b32"]
  need "handle type" [("b128", ())]
  let dO ← next
  let h ← src (.b 128)
  let get := fun (f : Option PTX.Dim3) (d : Reg) =>
    (Instr.clcQuery d h clcSuccess (f.map clcField) : Instr Reg)
  match q, v4, t, dO with
  | none, false, .pred, o => do pure (.ins [get none (← dstOf .pred o)])
  | some (some f), false, .b 32, o => do pure (.ins [get (some f) (← dstOf (.bits 32) o)])
  | some none, true, .b 32, .vec [x, y, z, w] =>
    let x ← dstOf (.bits 32) x
    let y ← dstOf (.bits 32) y
    let z ← dstOf (.bits 32) z
    let w ← if w matches .sink then pure [] else do pure [Instr.havoc 32 (← dstOf (.bits 32) w) []]
    pure (.ins ([get (some .x) x, get (some .y) y, get (some .z) z] ++ w))
  | _, _, _, _ => throw "clusterlaunchcontrol.query_cancel not in the layer"

/-- `mma.sync.aligned.m16n8k16.row.col.dtype.f16.f16.ctype` and its `.bf16` form, and `.m16n8k8` at `.tf32`
(S:34102–34728): `Instr.mmaSync`, with A's and D's types and the fragment sizes PTX's tables give (S:33048–33460,
S:34113–34125). Refused by name: `.m16n8k8` at `.f16` and `.bf16`, unmeasured (D15), and the other shapes and types
PTX gives (S:34112–34184). -/
def mmaSync : Form := do
  need "aligned" [("aligned", ())]
  let some k16 ← one [("m16n8k16", true), ("m16n8k8", false)] | refuse "mma.sync of another shape (S:34112-34184)"
  need "A's layout" [("row", ())]
  need "B's layout" [("col", ())]
  let fl : List (String × Float.Fmt) := [("f16", Float.f16), ("bf16", Float.bf16), ("tf32", Float.tf32), ("f32", Float.f32)]
  let fmt := fl.map fun (s, f) => (s, (s, f))
  let tyOf : R (String × Float.Fmt) := do
    let some x ← one fmt | refuse "mma.sync at another type (S:34112-34184)"
    pure x
  let (dS, acc) ← tyOf
  let (aS, elt) ← tyOf
  let (bS, _) ← tyOf
  let (cS, _) ← tyOf
  let ok := aS == bS && dS == cS && (dS == "f32" || dS == "f16" && aS == "f16") && aS != "f32" &&
    (if k16 then aS != "tf32" else true)
  if !ok then throw "mma.sync not in the layer"
  if !k16 && aS != "tf32" then refuse "mma.sync.aligned.m16n8k8 at a 16-bit type (unmeasured, D15; S:34113-34125)"
  let dc := if dS == "f32" then 4 else 2
  let regs := fun (n : Nat) (w : Bool) => do
    let xs ← vecOf n (← next)
    if w then xs.mapM (dstOf (.bits 32)) else xs.mapM fun o => do pure (← regNamed (· == .bits 32) (match o with | .word s => s | _ => "")).1
  let ds ← regs dc true
  let as_ ← regs 4 false
  let bs ← regs 2 false
  let cs ← regs dc false
  pure (.ins [.mmaSync elt acc ds (as_.map .reg) (bs.map .reg) (cs.map .reg)])

/-- `ldmatrix.sync.aligned.m8n8.num{.trans}.shared{::cta}.b16 d, [a]` and `stmatrix…` (S:34737–34760,
S:35089–35110), `num` being `.x1`, `.x2` or `.x4` registers. Refused by name: the other shapes (S:34737–34744,
S:35089–35091) and generic addressing (S:34756–34758, S:35099–35101). -/
def ldst (isLd : Bool) : Form := do
  syncAligned
  if (← one [("m8n8", ())]).isNone then refuse "ldmatrix or stmatrix of another shape (S:34737-34744, S:35089-35091)"
  let n ← need "num" [("x1", 1), ("x2", 2), ("x4", 4)]
  let tr ← flag "trans"
  if (← one [("shared", ()), ("shared::cta", ())]).isNone then
    refuse "ldmatrix or stmatrix by generic address (S:34756-34758, S:35099-35101)"
  need "type" [("b16", ())]
  if isLd then
    let xs ← vecOf n (← next)
    let ds ← xs.mapM (dstOf (.bits 32))
    pure (.ins [.ldmatrix tr ds (← mem (.sp .shared))])
  else
    let a ← mem (.sp .shared)
    let xs ← vecOf n (← next)
    pure (.ins [.stmatrix tr a (← xs.mapM (srcOf (.b 32)))])

end Lachesis.Front

import Front.Compute
import Front.Async

/-!
# Control instructions, and the table

The entries for control instructions (branches, exits, traps, calls, `setmaxnreg`), and the table of every entry, one
per instruction name (`table`; the others are in `Compute.lean`, `Memory.lean` and `Async.lean`). A statement is read by
the entry with the longest name its opcode begins with (`lookupForm`).
-/

namespace Lachesis.Front

/-! ## Control -/

/-- `bra{.uni} L` (S:26330–26353). `bra.uni` is read as `bra`, whose semantics it shares (S:26349–26353), and counted
for a warning, guarded ones apart (`Names.guarded`, `Warned`). `.uni` promises that "all active threads in a warp that
are currently executing this instruction have identical values for the guard predicate and branch target"
(S:26346–26347). Unguarded, its guard is true in every thread and its target one label, so the promise holds and the
reading is exact; guarded, it rests on D-UNI. `ret` and `exit` (S:26537–26603): the thread exits.

Departure from PTX (premise, looser): D-UNI. A guarded `bra.uni` is read as the guarded `bra`. The premise: wherever it
runs, its guard agrees across the active threads of its warp, as `.uni` promises (S:26346–26347). ptxas relies on the
promise: on sm_90a and later, a loop closed by a guarded `bra.uni` whose guard diverges keeps a uniform counter and does
not reconverge (T1286). PTX: S:26346–26347. Basis: what kernel writers mean by `.uni`, kept visible by the warning; an
open corner. -/
def bra : Form := do
  if (← flag "uni") then
    if (← read).guarded then modifyThe DState fun st => { st with warned.guardedUni := st.warned.guardedUni + 1 }
    else modifyThe DState fun st => { st with warned.uni := st.warned.uni + 1 }
  pure (.bra (← label))

def exit : Form := pure (.ins [.exit])

def brx : Form := do
  need "idx" [("idx", ())]
  refuseQ (· == "uni") "brx.idx.uni (S:26387)"
  let .word s ← next | throw "an index register expected"
  let (i, _) ← regNamed (· == .bits 32) s
  pure (.brx i (← label))

/-- `setmaxnreg.{inc,dec}.sync.aligned.u32 n` (S:46421–46517): `Instr.setmaxnreg`, a meeting of its warp and a round of
its warpgroup, which must execute one instruction in every warp, synchronized between successive ones (S:46453–46457). A
count `n` outside [24, 256] or not a multiple of 8 is refused by name (`SURFACE.md`, Refusals by name; S:46459–46460).

Departure from PTX (choice, looser): D-SMR. The count `n` is not read. So a `.dec` above or an `.inc` below the warp's
register count, which PTX leaves undefined (S:46469–46476), is not checked, and an `.inc` never waits on the CTA's
register pool (S:46448–46449) unless no release can serve it, which is refused (`registerPool`). Nor is a guard
compared: a warp whose guard is false joins no round, so its warpgroup's round stays open (`Exec.Leak`), unless the warp
joins it later at the same line. There PTX's behavior is undefined unless every thread evaluates the condition
identically (S:46482–46484), an open corner of D-WARP (`MeetOk`). PTX: S:46448–46449, S:46469–46476, S:46482–46484.
Basis: simplicity (no register count per warp, no pool, no guard compared). The rest of S:46453–46457 is checked
(`Instr.setmaxnreg`): PTX calls those programs undefined, so they are bad, though no machine showed harm. On B300 and
H200, a `.dec` waits only for its own warp (T099), decreases at four sites of one warpgroup credit the pool as one
common site does (T171, T203), and a warpgroup's two successive decreases with no synchronization between them completed
with no fault or hang (T532). An `.inc` short of registers does wait on the machines (T594, T1106), which the model does
not show. -/
def setmaxnreg : Form := do
  need "direction" [("inc", ()), ("dec", ())]
  syncAligned
  need "type" [("u32", ())]
  let some n ← natLit? (← next) | throw "a constant expected"
  if n < 24 || n > 256 || n % 8 != 0 then
    refuse "a setmaxnreg count outside [24, 256] or not a multiple of 8 (S:46459-46460)"
  pure (.ins [.setmaxnreg])

/-- **The CTA's register pool.** "A pool of available registers is maintained per-CTA": the releases of the CTA's warps
fill it, and an `.inc` "blocks the execution until enough registers are available" (S:46443–46449). A CTA of `b` threads
launched at `.maxnreg r` (S:46462–46465) holds `b·r` registers; the compiled count may be lower (S:49010–49012), which
only leaves less to release. An `.inc n` asks `n` registers for each of the `w` threads of its warpgroup (`wgThreads`,
or `b` if fewer), while every other thread keeps at least `m`, the least of `r` and the counts the program's
`setmaxnreg`s name. Where `w·n + (b − w)·m > b·r`, no release can serve it and its warpgroup waits forever, so the
program is refused by name (`SURFACE.md`, Refusals by name). `b` is a litmus launch's block size, or the most threads a
kernel's `.reqntid` or `.maxntid` admits (S:49041–49049; the caller gives it), so a kernel is refused only where every
launch it admits would wait. Without `.maxnreg`, or for a kernel with neither directive, nothing is checked (D-SMR).
Basis: the B300 hung on such a program (T169), and credits a warp's release only to the warps of its own class modulo 4,
one in each warpgroup (T506), which gives the same bound.
Tests: `litmus/collectives/setmaxnreg-role-local-dec-40-serves-sibling-inc-216` (allowed) sits on the bound. -/
def registerPool (dirs : List PTX.EntryDir) (b : Option Nat) (ss : List Stmt) : Except String Unit := do
  let (some r, some b) := (dirs.findSome? (fun | .maxnreg r => some r | _ => none), b) | pure ()
  let ns := ss.filterMap fun s => if s.op.head? == some "setmaxnreg" then
    (s.opds.head?.bind rawLit?).map ((s.op.contains "inc", ·.toNat)) else none
  let m := ns.foldl (fun m x => min m x.2) r
  if ns.any fun (inc, n) => inc && min b wgThreads * n + (b - min b wgThreads) * m > b * r then
    throw "refused: a setmaxnreg.inc no release in its CTA's pool can serve (S:46443-46449)"
/-- `griddepcontrol.{launch_dependents,wait}` (S:28635–28647) reads as no line. It acts only on other grids, the
dependents the runtime launches and the prerequisite grids it waits for, and a program is one grid (the premise at
`scopes`). A guarded one is refused (`readStmt`). -/
def griddep : Form := do
  need "action" [("launch_dependents", ()), ("wait", ())]
  pure (.ins [])

/-- `trap` (S:46395–46420): `Instr.trap`. `brkpt` (S:46281–46299), which "Suspends execution" (S:46291), is read as
`trap`: PTX gives the thread no next step (a debugger may resume it, as one may a failed `assert`, CUDA C++ Programming
Guide 12.6, §7.32, outside the program), and a `trap` has none. A run reaching either is undefined (`Instr.trap`), and
the model certifies nothing past it. -/
def trap : Form := pure (.ins [.trap])

/-- `call{.uni} (r), f, (a, …)`, `call{.uni} f, (a, …)` and `call{.uni} f` (S:26441–26444) to a CUDA runtime function:
the lines `runtime` gives it (D-RT). Its return parameter and arguments are each a call's argument (`Bind.arg`), which
no line reads or writes. A call of any other callee, an indirect call's register among them (S:26446–26454), or with a
register or another variable in either list (S:26466–26467), is refused by name (`SURFACE.md`, Refusals by name). A
literal there, or an undeclared name, is not covered. `.uni` promises one guard value and one target across the warp
(S:26460–26462). A direct call's target is one, and a guarded call that reads as `trap` traps wherever a lane's guard
holds, a fault however ptxas reads the promise; a guarded call that reads as no line is refused (`readStmt`). -/
def call : Form := do
  let _ ← flag "uni"
  let params : Opd → R Unit := fun o => do
    let .paren xs := o | throw "a parameter list expected"
    for x in xs do
      let .word s := x | refuse "a call's operand other than a call's argument (S:26466-26467)"
      match (← read).name s with
      | some .arg => pure ()
      | some _ => refuse s!"{s}, a call's operand other than a call's argument (S:26466-26467)"
      | none => throw s!"{s}: no variable or register (a literal call operand not covered)"
  let f ← match ← next with
    | o@(.paren _) => do params o; next
    | o => pure o
  let .word f := f | throw "a callee expected"
  let some is := runtime.lookup f | refuse s!"a call of {f}, not a CUDA runtime function (S:26436-26459; D-RT)"
  if let some o ← next? then params o
  pure (.ins is)

/-- `tensormap.replace`, `tensormap.cp_fenceproxy` and `fence.proxy.tensormap::generic` (S:23116, S:26995, S:30249),
which edit tensor maps: refused by name. -/
def tensormap : Form := refuse "tensormap / fence.proxy.tensormap::generic (S:23116, S:26995, S:30249)"

/-- A `tcgen05` instruction (S:41435–45160) without the subfeatures the model does not take: refused by name. -/
def tc (f : Form) : Form := do
  refuseQ (fun q => ["ws", "sp", "block_scale", "exclusive", "b8x16", "red", "spcompress"].contains q ||
      q.startsWith "collector::" || q.startsWith "sync_restrict::" || q.startsWith "multicast::cluster::")
    "tcgen05 unmodeled subfeature (S:41435)"
  f

/-! ## The table -/

/-- Every instruction name the reader reads, with its entry, by subject. -/
def table : List (String × Form) :=
  -- register computations (`Compute.lean`)
  [("add", addSub .add .add), ("sub", addSub .sub .sub), ("mul", mul), ("mad", mad), ("dp4a", dp4a), ("div", divRem false), ("rem", divRem true),
   ("neg", negAbs true), ("abs", negAbs false), ("min", minMax false), ("max", minMax true), ("fma", fma)] ++
  ([("rcp", Float.Fn.rcp), ("sqrt", .sqrt), ("rsqrt", .rsqrt), ("ex2", .ex2), ("lg2", .lg2), ("tanh", .tanh)].map
    fun (name, g) => (name, approxUn name g)) ++
  [("sin", havocUn), ("cos", havocUn), ("copysign", copysign),
   ("and", logic .and 2), ("or", logic .or 2), ("xor", logic .xor 2), ("not", logic .not 1),
   ("shl", shift false), ("shr", shift true), ("selp", selp), ("setp", setp), ("set", set),
   ("lop3", lop3), ("shf", shf), ("prmt", prmt), ("bfe", bfe), ("bfi", bfi),
   ("brev", bitUn .brev false), ("popc", bitUn .popc true), ("clz", bitUn .clz true), ("bfind", bfind),
   ("mov", mov), ("cvt", cvt), ("cvta", cvta), ("isspacep", isspacep),
   -- memory, ordering and warp collectives (`Memory.lean`)
   ("ld", ld), ("st", st), ("atom", atom), ("red", red),
   -- `membar.proxy` is a synonym for `fence.proxy` (S:27108)
   ("fence", fence), ("fence.proxy", fenceProxy), ("membar", membar), ("membar.proxy", fenceProxy),
   ("bar", barrier true), ("barrier", barrier false), ("bar.warp.sync", barWarp),
   ("barrier.cluster.arrive", cluArrive), ("barrier.cluster.wait", cluWait),
   ("mbarrier.init", mbInit), ("mbarrier.inval", mbInval), ("mbarrier.expect_tx", mbTx true),
   ("mbarrier.complete_tx", mbTx false), ("mbarrier.arrive", mbArrive),
   ("mbarrier.test_wait", mbWait false), ("mbarrier.try_wait", mbWait true),
   ("shfl", shfl), ("vote", vote), ("elect", elect), ("redux", redux), ("activemask", activemask), ("mapa", mapa),
   -- asynchronous copies, Tensor Memory, matrices (`Async.lean`)
   ("cp.async.bulk", cpBulk), ("cp.async.bulk.tensor", cpTensor), ("cp.async.bulk.commit_group", groupCommit true),
   ("cp.async.bulk.wait_group", groupWait true), ("cp.async", cpAsync), ("cp.async.commit_group", groupCommit false),
   ("cp.async.wait_group", groupWait false), ("cp.async.wait_all", asyncWaitAll), ("cp.async.mbarrier.arrive", asyncArrive),
   ("cp.reduce.async.bulk", cpReduce), ("prefetch", prefetchMap),
   ("tcgen05.mma", tc tcMma), ("tcgen05.commit", tc tcCommit),
   ("tcgen05.alloc", tc tcAlloc), ("tcgen05.dealloc", tc tcDealloc), ("tcgen05.relinquish_alloc_permit", tc tcRelinquish),
   ("tcgen05.ld", tc (tcLdSt true)), ("tcgen05.st", tc (tcLdSt false)), ("tcgen05.wait::ld", tc (tcWait false)),
   ("tcgen05.wait::st", tc (tcWait true)), ("tcgen05.fence::before_thread_sync", tc (tcFence .tcBefore)),
   ("tcgen05.fence::after_thread_sync", tc (tcFence .tcAfter)), ("tcgen05.cp", tc tcCp),
   ("clusterlaunchcontrol.try_cancel", clcTry), ("clusterlaunchcontrol.query_cancel", clcQuery),
   ("mma.sync", mmaSync), ("ldmatrix", ldst true), ("stmatrix", ldst false),
   -- control (here)
   ("bra", bra), ("brx", brx), ("ret", exit), ("exit", exit), ("trap", trap), ("brkpt", trap), ("call", call),
   ("setmaxnreg", setmaxnreg), ("griddepcontrol", griddep),
   ("tensormap", tensormap), ("fence.proxy.tensormap::generic", tensormap),
   -- refused by name
   ("ret.uni", refuse "ret.uni (S:26545-26553)"),
   ("tcgen05.shift", refuse "tcgen05.shift (S:42323-42329)"),
   ("nanosleep", refuse "nanosleep (S:46307)"),
   ("match", refuse "match.sync (S:28441)"), ("mma.sp", refuse "sparse mma.sp (S:36069-36482)"),
   ("mma.sp::ordered_metadata", refuse "sparse mma.sp (S:36069-36482)"),
   ("wmma", refuse "wmma warp-level matrix operations (S:31288-32324)"),
   ("wgmma", refuse "wgmma warpgroup-level matrix multiply-accumulate (S:36483-38598)"),
   ("movmatrix", refuse "movmatrix.sync.aligned (S:35280-35338)")]

end Lachesis.Front

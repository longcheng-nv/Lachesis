import Model.Event
import Front.Layout

/-!
# The decoded program: threads, addresses and the launch

This module defines what the thread step (`Step.lean`) runs on, as the front end reads a kernel or a litmus file into it
(`Prog.lean`): each thread's code with its launch (`Env`), and the program's bytes with their initial contents. A
thread's launch fixes its index in its CTA (`x` fastest), the location each address reaches, and the words of its CTA's
barriers (`Env.bar`, one per id) and of its warp's meetings. The thread numbers its meetings (`TState.meets`) and its
cluster barrier's rounds (`TState.clu`) itself, at run time.

* **Registers** are numbered over the program in order of first appearance, one namespace for every kind (`regOf`); a
  sink `_` destination is a fresh register of its own (`freshReg`). The launched special registers the code uses come
  first, in order of use. The launch gives each thread their values at entry (S:46520–46522, S:46601–46607; `sregOf`,
  `threadEnv`), so a line two threads reach reads each thread's own values.
* **Variables** lie where `Vars.of` places them, under the premise D-LAY: the `.shared` variables an instruction names
  from 0x400, as ptxas lays them out (T1010, T1011), and each parameter, `.local` variable and global in a slot of
  `2^18` bytes. **Open:** an address carried `2^18` or more past a global, parameter or `.local` variable, by register
  arithmetic or a bulk copy's size, names the next variable, where PTX names none; no litmus test or decided program
  shows it.
* **Addresses.** An address names a byte of a variable only for an access whose alignment the variable's declared
  alignment and the offset guarantee (S:4262–4270, S:5605–5614; `Vars.locate`). A shared variable's byte is the thread's
  CTA's, and a `.local` one's the executing thread's. A variable operand is its address (`varAt`), and a register
  address `[r+k]` is the sum at the register's width, `k` a signed 32-bit displacement (S:5588–5595; `Src.disp`,
  `memOf`). A shared address is not truncated to 32 bits (S:5616–5618, S:5626–5627).
* **Generic addresses** (`Vars.locateIn`, D-BASE). The cluster's shared window and the `.local` window name their bytes,
  the executing thread's in `.local` (S:2840–2842, S:3066–3069, S:5653–5661; T966, T982); the `.param` window names none
  (D-PWIN); any other generic address is global (S:5655–5657).
* **A `try_cancel` response's fields** (`clcAnswer`).
-/

namespace Lachesis.Front

/-! ## Locations, threads, programs -/

/-- A thread's registers, numbered from 0 with no bound: "The number of registers is limited, and will vary from
platform to platform. When the limit is exceeded, register variables will be spilled to memory, causing changes in
performance" (S:2981–2983), so a limit changes no meaning. -/
abbrev Reg := Nat

/-- The program's locations. -/
inductive Loc
  /-- Byte `b` of variable `var`: a `.local` variable's instance in thread `(cta, tid)` (`some (cta, some tid)`),
  a `.shared` one's in CTA `cta` (`some (cta, none)`), a `.global` or `.param` one's `none` (Table 7, S:2905–2924). -/
  | byte (var : String) (place : Option (Nat × Option Nat)) (b : Nat)
  /-- The word of the CTA's barrier `b`. -/
  | bar (cta : Nat) (b : Fin 16)
  /-- Round `m` (from 0) of cluster `clu`'s barrier. -/
  | cround (clu : Nat) (m : Nat)
  /-- The warp's instance of a lane's `n`-th meeting (from 0, `Env.meet`). -/
  | meet (cta warp n : Nat)
  /-- The CTA's Tensor Memory allocator. -/
  | alloc (cta : Nat)
  /-- The word of the CTA's warpgroup `g`'s `setmaxnreg` rounds (`Env.wg`). -/
  | wg (cta g : Nat)
  /-- The CTA's Tensor Memory cell of lane `lane` and column `col` (32 bits, S:38617–38641). -/
  | cell (cta lane col : Nat)
  /-- The word in the even CTA `cta`'s shared memory through which its pair's paired allocations hand their base over
  (`Pair.hand`). -/
  | hand (cta : Nat)
  /-- Byte `b` of global allocation `k` in the host's launch premise (`KLaunch.allocLoc`). -/
  | heap (k b : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Coordinates of `i` in the front end's x-fastest order (`linearIndex`), the CTA's thread order in S:36520–36525. -/
def pos (e : Nat × Nat × Nat) (i : Nat) : Nat × Nat × Nat :=
  (i % e.1, i / e.1 % e.2.1, i / (e.1 * e.2.1))

/-- The front end's x-fastest index of coordinates in an extent (`pos`, S:36520–36525 for CTA thread order). -/
@[simp] def linearIndex (e : Nat × Nat × Nat) (p : Nat × Nat × Nat) : Nat :=
  p.1 + e.1 * (p.2.1 + e.2.1 * p.2.2)

/-- **A launch's clusters**: blocks of `shape` CTAs in `x`, `y` and `z` tiling a grid of `grid` CTAs ("each grid of
clusters has a 1D, 2D, or 3D shape", S:1690–1698; `PTX.checkLaunchDirectives` checks the tiling). A CTA is numbered by
its place in the grid, `x` fastest (`pos`). Its cluster is the block holding it: the block's coordinates are the
quotients of the CTA's own by the shape (`id`, `%clusterid`), and the CTA's coordinates in the block are the remainders
(`place`, `%cluster_ctaid`, S:47137–47146). Its rank is the index of those coordinates, `x` fastest (`rank`,
`%cluster_ctarank`). PTX gives no formula for the rank (S:47207–47218); the machines give `x + y·nx + z·nx·ny` in 14
shapes, 2-D and 3-D ones included (T941), and rank 2 to CTA (0, 1) of a 2×2 cluster (T397). The inverse, the CTA of each
rank in a CTA's cluster (`cta`), is read by `mapa`'s ranks, the `.shared::cluster` window and the pair. A cluster is
named by its first CTA (`clu`). Clusters along `x` have the shape `(n, 1, 1)`. -/
structure Clusters where
  grid : Nat × Nat × Nat
  shape : Nat × Nat × Nat

/-- CTA `c`'s cluster's coordinates in the grid of clusters (`%clusterid`, S:47055–47065): the CTA's coordinates divided
by the shape's. -/
def Clusters.id (K : Clusters) (c : Nat) : Nat × Nat × Nat :=
  let (x, y, z) := pos K.grid c
  (x / K.shape.1, y / K.shape.2.1, z / K.shape.2.2)

/-- CTA `c`'s coordinates in its cluster (`%cluster_ctaid`, S:47137–47146): the remainders of its coordinates by the
shape's. -/
def Clusters.place (K : Clusters) (c : Nat) : Nat × Nat × Nat :=
  let (x, y, z) := pos K.grid c
  (x % K.shape.1, y % K.shape.2.1, z % K.shape.2.2)

/-- CTA `c`'s rank in its cluster (`%cluster_ctarank`): its coordinates there, `x` fastest (T941). -/
def Clusters.rank (K : Clusters) (c : Nat) : Nat := linearIndex K.shape (K.place c)

/-- The CTA of rank `r` in CTA `c`'s cluster, `rank`'s inverse for `r` below the cluster's size: the block's corner,
its coordinates (`id`) times the shape, plus `r`'s coordinates in the shape. -/
def Clusters.cta (K : Clusters) (c r : Nat) : Nat :=
  let (i, j, k) := K.id c
  let (a, b, d) := pos K.shape r
  linearIndex K.grid (i * K.shape.1 + a, j * K.shape.2.1 + b, k * K.shape.2.2 + d)

/-- CTA `c`'s cluster, named by its first CTA, of rank 0, as a `try_cancel` response names the cluster it cancels
(S:30342–30343, `clcAnswer`). It is `KLaunch.prog`'s `clu`. -/
def Clusters.clu (K : Clusters) (c : Nat) : Nat := K.cta c 0

/-- The CTA paired with CTA `c` (ranks differing in the last bit, S:41076–41077), none past the cluster. In a 2×2
cluster the pairs are its rows: ranks 0 and 1, CTAs `(0, 0)` and `(1, 0)`; ranks 2 and 3, `(0, 1)` and `(1, 1)`. -/
def peerCta (K : Clusters) (c : Nat) : Option Nat :=
  if K.rank c ^^^ 1 < PTX.vol K.shape then some (K.cta c (K.rank c ^^^ 1)) else none

/-- CTA `c`'s pair (`Env.pair`, S:41076–41095: the CTAs whose ranks differ in the last bit): a cell's or the
allocator's place in the peer CTA (`peerCta`), and the even CTA's hand-over byte. -/
def pairOf (K : Clusters) (c : Nat) : Pair Loc :=
  { peer := fun | .cell c l k => (peerCta K c).map (.cell · l k) | .alloc c => (peerCta K c).map .alloc | _ => none,
    hand := .hand (K.cta c (K.rank c - K.rank c % 2)) }

/-- A location's home CTA, the CTA of its initial value (`Prog.home`): for a CTA's own location, that CTA (for a
`.local` byte, its thread's CTA); for a cluster barrier's round, its cluster's name (`Clusters.clu`); and for a global,
parameter or host-allocation byte, CTA 0. The last is a choice: no CTA holds such a byte, and `Race` judges no initial
value. -/
def Loc.home : Loc → Nat
  | .byte _ (some (c, _)) _ | .bar c _ | .meet c .. | .alloc c | .wg c _ | .cell c .. | .hand c | .cround c _ => c
  | .byte _ none _ | .heap .. => 0

/-- A location's initial value (S:6873–6876):
* a global or parameter byte, `byte`: its variable's initializer (`Var.initByte`), or what a launch gives it, for a
  parameter its argument;
* a shared or `.local` byte, leftover contents (S:2915, S:4177–4179);
* a host byte, its allocation's contents (`KLaunch.init`);
* a Tensor Memory cell, unheld, since no allocation holds it (`Val.unheld`, S:38652–38656);
* a cluster barrier's round or a warp instance's word, no arrivals; a CTA barrier's word, its first phase with no
  arrival;
* an allocator, holding no allocation (`TmemState.init`); a warpgroup's `setmaxnreg` word, no round open; a pair's
  hand-over word, empty (0). -/
def Loc.init (byte : String → Nat → Val) (heap : Nat → Nat → Val) : Loc → Val
  | .byte v none b => byte v b
  | .byte _ (some _) _ => .leftover
  | .heap k b => heap k b
  | .cell .. => .unheld
  | .cround .. | .meet .. => .arrived 0
  | .bar .. => .bar ⟨0, 0, 0⟩
  | .alloc _ => .tmem TmemState.init
  | .wg .. => .wg 0 0
  | .hand _ => .num 0

/-- A decoded thread: its CTA and its launch, which holds its index in its CTA (`Env.tid`). -/
structure Thr where
  cta : Nat
  env : Env Reg Loc

/-- A decoded program. -/
structure Decoded where
  /-- The threads, in file order. -/
  threads : List Thr
  /-- Every byte of the program's variables, with its initial value: `some n` for a global's or parameter's byte, its
  initializer's or else 0; `none`, leftover contents, for a shared or `.local` byte (S:2915, S:4177–4179) and for a
  tensor map's 128 bytes, the host's opaque encoding (S:5522–5526). -/
  bytes : List (Loc × Option Nat)
  /-- The launch's clusters (`LitmusFile.buildLaunch`: the `grid` and `cluster` lines or `.reqnctapercluster`,
  S:49952). -/
  clusters : Clusters
  /-- What a `try_cancel`'s response says (`Prog.answer`): its "16-byte opaque value" (S:30373–30376) read in the B300's
  layout (D75, `clcAnswer`). -/
  answer : Nat → Option (Option Nat)

/-! ## Variables and addresses -/

/-- A declared variable of the `.global`, `.shared`, `.param` or `.local` state space. -/
structure Var where
  name : String
  space : Space
  /-- Its address, a shared variable's in each CTA's window, a parameter's in the `.param` space, a `.local` one's in
  each thread's `.local` space (`Vars.of`). -/
  base : Nat
  size : Nat
  align : Nat
  /-- Its initializer's bytes (globals), in order from its first. -/
  init : List Nat := []
  deriving Repr, Inhabited

/-- A variable's initial byte `b`: its initializer's, or 0 where it gives none (S:4179–4181), taken modulo 256. -/
def Var.initByte (v : Var) (b : Nat) : Nat := v.init.getD b 0 % 256

/-- The program's variables. -/
structure Vars where
  vars : List Var

/-- A variable's slot (`Front.Layout`'s `buildLayout`) as variable `name` at address `base`: its size, alignment and
initializer's bytes. -/
def varOfSlot (name : String) (s : PTX.VarSlot) (base : Nat) : Var :=
  { name, space := s.space, base, size := s.byteSize, align := s.align, init := s.initBytes }

/-- Where the CTA's `.shared` variables begin in its window: after the 1 KiB the B300 and H200 reserve (T1010, T1011).
PTX places no variable; it fixes only alignment (S:4262–4270). Part of the premise D-LAY (`Vars.of`). -/
def sharedBase : Nat := 0x400

/-- How far past a variable's start an address may lie (`varAt`): the size of a global's, parameter's or `.local`
variable's slot, the next variable of its space starting that far on (`Vars.of`), and the extent of the shared bytes the
layout may place, which a matrix descriptor's start address reaches (`(x & 0x3FFFF) >> 4`, S:39967). Part of the premise
D-LAY (`Vars.of`). -/
def slotSize : Nat := 2 ^ 18

/-- The size of the `.param` and `.local` spaces as the layout places them, `2^6` slots, and so of their generic windows
(`genericWindow`). `Vars.of` does not cover parameters and `.local` variables past it. Part of the premise D-LAY
(`Vars.of`). -/
def slotSpace : Nat := 2 ^ 24

/-- Each variable at its address. The `.shared` variables an instruction names lie as the machines lay them out: from
`sharedBase`, in the order and at the alignments ptxas gives them (`Front.Layout`'s `buildLayout`), the same in every
CTA's window. So an access running past a shared variable names the next one's bytes, as on the machines, or nothing
where it runs into the padding before it (`Vars.locate`). A variable's presence or order can push the layout past the
bytes covered (below), and the program is then not covered. With slots of `2^18` bytes (`slotSize`), the `j`th parameter
lies at `2^18·(j + 1)` in `.param`, and the `j`th `.local` variable after the parameters, at `2^18·(|params| + j + 1)`
in `.local`: the two are disjoint, and below the next CTA's shared window (an address used in another space is
undefined, S:5624–5627). The `k`th global lies at `2^32 + 2^18·k`, apart from every other; PTX does not say which
global, parameter or `.local` variable lies next. Not covered: a global, parameter or `.local` variable of `2^18` bytes
or more, whose slot would leave no gap after it, or aligned beyond them; parameters and `.local` variables past `2^24`;
shared bytes past `2^18`, which a matrix descriptor's start address does not reach (`(x & 0x3FFFF) >> 4`, S:39967), and
which exceed a CTA's shared memory (228 KiB on B300); and a shared variable aligned beyond `sharedBase`. The variables'
names, which the `final` lines and the checker's locations use, are distinct (`apart`).

Departure from PTX (premise, both): D-LAY. Each variable sits at a base PTX does not fix: an address is aligned beyond
its declared alignment; a global's, parameter's or `.local` variable's address is never 0; no two addresses alias one
location (S:6841–6843); an access between variables names nothing and has no step (`Prog.Undefined`), where PTX lets any
thread read and write any address of its shared memory (S:3278–3280); an access past a shared variable names the next
one's bytes; and an address carried `2^18` or more past a global, parameter or `.local` variable may name the next one
of its space. A test of an address's alignment or nullness is therefore decided, as is a tile's swizzle phase
(`Tmap.bytes`), and an alias never arises. PTX: S:3278–3280, S:4262–4266, S:5624–5627, S:5654–5662, S:6841–6843. Basis:
the machines' layouts (96 B300 trials; T1010, T1011), and CUDA's allocators, which never return 0 and map each
allocation once. -/
def Vars.of (names : Array String) (layout : PTX.MemLayout) : Except String Vars := do
  let slots := layout.slots.toList
  let name := fun (s : PTX.VarSlot) => names.getD s.varId ""
  let globals := slots.filter (·.space == .global)
  let params := slots.filter (·.space == .param)
  let locals := slots.filter (·.space == .local)
  if let some s := (globals ++ params ++ locals).find? fun s => s.byteSize ≥ slotSize || s.align > slotSize then
    throw s!"not covered: a global, parameter or .local variable of 2^18 bytes or more, or aligned beyond them: {name s}"
  if (params.length + locals.length + 1) * slotSize > slotSpace then
    throw "not covered: parameters and .local variables past 2^24"
  if let some s := slots.find? fun s => s.space == .shared && s.align > sharedBase then
    throw s!"not covered: a shared variable aligned beyond {sharedBase} bytes: {name s}"
  if sharedBase + layout.sharedBytesPerCta > slotSize then throw "not covered: shared bytes past 2^18"
  pure ⟨slots.map fun s => varOfSlot (name s) s (match s.space with
    | .shared => sharedBase + s.offset
    | .param => slotSize * (params.findIdx (name · == name s) + 1)
    | .local => slotSize * (params.length + locals.findIdx (name · == name s) + 1)
    | _ => 2 ^ 32 + slotSize * globals.findIdx (name · == name s))⟩

/-- A location's state space (`Prog.space`): `.local` for a `.local` byte; `.shared` for a shared byte and for a pair's
hand-over word (the even CTA's); `.param` for a byte of a `.param` variable; `.global` for any other byte; `.tmem` for a
Tensor Memory cell; and a resource (`.res`) for the rest, the words of barriers, warp instances and `setmaxnreg` rounds,
and the allocators. -/
def Vars.spaceOf (V : Vars) : Loc → Space
  | .heap .. => .global
  | .byte _ (some (_, some _)) _ => .local
  | .byte _ (some (_, none)) _ => .shared
  | .byte v none _ => if V.vars.any (fun x => x.name == v && x.space == .param) then .param else .global
  | .cell .. => .tmem
  | .hand _ => .shared
  | _ => .res

/-- The byte that address `n` names for thread `(cta, tid)` in state space `sp`, where PTX guarantees `n` aligned to
`al`: byte `n - b` of the variable of that space whose bytes from its base `b` hold `n`, when the variable's declared or
default alignment (S:4262–4270) and the offset are multiples of `al` (S:5605–5614), whatever address the layout gave it.
An address between variables or past the last names nothing (`Vars.of`). `al` states only the alignment: each of an
access's other bytes is named by its own address (`Env.bytes`), so an access reading fewer bytes than it is aligned to
(a `cp.async` with a source size, S:20881–20892) needs only those. -/
def Vars.locate (V : Vars) (cta tid : Nat) (sp : Space) (al n : Nat) : Option Loc :=
  (V.vars.filter (·.space == sp)).findSome? fun v =>
      if v.base ≤ n && n < v.base + v.size && v.align % al == 0 && (n - v.base) % al == 0 then
        some (.byte v.name (match v.space with
          | .local => some (cta, some tid) | .shared => some (cta, none) | _ => none) (n - v.base)) else none

/-- The generic address of the cluster's shared window. Generic addressing maps a window of the `.shared` space, and PTX
gives it no address (S:5652–5661).

Departure from PTX (choice, looser): D-BASE. Each generic window lies at one base for every program and context: the
cluster's shared window at `2^40` (`sharedGeneric`), the kernel `.param` window at `2^42` (`paramGeneric`) and the
thread-relative `.local` window at `2^44` (`localGeneric`). Each lies above the one before and above every global
(`Vars.of`), and each is as long as its space, the shared window `PTX.ctaSharedWindow` bytes for each CTA of the cluster
(`genericWindow`). So `cvta` of a `.shared`, `.param` or `.local` address adds its window's base, and a program that
reads a converted address's value, or asks `isspacep` of an address, rests on these bases. The model answers `isspacep`
by these windows and their lengths: `.shared::cta` gives 1 for any address in the executing CTA's part, where PTX gives
1 "only if the address is of a variable declared in the executing CTA" (S:19492–19493). PTX: S:5652–5661, S:3101–3104
(each window has a base; PTX gives none), S:19492–19493. Basis: the B300's bases are multiples of `2^32`, `2^7` and
`2^24` that move between contexts (T1145), and these bases are such multiples; the kernels convert their own addresses
back (`cvta`). -/
def sharedGeneric : Nat := 2 ^ 40

/-- The generic address of the kernel `.param` window, which PTX does not give (S:5652–5661). `cvta.param` puts a
parameter's address there (`cvta`), and the launch its tensor maps (`tmapOf`); an address there names no byte (D-PWIN,
`Vars.locateIn`). It is one base for every program and context, above `sharedGeneric` and every global (D-BASE, at
`sharedGeneric`). -/
def paramGeneric : Nat := 2 ^ 42

/-- The generic address of the thread-relative `.local` window. Generic addressing maps a window of `.local` memory, and
PTX gives it no address (S:2840–2842, S:5653–5661). It is one base for every program and context, above `paramGeneric`,
`sharedGeneric` and every global (D-BASE, at `sharedGeneric`). -/
def localGeneric : Nat := 2 ^ 44

/-- The generic window of state space `s` for `n` CTAs: its base and its size. "Each window is defined by a window base
and a window size that is equal to the size of the corresponding state space" (S:5652–5661; D-BASE, at `sharedGeneric`):
`PTX.ctaSharedWindow` bytes for each CTA for the shared window, and `slotSpace` for the `.param` and `.local` windows.
The front end places no other window, `.const`'s included (S:5654–5656); a generic address outside them is a global one
(S:5657–5658). -/
def genericWindow (n : Nat) : Space → Option (Nat × Nat)
  | .shared => some (sharedGeneric, n * PTX.ctaSharedWindow)
  | .param => some (paramGeneric, slotSpace)
  | .local => some (localGeneric, slotSpace)
  | _ => none

/-- The byte an address in window `w` names from thread `(cta, tid)` in clusters `K`:
* a generic address in the cluster's shared window, its `.shared::cluster` address, and in the `.local` window, the
  executing thread's `.local` address (`genericWindow`; S:2842, S:5653–5661; T966, T982); any other generic address,
  its `.global` address;
* a `.global` address, a global's byte;
* a `.shared{::cta}` address in the executing CTA's window, its own byte, and elsewhere nothing (S:3283–3288);
* a `.shared::cluster` address `r·2^24 + a`, address `a` of the CTA of rank `r` (the machines' shared address is 32
  bits, with the rank in bits 24–31, T941);
* a Tensor Memory address, the cell its lane and column name among the CTA's `tmemLanes` lanes and `tmemCols` columns
  (`tmemLane`, `tmemCol`), and elsewhere nothing;
* a `.param` address, its parameter's byte, which no other window names.

Shared addresses are not truncated to 32 bits. PTX says both that "the state space specified by memory instructions must
match the state space of the address operand, otherwise the behavior is undefined" (S:5626–5627) and that an address is
"truncated if the register width exceeds the state space address width for the target architecture" (S:5616–5618). For a
number no shared address can be, the model takes the mismatch rule, the stricter one.

Departure from PTX (choice, stricter): D-PWIN. A `.global` or generic address in the `.param` window names no byte. PTX
says that "the kernel parameter space window is always contained within the global space window", and that a generic
address there "maps to an address in the underlying state space by subtracting the window base" (S:3102–3104,
S:5658–5661). Here a parameter is read by `ld.param` alone, and its window's address (`cvta.param`, `paramGeneric`)
names only the tensor map the launch places there (`Env.tmap`). So no instruction writes a kernel parameter, as none may
(S:2921–2924, S:3112–3115): `st.param` is refused by name (`Memory.lean`'s `st`), and `atom` and `red` on `.param` are
refused. Nor can a store whose address the model's unstated No Thin Air leaves free (D-NTA) justify itself by writing
the pointer it was loaded from (`litmus/operands/param-pointer-stores-justify-each-other`). PTX: S:3102–3104,
S:5658–5661, S:19560–19577. Basis: in the 192 kernel files studied, a register holding a `cvta.param` result, followed
through every instruction, is only the map operand of a `cp.async.bulk.tensor` or `prefetch.tensormap` (348 uses), never
an `ld`'s, `st`'s or `atom`'s address nor a stored value, and every litmus file with a `cvta.param` has a tensor
instruction. It forbids no outcome a machine showed: the machine-run program that reads a parameter through its window,
T1145's generic load, is undefined here. -/
def Vars.locateIn (V : Vars) (K : Clusters) (cta tid : Nat) (w : Win) (k n : Nat) : Option Loc :=
  match w with
  | .generic =>
    let off s := (genericWindow (PTX.vol K.shape) s).bind fun (b, z) =>
      if b ≤ n ∧ n - b < z then some (n - b) else none
    if let some a := off .shared then
      V.locate (K.cta cta (a / PTX.ctaSharedWindow)) tid .shared k (a % PTX.ctaSharedWindow)
    else if let some a := off .local then V.locate cta tid .local k a
    else V.locate cta tid .global k n
  | .sp .shared =>
    if n / PTX.ctaSharedWindow = K.rank cta then V.locate cta tid .shared k (n % PTX.ctaSharedWindow)
    else none
  | .sp .tmem => if tmemLane n < tmemLanes ∧ tmemCol n < tmemCols then some (.cell cta (tmemLane n) (tmemCol n)) else none
  | .sp s => V.locate cta tid s k n
  | .cluster =>
    if n / PTX.ctaSharedWindow < PTX.vol K.shape then
      V.locate (K.cta cta (n / PTX.ctaSharedWindow)) tid .shared k (n % PTX.ctaSharedWindow)
    else none

/-- `Vars.locateIn`'s generic arm with its windows written out. -/
theorem Vars.locateIn_generic (V : Vars) (K : Clusters) (cta tid k n : Nat) :
    V.locateIn K cta tid .generic k n =
      if sharedGeneric ≤ n ∧ n - sharedGeneric < PTX.vol K.shape * PTX.ctaSharedWindow then
        V.locate (K.cta cta ((n - sharedGeneric) / PTX.ctaSharedWindow)) tid .shared k
          ((n - sharedGeneric) % PTX.ctaSharedWindow)
      else if localGeneric ≤ n ∧ n - localGeneric < slotSpace then V.locate cta tid .local k (n - localGeneric)
      else V.locate cta tid .global k n := by
  simp only [Vars.locateIn, genericWindow, Option.bind_some]
  split_ifs <;> rfl

/-- `mapa`'s address: `a`'s offset in the window part of the cluster's CTA of rank `b` (S:20536–20553); none where `a`
is not in the cluster's `.shared::cluster` window (S:20546–20547) or `b` is not a rank of the cluster
(S:20551–20553). -/
def mapaOf (csize a b : Nat) : Option Nat :=
  if a / PTX.ctaSharedWindow < csize ∧ b < csize then some (b * PTX.ctaSharedWindow + a % PTX.ctaSharedWindow) else none

/-- A dimension's component. -/
def coord : PTX.Dim3 → Nat × Nat × Nat → Nat
  | .x, (a, _, _) => a
  | .y, (_, b, _) => b
  | .z, (_, _, c) => c

/-- The fixed special registers' values at a thread's place, in the launch's clusters `K` (S:46520–46522, S:46601–46607,
S:46653–46659, S:46724–46725, S:46815–46823, S:46856–46858, S:47055–47065, S:47137–47146, S:47180–47184, S:47219–47224,
S:47098–47099, S:47253–47254, S:47311–47312, S:47367–47368). PTX gives each cluster a unique identifier within the grid
of clusters, below `%nclusterid` in each dimension, "the number of clusters in each grid dimension" (S:1697–1698,
S:47055–47065, S:47098–47099); `%cluster_nctarank` is "the number of CTAs within a cluster across all dimensions"
(S:47253–47254); and each CTA has a unique identifier within its cluster (S:47137–47146). PTX does not say how a CTA's
place in the grid maps to these. Under the front end's premise that clusters tile the grid (S:1690–1692,
`PTX.checkLaunchDirectives`), the simplest reading takes `%clusterid` as the quotient by the shape (`Clusters.id`),
`%nclusterid` as the grid's quotient by it, `%cluster_ctaid` as the remainder (`Clusters.place`), and `%cluster_ctarank`
as the remainder's index, `x` fastest (`Clusters.rank`, T941). -/
def sregOf (K : Clusters) (block : Nat × Nat × Nat) (c : Nat) (env : Env Reg Loc) : PTX.SReg → Nat :=
  let cta := pos K.grid c
  fun
    | .tid d => coord d (pos block env.tid)
    | .ntid d => coord d block
    | .laneid => env.lane
    | .ctaid d => coord d cta
    | .nctaid d => coord d K.grid
    | .clusterid d => coord d (K.id c)
    | .nclusterid d => coord d K.grid / coord d K.shape
    | .clusterCtaid d => coord d (K.place c)
    | .clusterNctaid d => coord d K.shape
    | .clusterCtarank => K.rank c
    | .clusterNctarank => PTX.vol K.shape
    | .lanemask .le => 2 ^ (env.lane.val + 1) - 1
    | .lanemask .ge => 2 ^ 32 - 2 ^ env.lane.val
    | .lanemask .lt => 2 ^ env.lane.val - 1
    | .lanemask .gt => 2 ^ 32 - 2 ^ (env.lane.val + 1)
    | .lanemask .eq => 2 ^ env.lane.val

/-- The launch a thread sees at its CTA and thread indices, in the launch's clusters `K`. The clusters tile the grid
(`PTX.checkLaunchDirectives` checks it), and the caller supplies the number of the CTA's warps, the cluster's threads
and the mask of the warpgroup's participants (`Prog.Launch`, S:26693–26695, S:26702–26705, S:26910–26917,
S:36520–36525). The CTA's rank fixes its shared window (T941), and its cluster's name its cluster barrier's rounds
(`Clusters`). -/
def threadEnv (K : Clusters) (block : Nat × Nat × Nat) (c t : Nat) (code : List (Guard Reg × Instr Reg)) (entry : Nat)
    (sregs : List PTX.SReg) (locate : Win → Nat → Nat → Option Loc) (arch : Nat) (maps : List (Nat × Tmap))
    (paired : Bool) (warps cluSize wgLanes : Nat) : Env Reg Loc :=
  let env : Env Reg Loc :=
    { code, entry, tid := t, window := K.rank c * PTX.ctaSharedWindow, locate, mapa := mapaOf (PTX.vol K.shape),
      ctaSize := 32 * warps, cluSize, wgLanes, bar := .bar c, round := .cround (K.clu c),
      meet := .meet c (t / 32), arch, alloc := some (.alloc c), tmap := fun n => maps.lookup n,
      wg := some (.wg c (t / wgThreads)), pair := if paired then some (pairOf K c) else none }
  { env with initial := fun r => sregs[r]?.map (sregOf K block c env) }

/-- The special registers a launch fixes for each thread, which `sregOf` gives: "predefined, read-only" registers
"initialized with" the thread's place and the launch's shape (S:46588–47410). They are `%tid`, `%ntid`, `%ctaid`,
`%nctaid` (each `.x`, `.y`, `.z`), `%laneid`, `%clusterid`, `%nclusterid` (each `.x`, `.y`, `.z`), `%cluster_ctaid`,
`%cluster_nctaid` (each `.x`, `.y`, `.z`), `%cluster_ctarank`, `%cluster_nctarank`, and `%lanemask_{le,ge,lt,gt,eq}`. -/
def launched : List PTX.SReg :=
  [.tid .x, .tid .y, .tid .z, .ntid .x, .ntid .y, .ntid .z, .ctaid .x, .ctaid .y, .ctaid .z,
   .nctaid .x, .nctaid .y, .nctaid .z, .clusterid .x, .clusterid .y, .clusterid .z,
   .nclusterid .x, .nclusterid .y, .nclusterid .z, .laneid, .clusterCtaid .x, .clusterCtaid .y, .clusterCtaid .z,
   .clusterNctaid .x, .clusterNctaid .y, .clusterNctaid .z, .clusterCtarank, .clusterNctarank, .lanemask .le,
   .lanemask .ge, .lanemask .lt, .lanemask .gt, .lanemask .eq]

/-! ## Reading a program -/

/-- What a decode reads with a warning, counted for the tools to print (`Runner.warnings`) and carried by the decode
(`KDecoded.warned`, `LitmusRead.warned`): the floating-point `add`, `sub` and `mul` without a rounding modifier, each
read as its `.rn` form computed alone (D-UNF, `Compute.lean`'s `fltBin`); the unguarded `bra.uni`s, each read exactly as
`bra`; and the guarded ones, each read as the guarded `bra` under D-UNI's premise (`Table.lean`'s `bra`). -/
structure Warned where
  unfused : Nat := 0
  uni : Nat := 0
  guardedUni : Nat := 0

/-- The reader's state: the program's registers in order of first appearance, each a declared register's id or a fresh
register (`none`: a sink's, an open update's); and what it read with a warning (`Warned`). -/
structure DState where
  regs : List (Option Nat) := []
  warned : Warned := {}

abbrev DM := StateT DState (Except String)

/-- A register by its id: its number, a new one at its first appearance. -/
def regOf (id : Nat) : DM Reg := do
  let rs := (← get).regs
  let k := (rs.idxOf? (some id)).getD rs.length
  if k == rs.length then modify fun st => { st with regs := rs ++ [some id] }
  pure k

/-- A fresh register: a sink `_` destination's, an open update's. -/
def freshReg : DM Reg := do
  let rs := (← get).regs
  modify fun st => { st with regs := rs ++ [none] }
  pure rs.length

/-- The environment a decode-time check steps in: no code and no launch, so a step reads only the operands given it. -/
def noLaunch : Env Reg Unit :=
  { code := [], tid := 0, locate := fun _ _ _ => none, ctaSize := 0, cluSize := 0,
    bar := fun _ => (), round := fun _ => (), meet := fun _ => () }

/-! ## Cluster launch control -/

/-- **`try_cancel`'s response**, PTX's "16-byte opaque value" (S:30373–30376), in the B300's layout (D75; T202, T1078,
T1202): each field's position and length. The cancelled cluster's first CTA has its `x` coordinate in bits 0–31, `y` in
bits 32–47 and `z` in bits 48–63; bit 64 says whether the request succeeded (`clcSuccess`); every other bit is open.
Read by `clcAnswer` and by `query_cancel` (`Async.lean`'s `clcQuery`). -/
def clcField : PTX.Dim3 → Nat × Nat
  | .x => (0, 32)
  | .y => (32, 16)
  | .z => (48, 16)

/-- The response's success bit (`clcField`'s layout). -/
def clcSuccess : Nat := 64

/-- **What response `r` says** (`Prog.answer`) in the launch's clusters `K`: none where it is no 16-byte value
(S:30373–30376); a failure where its success bit is clear, whatever its other bits; and otherwise the cancelled cluster,
whose first CTA it names (S:30342–30343): the CTA at its coordinates, where that CTA names its cluster (`Clusters.clu`),
and none where it names no cluster's first CTA in the grid. -/
def clcAnswer (K : Clusters) (r : Nat) : Option (Option Nat) :=
  let get := fun d => bits r (clcField d).1 (clcField d).2
  let (x, y, z) := (get .x, get .y, get .z)
  let c := linearIndex K.grid (x, y, z)
  if 2 ^ 128 ≤ r then none else if !r.testBit clcSuccess then some none
  else if x < K.grid.1 ∧ y < K.grid.2.1 ∧ z < K.grid.2.2 ∧ K.clu c = c then some (some c) else none

/-! ## Decoding a program -/

/-- The variable a name's id names in `names` (a file's variables, in order): the one of its name, which is unique,
since the names are made distinct (`apart`). -/
def Vars.byId (V : Vars) (names : Array String) (id : Nat) : Option Var :=
  names[id]?.bind fun n => V.vars.find? (·.name == n)

/-- A declared tensor map (`PTX.TmapDecl`) where the launch places it: at its `.param` variable's generic address
(`paramGeneric`), over its `.global` variable, with axis 0's stride the element's size. Refused: a tensor outside
`.global` (S:4382–4383, S:22224–22274, S:22305–22306; T1434). Not covered: a `.param` variable smaller than the map's
128 bytes (S:5522–5524); an element type the copy does not move raw (S:4390–4396: `.tf32` is rounded, the sub-byte types
padded); and anything but one size, box and step per axis and a stride per axis past 0. A map that fails `Tmap.Ok` has
no copy (`Tmap.bytes`), nor does one of more than five axes, since a copy gives at most five coordinates (S:4388,
S:22305–22308). -/
def tmapOf (V : Vars) (names : Array String) (d : PTX.TmapDecl) : Except String (Nat × Tmap) := do
  let raw : List PTX.Ty := [.b 32, .b 64, .u 8, .u 16, .u 32, .s 32, .u 64, .s 64, .f Float.f16 1, .f Float.bf16 1,
    .f Float.f32 1, .f Float.f64 1]
  let n := d.dims.length
  if (V.byId names d.tensor).all (·.space != .global) then
    throw "refused: a tensor map over a variable outside .global (S:4382–4383, S:22224–22274, S:22305–22306; T1434)"
  let (some p, some t) := (V.byId names d.varId, V.byId names d.tensor) | throw "not covered: a tensor map's variables"
  if p.space != .param || p.size < 128 || !raw.contains d.ty || d.box.length != n ||
    d.steps.length != n || d.strides.length + 1 != n then
    throw s!"not covered: tensor map {p.name}"
  let e := d.ty.width / 8
  let axes := (((d.dims.zip (e :: d.strides)).zip d.box).zip d.steps).map fun (((n, s), x), q) => ⟨n, s, x, q⟩
  pure (paramGeneric + p.base, { base := t.base, axes, span := d.span, atom := d.atom })

end Lachesis.Front

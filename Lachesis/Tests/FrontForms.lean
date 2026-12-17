import Front.Prog
import Tools.Runner

/-!
# Front-end forms production kernels need

Each form a check reads, decided on kernel texts on both sides: what it reads, compared with the program it means,
and the ill-formed or unsupported neighbours it still does not read.

* **`bra.uni`** (S:26346–26347): the same code as `bra`, guarded or not (D-UNI for a guarded one, T1286), each
  counted for its warning (`Warned.uni`); `brx.idx.uni` and `ret.uni` still refused.
* **Debugging directives** (S:49396, S:49463–49484, S:49544, S:49559, S:49591–49592): valid module-scope
  `.file`, DWARF sections and `.loc` (both forms) leave the code unchanged. A nested `.file` or malformed DWARF line fails.
* **`sin`, `cos`** (S:13149, S:13242) and **`tanh`**'s half-precision forms (S:14423–14425): any value of the type's
  width (`Instr.havoc`); `tanh.approx.f32` (S:13498) a result within PTX's 2^-11 relative error (`Instr.approx .tanh`,
  `Model/Approx.lean`; decided in `Tests/Approx.lean`).
* **`abs`, `neg` on `.f16x2`, `.bf16x2`** (S:14055–14066, S:14122–14133): each half; **`min`, `max` `.relu.s32`**
  (S:10074, S:10127, S:10166, S:10219): the signed result, a negative one 0.
* **Prefetch sizes** (S:17911–17920, S:18151–18156, S:20914–20922): no meaning with `.global`; refused under generic
  addressing and in another space.
* **`.const`** (S:3007–3025): a module's declaration read and laid out nowhere; `ld.const` refused; a word naming one
  not read.
* **Several `.entry`** (S:48474): the named one decoded; with no name, or two of the name given, refused.
* **`tcgen05.mma.cta_group::2`'s disable-output-lane**: still refused; the model has no step for a paired MMA with any
  mask (`Mma.ok`), so no reading in the front end alone gives it a step (`paired_mask_no_step`).
* **`%nclusterid`, `%cluster_nctarank`** (S:47098–47099, S:47253–47254): the clusters in each grid dimension, the CTAs
  of a cluster (`ncluster_sregs`). **A dotted declaration head** (S:3184): `.reg.b64`, `.shared.align 32` the code
  and layout of the spaced head.
-/

open Lachesis Lachesis.PTX Lachesis.Front

namespace Lachesis.PTX.FormProbes

/-- How the front end takes a kernel text, the entry `name` decoded: `read`, `refused` (by name) or `fail`. -/
def verdict (src : String) (name : Option String := none) : String :=
  match decodeKernelText src name with
  | .ok _ => "read"
  | .error m => if m.startsWith "refused" then "refused" else "fail"

/-- A kernel's code as the front end decodes it, or its message. -/
def kcode (src : String) (name : Option String := none) : String := match decodeKernelText src name with
  | .ok d => reprStr d.body
  | .error e => e

/-- A kernel's instructions, none where it is not read (the code ends with the exit `codeOf` appends). -/
def kins (src : String) : List (Instr Reg) := match decodeKernelText src with
  | .ok d => d.body.map (·.2)
  | .error _ => []

/-- The module header. -/
def head : String := ".version 9.0\n.target sm_100a\n.address_size 64\n"

/-- An entry `k` with registers of each width and a shared tile, running `body`: its code is the parameter load, then
`body`'s, then the exit. -/
def entry (body : String) : String :=
  ".visible .entry k(.param .u64 p)\n{\n" ++
  "  .reg .b64 %rd<8>;\n  .reg .b32 %r<8>;\n  .reg .b16 %h<4>;\n  .reg .f32 %f<4>;\n  .reg .pred %p<4>;\n" ++
  "  .shared .align 32 .u64 tile[4];\n" ++
  "  ld.param.u64 %rd1, [p];\n" ++ body ++ "  ret;\n}\n"

def kern (body : String) : String := head ++ entry body

-- the base is read
#guard verdict (kern "") == "read"

/-! ## `bra.uni` -/

-- unguarded, `bra.uni` is `bra` (the promise of S:26346–26347 holds of every unguarded branch to a label)
#guard verdict (kern "  bra.uni L;\nL:\n") == "read"
#guard kcode (kern "  bra.uni L;\nL:\n") == kcode (kern "  bra L;\nL:\n")
#guard kcode (kern "L:\n  add.u32 %r1, %r1, 1;\n  bra.uni L;\n") == kcode (kern "L:\n  add.u32 %r1, %r1, 1;\n  bra L;\n")
-- guarded, either sense, the guarded `bra` (D-UNI: its guard taken to agree across the warp, as ptxas exploits, T1286)
#guard verdict (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra.uni L;\nL:\n") == "read"
#guard kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra.uni L;\nL:\n") ==
  kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra L;\nL:\n")
#guard kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @!%p1 bra.uni L;\nL:\n") ==
  kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @!%p1 bra L;\nL:\n")
-- a loop closed by a guarded `bra.uni`, T1286's shape: the loop closed by the guarded `bra`
#guard kcode (kern "L:\n  add.u32 %r1, %r1, 1;\n  setp.lt.u32 %p1, %r1, 4;\n  @%p1 bra.uni L;\n") ==
  kcode (kern "L:\n  add.u32 %r1, %r1, 1;\n  setp.lt.u32 %p1, %r1, 4;\n  @%p1 bra L;\n")
-- every `bra.uni` is counted for its warning, the unguarded (exact) and the guarded (D-UNI's premise) apart; `bra` is
-- not; nor is a refused `.uni` form read
#guard (decodeKernelText (kern "  bra.uni L;\nL:\n")).toOption.map (fun d => (d.warned.uni, d.warned.guardedUni)) ==
  some (1, 0)
#guard (decodeKernelText (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra.uni L;\nL:\n")).toOption.map
  (fun d => (d.warned.uni, d.warned.guardedUni)) == some (0, 1)
#guard (decodeKernelText (kern "  setp.eq.u32 %p1, %r1, 0;\n  @!%p1 bra.uni L;\n  @%p1 bra.uni L;\n  bra.uni L;\nL:\n")).toOption.map
  (fun d => (d.warned.uni, d.warned.guardedUni)) == some (1, 2)
#guard (decodeKernelText (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra L;\n  bra L;\nL:\n")).toOption.map
  (fun d => (d.warned.uni, d.warned.guardedUni)) == some (0, 0)
-- the guard is the statement's own: a guarded statement before an unguarded `bra.uni` leaves it unguarded
#guard (decodeKernelText (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 add.u32 %r1, %r1, 1;\n  bra.uni L;\nL:\n")).toOption.map
  (fun d => (d.warned.uni, d.warned.guardedUni)) == some (1, 0)
-- a litmus file's threads are counted together (`LitmusRead.warned`), each `bra.uni` once
#guard (readLitmus "block 2\nthread 0 0\n  bra.uni L;\n  L:\n  ret;\nthread 0 1\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra.uni M;\n  M:\n  ret;").toOption.map
  (fun R => (R.warned.uni, R.warned.guardedUni)) == some (1, 1)
-- the tools' warnings (`Runner.warnings`): one per kind read, after a tab, none where none is; only the guarded one's
-- names a premise
#guard Runner.warnings {} == ""
#guard (Runner.warnings { uni := 2 }).startsWith "\twarning: 2 unguarded bra.uni read as bra, exactly"
#guard ((Runner.warnings { uni := 2 }).splitOn "premise").length == 1
#guard (Runner.warnings { guardedUni := 3 }).startsWith "\twarning: 3 guarded bra.uni read as bra on a premise"
#guard ((Runner.warnings { unfused := 1, uni := 1 }).splitOn "\twarning: ").length == 3
#guard ((Runner.warnings { unfused := 1, uni := 1, guardedUni := 1 }).splitOn "\twarning: ").length == 4
-- the other `.uni` forms stay refused; `.uni` twice, or a qualifier `bra` does not spell, is not read
#guard verdict (kern "  ret.uni;\n") == "refused"
#guard verdict (kern "ts: .branchtargets L;\n  brx.idx.uni %r1, ts;\nL:\n") == "refused"
#guard verdict (kern "  bra.uni.uni L;\nL:\n") == "fail"
#guard verdict (kern "  bra.sync L;\nL:\n") == "fail"

/-! ## Debugging directives -/

/-- A module carrying `.file`, `.loc` and `.section` around `body`. -/
def debugged (body : String) : String :=
  head ++ ".file 1 \"a.cu\"\n.file 2 \"b.cu\", 1339013327, 64118\n" ++
  entry ("  .loc 1 4 0\n" ++ body ++ "  .loc 1 9 3, function_name info_string0, inlined_at 1 21 3\n" ++
    "  .loc 2 15 3, function_name .debug_str+16, inlined_at 1 10 5\n  add.u32 %r2, %r2, 1;\n") ++
  ".section .debug_str\n{\ninfo_string0:\n.b8 95\n.b8 0\n}\n.section .debug_macinfo { }\n" ++
  ".section .debug_info\n{\n.b32 L1-L0\nL0:\n.b8 2, -11, 0x2b\n.b16 -32768, 65535\n.b32 .debug_abbrev\n" ++
  ".b32 info_label1+12\n.b64 0xffffffffffffffff\nL1:\n}\n"

-- the same code as without them
#guard verdict (debugged "  add.u32 %r1, %r1, 1;\n") == "read"
#guard kcode (debugged "  add.u32 %r1, %r1, 1;\n") == kcode (kern "  add.u32 %r1, %r1, 1;\n  add.u32 %r2, %r2, 1;\n")
-- a malformed directive is not read, so it swallows no instruction: `.loc` with two numbers before an instruction, a
-- `function_name` without its `inlined_at`, an unclosed `.section`, `.file` without its name
#guard verdict (kern "  .loc 1 4\n  add.u32 %r1, %r1, 1;\n") == "fail"
#guard verdict (kern "  .loc 1 4 0, function_name f\n  add.u32 %r1, %r1, 1;\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info\n{\n.b8 1\n") == "fail"
-- a statement inside a `.section`'s braces, which hold dwarf-lines only, in a body or the module
#guard verdict (kern "  .section .debug_info { st.global.u32 [%rd1], %r1; }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info\n{\n.b8 1\nret;\n}\n") == "fail"
#guard verdict (head ++ ".file 1\n" ++ entry "") == "fail"
#guard verdict (kern "  .file 1 \"k.cu\"\n") == "fail"
#guard verdict (kern "  .section .debug_info { .b8 1 }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { nonsense }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b8 255, 256 }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b8 0, }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b8 L L: }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b32 .b8 }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b32 .target }\n") == "fail"
#guard verdict (kern "" ++ ".section .target { .b8 1 }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b32 .debug_abbrev\n.b32 .debug_loc+4 }\n") == "read"
#guard verdict (head ++ ".file 1 \"k.cu\", 0, -1\n" ++ entry "") == "fail"
#guard verdict (head ++ ".file 1 \"k.cu\", 1700000000, 4096\n" ++ entry "") == "read"
#guard verdict (kern "  .loc 1 -4 0\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b64 L1 - L0 L0: .b8 - 128, 255 L1: }\n") == "read"
#guard verdict (kern "" ++ ".section .debug_info { L : .b32 L }\n") == "read"
-- a directive PTX does not list among them is not read
#guard verdict (kern "  .loc_intermediate 1 4 0\n") == "fail"

/-! ## `sin`, `cos` and `tanh`'s half-precision forms: any value of the width; `tanh.approx.f32` bounded -/

/-- Whether `body` decodes to the parameter load, one `havoc` of `w` bits reading one register, and the exits. -/
def havocs (body : String) (w : Nat) : Bool :=
  match kins (kern body) with
  | [_, .havoc w' _ [.reg _], .exit, .exit] => w' == w
  | _ => false

#guard havocs "  sin.approx.f32 %f1, %f2;\n" 32 && havocs "  sin.approx.ftz.f32 %f1, %f2;\n" 32
#guard havocs "  cos.approx.f32 %f1, %f2;\n" 32 && havocs "  cos.approx.ftz.f32 %f1, %f2;\n" 32
#guard havocs "  tanh.approx.f16 %h1, %h2;\n" 16 && havocs "  tanh.approx.bf16 %h1, %h2;\n" 16
#guard havocs "  tanh.approx.f16x2 %r1, %r2;\n" 32 && havocs "  tanh.approx.bf16x2 %r1, %r2;\n" 32
-- `tanh.approx.f32` is the bounded `tanh`, read without `.ftz`, its one register read
#guard match kins (kern "  tanh.approx.f32 %f1, %f2;\n") with
  | [_, .approx .tanh false _ [.reg _], .exit, .exit] => true
  | _ => false
-- not read: without `.approx`, at a type the syntax does not spell, `tanh.approx.ftz.f32` (no `.ftz`, S:13498)
#guard verdict (kern "  sin.f32 %f1, %f2;\n") == "fail" && verdict (kern "  sin.approx.f64 %rd1, %rd2;\n") == "fail"
#guard verdict (kern "  cos.approx.f16 %h1, %h2;\n") == "fail" && verdict (kern "  tanh.approx.ftz.f32 %f1, %f2;\n") == "fail"
#guard verdict (kern "  tanh.f32 %f1, %f2;\n") == "fail" && verdict (kern "  tanh.rn.f32 %f1, %f2;\n") == "fail"
#guard verdict (kern "  tanh.approx.f64 %rd1, %rd2;\n") == "fail"
#guard verdict (kern "  tanh.approx.ftz.f16 %h1, %h2;\n") == "fail"

/-! ## Packed `abs`, `neg`; `min`, `max` with `.relu` -/

/-- The value `op d, a` decodes to on the word `x`: its one register computation applied (`AluOp.apply`). -/
def unVal (op : String) (x : Nat) : Option Nat :=
  match kins (kern s!"  {op} %r1, %r2;\n") with
  | [_, .alu o _ [.reg _], .exit, .exit] => some (o.apply [x])
  | _ => none

-- each half: `|−1.0|, |−0|` is `1.0, +0` in `.bf16x2`, `|−2.0|, |1.0|` in `.f16x2`; reading the low half alone would
-- leave the high one (0xBF80)
#guard unVal "abs.bf16x2" 0xBF808000 == some 0x3F800000
#guard unVal "neg.bf16x2" 0x3F800000 == some 0xBF808000
#guard unVal "abs.f16x2" 0xC0003C00 == some 0x40003C00 && unVal "abs.ftz.f16x2" 0xC0003C00 == some 0x40003C00
#guard unVal "neg.f16x2" 0xC0003C00 == some 0x4000BC00
-- `.bf16x2` spells no `.ftz` (S:14125)
#guard verdict (kern "  abs.ftz.bf16x2 %r1, %r2;\n") == "fail" && verdict (kern "  neg.ftz.bf16x2 %r1, %r2;\n") == "fail"

/-- The value `op d, a, b` decodes to on `x`, `y`: the parameter load, a register computation into a fresh register,
then one reading it and an immediate, and the exits. -/
def reluVal (op : String) (x y : Nat) : Option Nat :=
  match kins (kern s!"  {op} %r1, %r2, %r3;\n") with
  | [_, .alu o t [.reg _, .reg _], .alu o' _ [.reg t', .imm k], .exit, .exit] =>
    if t == t' then some (o'.apply [o.apply [x, y], k]) else none
  | _ => none

-- signed, then a negative result 0: `min(−5, 3)` is 0 (an unsigned `min` gives 3), `max(−5, 3)` 3, `max(−5, −3)` 0
#guard reluVal "min.relu.s32" (2 ^ 32 - 5) 3 == some 0 && reluVal "min.relu.s32" 7 3 == some 3
#guard reluVal "max.relu.s32" (2 ^ 32 - 5) 3 == some 3 && reluVal "max.relu.s32" (2 ^ 32 - 5) (2 ^ 32 - 3) == some 0
-- `.relu` only on `.s32` of the types read (S:10074–10078; packed .relu is not read)
#guard verdict (kern "  min.relu.u32 %r1, %r2, %r3;\n") == "fail"
#guard verdict (kern "  max.relu.s64 %rd1, %rd2, %rd3;\n") == "fail"
#guard verdict (kern "  min.relu.s16x2 %r1, %r2, %r3;\n") == "fail"
#guard verdict (kern "  max.relu.f32 %f1, %f2, %f3;\n") == "fail"

/-! ## Prefetch sizes -/

-- a hint with `.global`: the code of the access without it, for `ld`, `ld.global.nc` and `cp.async`
#guard kcode (kern "  ld.global.L2::128B.u32 %r1, [%rd1];\n") == kcode (kern "  ld.global.u32 %r1, [%rd1];\n")
#guard kcode (kern "  ld.global.nc.L2::256B.v2.u32 {%r1, %r2}, [%rd1];\n") ==
  kcode (kern "  ld.global.nc.v2.u32 {%r1, %r2}, [%rd1];\n")
#guard kcode (kern "  ld.relaxed.gpu.global.L2::64B.u32 %r1, [%rd1];\n") == kcode (kern "  ld.relaxed.gpu.global.u32 %r1, [%rd1];\n")
#guard kcode (kern "  cp.async.ca.shared.global.L2::128B [tile], [%rd1], 4;\n") ==
  kcode (kern "  cp.async.ca.shared.global [tile], [%rd1], 4;\n")
-- refused under generic addressing (undefined off .global, S:17916–17918) and in another space
#guard verdict (kern "  ld.L2::128B.u32 %r1, [%rd1];\n") == "refused"
#guard verdict (kern "  ld.shared.L2::64B.u32 %r1, [tile];\n") == "refused"
-- not read: two sizes, a size `ld` does not spell, a size on `st`
#guard verdict (kern "  ld.global.L2::64B.L2::128B.u32 %r1, [%rd1];\n") == "fail"
#guard verdict (kern "  ld.global.L1::32B.u32 %r1, [%rd1];\n") == "fail"
#guard verdict (kern "  st.global.L2::128B.u32 [%rd1], %r1;\n") == "fail"

/-! ## `.const` -/

/-- A module declaring the `.const` table `tbl` before an entry running `body`. -/
def constKern (body : String) : String :=
  head ++ ".const .align 8 .b8 tbl[8] = {0, 0, 0, 0, 239, 57, 250, 254};\n" ++ entry body

-- the declaration read and laid out nowhere: the code and variables of the module without it
#guard verdict (constKern "") == "read"
#guard kcode (constKern "  add.u32 %r1, %r1, 1;\n") == kcode (kern "  add.u32 %r1, %r1, 1;\n")
#guard (match decodeKernelText (constKern ""), decodeKernelText (kern "") with
  | .ok a, .ok b => a.V.vars.map (·.name) == b.V.vars.map (·.name) | _, _ => false)
-- `ld.const` refused by name, by variable or register; a word naming the table not read; a `.const` in a body, and a
-- `.ptr .const` hint, still refused
#guard verdict (constKern "  ld.const.u32 %r1, [tbl];\n") == "refused"
#guard verdict (constKern "  ld.const.u32 %r1, [%rd1];\n") == "refused"
#guard verdict (constKern "  mov.u64 %rd2, tbl;\n") == "fail"
#guard verdict (kern "  .const .b32 c;\n") == "refused"
#guard verdict (head ++ ".visible .entry k(.param .u64 .ptr .const .align 8 p)\n{\n  ret;\n}\n") == "refused"
#guard verdict (head ++ ".global .u32 x;\n.const .u32 y;\n" ++ entry "") == "read"

/-! ## Module variable declarations -/

-- Both readers refuse a repeated name even when the declarations have different linkage, spellings or groups.
#guard
  let duplicate := "not covered: x declared more than once in the module"
  let cases := [
    ([".extern .global .u32 x;", ".visible .global .u32 x = 5;"], duplicate),
    ([".visible .global .u32 x = 5;", ".extern .global .u32 x;"], duplicate),
    ([".global .align 4 .u32 x;", ".global.u32 x;"], duplicate),
    ([".global.u32 x;", ".global .align 4 .u32 x;"], duplicate),
    ([".const .u32 x;", ".global .u32 x;"], duplicate),
    ([".global .u32 x;", ".const .u32 x;"], duplicate),
    ([".global .u32 x, y;", ".global .u32 x = 5;"], duplicate),
    ([".visible .global .u32 x = 5;", ".extern .global .u32 x, y;"], duplicate),
    ([".extern .global .u32 x;"], "not covered: .extern .global x, external linkage"),
    ([".extern .const .u32 x;"], "not covered: .extern .const x, external linkage")]
  cases.all fun (declarations, message) =>
    let kernel := head ++ "\n".intercalate declarations ++ "\n" ++ entry ""
    let litmus := "\n".intercalate (declarations.map ("decl " ++ ·)) ++ "\nthread 0 0\n  ret;\n"
    [(decodeKernelText kernel).map (fun _ => ()), (readLitmus litmus).map (fun _ => ())].all fun
      | .error e => e.startsWith message
      | .ok _ => false

-- Both readers refuse an extern register before its linkage could be discarded.
#guard (kcode (kern "  .extern .reg .b32 %x;\n")).startsWith "not covered: .extern .reg %x"
#guard match readLitmus "local .extern .reg .b32 %x;\nthread 0 0\n  ret;\n" with
  | .error e => e.startsWith "not covered: .extern .reg %x"
  | .ok _ => false

-- A named unsized shared array is laid out, and the kernel launch supplies its byte count.
#guard (decodeKernelText (head ++ ".extern .shared .b32 x[];\n" ++ entry "  mov.u32 %r1, x;\n")).toOption.map
  (fun d => (d.ext, ((d.vars 16).vars.find? (·.name == "x")).map (·.size))) == some (some "x", some 16)
#guard (readLitmus "decl .extern .shared .b32 x[];\nthread 0 0\n  mov.u32 %r1, x;\n  ret;\n").toOption.bind
  (fun d => (d.V.vars.find? (·.name == "x")).map (fun v => (v.space, v.size))) == some (.shared, 0)

/-! ## Several `.entry` -/

/-- CUB's empty kernel beside `k`. -/
def twoEntries (body : String) : String := head ++ ".visible .entry e0()\n{\n  ret;\n}\n" ++ entry body

-- the named entry decoded, its code that of the module holding it alone; with no name, refused; a name no entry has,
-- not read
#guard kcode (twoEntries "  add.u32 %r1, %r1, 1;\n") (some "k") == kcode (kern "  add.u32 %r1, %r1, 1;\n")
#guard verdict (twoEntries "") (some "e0") == "read"
#guard verdict (twoEntries "") == "refused"
#guard verdict (twoEntries "") (some "e1") == "fail"
-- two entries of the name given, refused
#guard verdict (head ++ entry "" ++ entry "") (some "k") == "refused"
-- one entry, named or not, the same code
#guard kcode (kern "  add.u32 %r1, %r1, 1;\n") (some "k") == kcode (kern "  add.u32 %r1, %r1, 1;\n")

/-! ## `tcgen05.mma.cta_group::2`'s disable-output-lane: still refused -/

/-- A paired `.kind::f16` M = 256, N = 16 MMA, its D at Tensor Memory address 0, with the mask `ms`. -/
def pairedMma (ms : List Nat) : Mma :=
  { dtype := 1, atype := 0, btype := 0, transA := false, transB := false, n := 16, m := 256, kind := .f16,
    aTmem := false, d := 0, a := 0, b := 0, accumulate := false, masks := ms }

/-- The model has no step for a paired MMA with any mask, of any words (`Mma.ok`; `Tests/Pair.lean`'s `mma_no_step`, the
eight words): a front end passing the eight words, or one CTA's four, would make the program undefined, so the front
end alone gives the mask no reading, and keeps refusing it. Without a mask a paired MMA steps, and one CTA's M = 128
MMA with its four words. -/
theorem paired_mask_no_step :
    (∀ x : Mma, x.masks ≠ [] → x.ok 2 = false) ∧ (pairedMma []).ok 2 = true ∧
    { pairedMma [0, 0, 0, 0] with m := 128 }.ok 1 = true := by
  refine ⟨fun x h => ?_, by decide, by decide⟩
  cases hm : x.masks with
  | nil => exact absurd hm h
  | cons _ _ => simp [Mma.ok, hm]

#guard verdict (head ++ ".visible .entry k()\n{\n  .reg .b64 %rd<4>;\n  .reg .b32 %r<4>;\n  .reg .pred %p<2>;\n" ++
  "  tcgen05.mma.cta_group::2.kind::f16 [%r0], %rd1, %rd2, %r1, {%r2, %r2, %r2, %r2, %r2, %r2, %r2, %r2}, %p0;\n" ++
  "  ret;\n}\n") == "refused"

/-! ## `%nclusterid`, `%cluster_nctarank`, a dotted declaration head -/

-- read, each its special register
#guard (decodeKernelText (kern "  mov.u32 %r1, %nclusterid.y;\n  mov.u32 %r2, %cluster_nctarank;\n")).toOption.map
  (·.sregs) == some [.nclusterid .y, .clusterNctarank]
-- `%nclusterid` has no `.w`; `%cluster_nctarank` no dimension
#guard verdict (kern "  mov.u32 %r1, %nclusterid.w;\n") == "fail"
#guard verdict (kern "  mov.u32 %r1, %cluster_nctarank.x;\n") == "fail"

/-- In an 8×9×8 grid of 2×3×4 clusters, `%nclusterid` is (4, 3, 2), "the number of clusters in each grid dimension"
(S:47098–47099), and `%cluster_nctarank` 24, "the number of CTAs within a cluster across all dimensions"
(S:47253–47254): the dimensions unequal, so exchanging any two, or reading `%nclusterid` as `%nctaid` or
`%cluster_nctaid`, fails here. -/
theorem ncluster_sregs :
    let env : Env Reg Loc :=
      { code := [], tid := 0, locate := fun _ _ _ => none, ctaSize := 32, cluSize := 24,
        bar := .bar 365, round := .cround 0, meet := .meet 365 0 }
    let vals := sregOf ⟨(8, 9, 8), (2, 3, 4)⟩ (1, 1, 1) 365 env
    [.nclusterid .x, .nclusterid .y, .nclusterid .z, .clusterNctarank].map vals = [4, 3, 2, 24] := by decide

/-- An entry `k` whose declarations have the heads `regs`, `pad` and `tile`, reading the shared variables' addresses. -/
def heads (regs tile : String) : String := head ++ ".visible .entry k(.param .u64 .ptr.global.align 16 p)\n{\n" ++
  s!"  {regs}.b64 %rd<8>;\n  {regs}.b32 %r<8>;\n  .shared .b8 pad[1];\n  {tile} .u64 tile[4];\n" ++
  "  ld.param.u64 %rd1, [p];\n  mov.u64 %rd2, pad;\n  mov.u64 %rd3, tile;\n  ret;\n}\n"

-- dotted heads (S:3184), the same code and layout as the spaced ones, `tile` after `pad` at 32, not 1, so a reading
-- dropping the alignment fails; a dotted word left over still fails
#guard verdict (heads ".reg" ".shared .align 32") == "read"
#guard kcode (heads ".reg" ".shared.align 32") == kcode (heads ".reg " ".shared .align 32")
#guard kcode (heads ".reg " ".shared .align 32") != kcode (heads ".reg " ".shared")
#guard verdict (kern "  .reg.b32.foo %q;\n") == "fail"
#guard verdict (kern "  .reg.b32 .b64 %q;\n") == "fail"

end Lachesis.PTX.FormProbes

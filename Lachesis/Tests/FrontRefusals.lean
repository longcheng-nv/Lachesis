import Front.Prog

/-!
# The front end's refusals by name, decided

A construct PTX gives that the model does not take is refused by name, a message beginning `refused` (`evtchk` marks
such a program by its expectation, `Runner.judgeRefused`); a text the front end does not read for another reason is not
covered (`NOTCOV`). Each rule below is decided on both sides: `k` holds the read side of every rule, and each variant
below changes one line of it to a construct the front end refuses by name. ptxas accepts `k` and every variant but the narrower register, which it rejects
(`/usr/local/cuda-13.3/bin/ptxas -arch=sm_103a f.ptx -o /dev/null`).

A floating-point type in a wider register, which PTX allows for a bit-size register ("Bit-size source registers may be
used with any appropriately-sized instruction type", S:8653-8679), is refused by name and not called ill-formed. A
register narrower than its type is ill-formed (S:8053-8067; ptxas: "Arguments mismatch"). A retry loop polling a signed
load into a wider register is refused by name (its sign-extension is a line after the poll, so the recognized loop's exit
would compare the value before it); one polling a load of its register's width is read as one `Instr.spin`. A
`.branchtargets` range of labels (`L<2>`) is refused by name. A register declared under the name of a special register
the front end reads is refused by name (`Front.Decl.of`): ptxas reads it as the special register until it is written.
A guarded statement that lowers to no instruction (`griddepcontrol.wait`) is refused by name (`Front.readStmt`); unguarded,
it is read.
-/

namespace Lachesis.Tests.FrontRefusals
open Lachesis Lachesis.Front

/-- Whether a reading refuses by name. -/
def byName {α : Type} : Except String α → Bool
  | .error m => m.startsWith "refused"
  | .ok _ => false

/-- The front end's message for a kernel, or `""` where it reads it. -/
def msg (t : String) : String := match decodeKernelText t with
  | .error m => m
  | .ok _ => ""

/-- The front end refuses a kernel by name. -/
def refused (t : String) : Bool := byName (decodeKernelText t)

/-- The read side of every rule below. -/
def k : String := ".version 9.0
.target sm_103a
.address_size 64
.visible .entry k(.param .u64 kp)
{
  .reg .b16 %h<4>;
  .reg .b32 %r<16>;
  .reg .b64 %rd<4>;
  .reg .pred %p<4>;
  .shared .align 16 .b8 s[256];
  ld.param.u64 %rd2, [kp];
  prmt.b32 %r1, %r2, %r3, %r4;
  mad.lo.s32 %r5, %r2, %r3, %r4;
  setp.lt.s32 %p1, %r2, %r3;
  griddepcontrol.wait;
  set.lt.u32.f32 %r6, %r2, %r3;
  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r7}, [s];
  stmatrix.sync.aligned.m8n8.x1.shared.b16 [s], {%r7};
  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3, %r4, %r5}, {%r6, %r7}, {%r8, %r9, %r10, %r11};
  ld.global.u32 %rd1, [%rd2];
LF:
  ld.relaxed.gpu.global.s32 %r13, [%rd2];
  setp.ne.s32 %p3, %r13, -1;
  @%p3 bra LF;
  mov.u32 %r14, 0;
TB: .branchtargets L0, L1;
  brx.idx %r14, TB;
L0:
L1:
  ret;
}
"
#guard msg k == ""
#guard match decodeKernelText k with | .ok d => d.body.any (·.2 matches .spin ..) | .error _ => false

/-- `k` with line `a` replaced by `b`. -/
def v (a b : String) : String := k.replace a b

-- `prmt`'s `.mode` (S:17413-17415).
#guard refused (v "prmt.b32 %r1" "prmt.b32.f4e %r1")
-- `mad.hi`, `mad.hi.sat.s32` (S:9623-9626).
#guard refused (v "mad.lo.s32" "mad.hi.s32")
#guard refused (v "mad.lo.s32" "mad.hi.sat.s32")
-- Single-destination `setp.BoolOp` is supported. Check `setp`'s second destination, `set.BoolOp` (S:15706-15711, S:15569).
#guard msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.s32 %p1, %r2, %r3, %p2;") == ""
#guard refused (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.s32 %p1|%p2, %r2, %r3;")
#guard refused (v "set.lt.u32.f32 %r6, %r2, %r3;" "set.lt.and.u32.f32 %r6, %r2, %r3, %p1;")
-- `compare` reads the qualifiers before the operands, the destination's included, and forms the operation (`cmpOp`)
-- after them: `set.BoolOp` remains refused by name; a missing comparison is not covered before a `p|q`
-- or a destination of another kind is refused; a comparison its type lacks fails after a source of another kind.
#guard (msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.s32;")) != ""
#guard (msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.s32 %x, %r2, %r3, %p2;")) != ""
#guard (msg (v "set.lt.u32.f32 %r6, %r2, %r3;" "set.lt.and.u32.f32 %x, %r2, %r3, %p1;")).startsWith
  "refused: set .BoolOp"
#guard (msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.s32 %p1|%p2, %r2, %r3;")).startsWith "no comparison"
#guard (msg (v "set.lt.u32.f32 %r6, %r2, %r3;" "set.u32.f32 %p1, %r2, %r3;")).startsWith "no comparison"
#guard (msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lo.f32 %p1, %rd1, %rd2;")).startsWith
  "refused: %rd1: a register of another kind"
-- The type is read first, by `setp` and `set`: a `.BoolOp` form of a type the front end does not read is not covered.
#guard !refused (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.f16x2 %p1|%p3, %r2, %r3, %p2;") &&
  msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.f16x2 %p1|%p3, %r2, %r3, %p2;") != ""
-- `ldmatrix` and `stmatrix` by generic address and of another shape (S:34737-34758, S:35089-35101).
#guard refused (v "m8n8.x1.shared.b16 {%r7}, [s]" "m8n8.x1.b16 {%r7}, [%rd2]")
#guard refused (v "m8n8.x1.shared.b16 {%r7}, [s]" "m16n16.x1.trans.shared.b8 {%r7, %r8}, [s]")
#guard refused (v "m8n8.x1.shared.b16 [s], {%r7}" "m8n8.x1.b16 [%rd2], {%r7}")
#guard refused (v "m8n8.x1.shared.b16 [s], {%r7}" "m16n8.x1.trans.shared.b8 [s], {%r7}")
/-- `k`'s `mma.sync` line. -/
def mma : String := "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3, %r4, %r5}, {%r6, %r7}, {%r8, %r9, %r10, %r11};"
-- `mma.sp` (S:36069-36482); `mma.sync` of another shape or type (S:34112-34184).
#guard refused (v mma "mma.sp.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3}, {%r6, %r7}, {%r8, %r9, %r10, %r11}, %r12, 0x0;")
#guard refused (v mma "mma.sp::ordered_metadata.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3}, {%r6, %r7}, {%r8, %r9, %r10, %r11}, %r12, 0x0;")
#guard refused (v "m16n8k16.row.col.f32.f16.f16.f32" "m16n8k32.row.col.f32.e4m3.e4m3.f32")
#guard refused (v "f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3, %r4, %r5}, {%r6, %r7},"
  "s32.s8.s8.s32 {%r8, %r9, %r10, %r11}, {%r2, %r3}, {%r6},")
-- A floating-point type in a wider register: refused by name, not ill-formed; a narrower register: ill-formed.
#guard refused (v "ld.global.u32 %rd1" "ld.global.f32 %rd1") &&
  (msg (v "ld.global.u32 %rd1" "ld.global.f32 %rd1")).startsWith "refused: a 32-bit floating-point type in a 64-bit register"
#guard refused (v "ld.global.u32 %rd1" "ld.global.u32 %h1") &&
  (msg (v "ld.global.u32 %rd1" "ld.global.u32 %h1")).startsWith "refused: ill-formed"
-- A polled signed load into a wider register: its extension a line after the poll, which the loop would not run.
#guard refused (v "ld.relaxed.gpu.global.s32 %r13" "ld.relaxed.gpu.global.s8 %r13")
-- A range of labels in `.branchtargets` (S:48786).
#guard refused (v "TB: .branchtargets L0, L1;" "TB: .branchtargets L<2>;")
-- A register declared under a special register's name (S:2314-2393), which ptxas reads as the special register until
-- written: refused by name.
#guard (msg (v "  .reg .pred %p<4>;" "  .reg .pred %p<4>;\n  .reg .b32 %clock;")).startsWith "refused: %clock declared"
#guard (msg (v "  .reg .pred %p<4>;" "  .reg .pred %p<4>;\n  .reg .b32 %laneid;")).startsWith "refused: %laneid declared"
-- A function-scoped `.param` in a body declares a call's argument (S:3083-3088, `Bind.arg`): read; without its `;`,
-- not read ("a declaration ends with ;").
#guard msg (v "  ret;\n}" "  ret;\n  .param .b32 pp;\n}") == ""
#guard (msg (v "  ret;\n}" "  ret;\n  .param .b32 pp\n}")).startsWith "a declaration ends with ;"
/-- A statement that lowers to no instruction under a guard (S:7742-7745): `k` reads `griddepcontrol.wait;`, and the
same line under `@%p1` is refused by name. -/
theorem guarded_no_line :
    msg k = "" ∧
    msg (v "  griddepcontrol.wait;" "  @%p1 griddepcontrol.wait;") =
      "refused: a predicated statement that lowers to no instruction (its guard reads its predicate, S:7742-7745): `griddepcontrol.wait`" := by
  native_decide

end Lachesis.Tests.FrontRefusals

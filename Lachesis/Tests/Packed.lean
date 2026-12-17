import Front.Prog

/-!
# Packed integer and half comparisons, scalar predicate combinations

Decode a complete kernel, take each decoded ALU step with the model's
deterministic result and read the destination register. The destination
aliases a source. A skipped guard must not try to read unwritten temporaries.
-/
namespace Lachesis.Tests.Packed
open Lachesis.Front

private def kernel (body : String) := ".version 8.7
.target sm_90a
.address_size 64
.visible .entry probe()
{
  .reg .b32 %r<4>;
  .reg .pred %p<2>;
" ++ body ++ "
  ret;
}
"

private def launch : KLaunch := {grid := (1,1,1), block := (32,1,1), dyn := 0, args := [], allocs := []}

private def replay (e : Env Reg Loc) (s : TState Reg) (out : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 => do
    let some (g, i) := e.code[s.pc]? | none
    match i with
    | .exit => s.regs out
    | .alu o d args =>
      let n ← if ← g.eval e s then do
          let vs ← args.mapM (s.val e)
          guard (o.unspec vs).isNone
          pure (o.apply vs)
        else pure 0
      let (_, t) ← step e s g (.alu o d args) n
      replay e t out fuel
    | _ => none

private def result (body : String) (out : Nat) : Option Nat := do
  let k ← (decodeKernelText (kernel body)).toOption
  let e := launch.env k 0 0
  replay e e.start out e.code.length

private def pair (op : String) (x y : Nat) : Option Nat :=
  result s!"  mov.b32 %r0, {x};\n  mov.b32 %r1, {y};\n  {op} %r0, %r0, %r1;" 0

private def ops := ["set.nan.u32.bf16x2", "set.nan.u32.f16x2", "set.gt.u32.f16x2",
  "set.ge.u32.f16x2", "max.s16x2", "min.s16x2", "max.u16x2", "min.u16x2"]

/-- Inputs and output words from hardware/packed-comparisons/results.txt. -/
private def rows : List (Nat × Nat × List Nat) := [
  (0x7fc03f80, 0x00000000, [0xffff0000, 0xffff0000, 0x0000ffff, 0x0000ffff,
    0x7fc03f80, 0x00000000, 0x7fc03f80, 0x00000000]),
  (0x3f807fc0, 0x00000000, [0x0000ffff, 0x0000ffff, 0xffff0000, 0xffff0000,
    0x3f807fc0, 0x00000000, 0x3f807fc0, 0x00000000]),
  (0x7f817fc1, 0x00000000, [0xffffffff, 0xffffffff, 0x00000000, 0x00000000,
    0x7f817fc1, 0x00000000, 0x7f817fc1, 0x00000000]),
  (0x80000000, 0x00000000, [0x00000000, 0x00000000, 0x00000000, 0xffffffff,
    0x00000000, 0x80000000, 0x80000000, 0x00000000]),
  (0x7c007e00, 0x7c007c00, [0x00000000, 0x0000ffff, 0x00000000, 0xffff0000,
    0x7c007e00, 0x7c007c00, 0x7c007e00, 0x7c007c00]),
  (0x80017fff, 0x7fff8001, [0xffffffff, 0xffffffff, 0x00000000, 0x00000000,
    0x7fff7fff, 0x80018001, 0x80018001, 0x7fff7fff]),
  (0x0001ffff, 0x00000000, [0x0000ffff, 0x0000ffff, 0xffff0000, 0xffff0000,
    0x00010000, 0x0000ffff, 0x0001ffff, 0x00000000]),
  (0x3c00bc00, 0xbc003c00, [0x00000000, 0x00000000, 0xffff0000, 0xffff0000,
    0x3c003c00, 0xbc00bc00, 0xbc00bc00, 0x3c003c00])]

theorem h200 :
    rows.length = 8 ∧ ops.length = 8 ∧
    (rows.all fun (x,y,zs) => ops.map (fun op => pair op x y) == zs.map some) = true := by
  native_decide

private def predicate (op guard third : String) (x y : Nat) : Option Nat :=
  result (s!"  mov.u32 %r0, {x};\n  mov.u32 %r1, {y};\n  setp.ne.u32 %p0, %r1, 0;\n" ++
    s!"  {guard}setp.ge.{op}.u32 %p0, %r0, %r1, {third};") 2

theorem combined :
    predicate "and" "" "%p0" 2 1 = some 1 ∧
    predicate "and" "" "%p0" 2 0 = some 0 ∧
    predicate "or" "" "%p0" 1 2 = some 1 ∧
    predicate "xor" "" "!%p0" 1 0 = some 0 ∧
    predicate "and" "@%p0 " "!%p0" 2 1 = some 0 ∧
    predicate "or" "@%p0 " "%p0" 2 0 = some 0 := by
  native_decide

theorem boundary :
    pair "set.eq.u32.f16x2" 0x80000000 0 = some 0xffffffff ∧
    pair "set.eq.ftz.s32.f16x2" 0x00010000 0 = some 0xffffffff ∧
    pair "set.eq.u32.f16x2" 0x00010000 0 = some 0x0000ffff ∧
    pair "set.nan.ftz.u32.bf16x2" 0 0 = none ∧
    pair "set.eq.f32.f16x2" 0 0 = none ∧
    pair "max.relu.s16x2" 0 0 = none := by
  native_decide

private def dot (op : String) (x y c : Nat) : Option Nat :=
  result (s!"  mov.b32 %r0, {x};\n  mov.b32 %r1, {y};\n" ++
    s!"  {op} %r0, %r0, %r1, {c};") 0

theorem byte_dot :
    dot "dp4a.u32.u32" 0x01020304 0x01010101 0xffffffff = some 9 ∧
    dot "dp4a.s32.u32" 0x800000ff 0x020000ff 0 = some (2^32 - 511) ∧
    dot "dp4a.u32.s32" 0x020000ff 0x800000ff 0 = some (2^32 - 511) ∧
    dot "dp4a.s32.s32" 0x80ff0000 0x80ff0000 1 = some 16386 ∧
    dot "dp4a.u32" 0 0 0 = none := by
  native_decide

/-- Extraction used by both halves of the lowering. -/
theorem split_word (x : Nat) (h : x < 2^32) :
    (AluOp.cvt 16 32 false).apply [x] = x % 65536 ∧
    (AluOp.shr 32 false).apply [x,16] = x / 65536 := by
  simp [AluOp.apply, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show x < 4294967296 from h)]

/-- The multiply-add cannot carry between the two 16-bit results or wrap. -/
theorem pack_word (lo hi : Nat) (a : lo < 65536) (b : hi < 65536) :
    let w := (AluOp.madLo 32).apply [hi,65536,lo]
    w % 65536 = lo ∧ w / 65536 = hi ∧ w < 2^32 := by
  change ((hi * 65536 + lo) % 4294967296) % 65536 = lo ∧
    ((hi * 65536 + lo) % 4294967296) / 65536 = hi ∧
    (hi * 65536 + lo) % 4294967296 < 4294967296
  omega

theorem extrema_fit (sg : Bool) (x y : Nat) :
    (AluOp.min 16 sg).apply [x,y] < 65536 ∧ (AluOp.max 16 sg).apply [x,y] < 65536 := by
  simp only [AluOp.apply]
  split_ifs <;> omega

theorem compare_fit (r : Float.Rel) (f : Float.Fmt) (ftz : Bool) (x y : Nat) :
    (AluOp.fsetp r f ftz 65535).apply [x,y] < 65536 := by
  simp only [AluOp.apply]
  split <;> decide

#print axioms split_word
#print axioms pack_word
#print axioms extrema_fit
#print axioms compare_fit

private def both (op : String) (x y : Nat) (dest := "%p0|%p1") : Option (Nat × Nat) := do
  let text := s!"  mov.b32 %r0, {x};\n  mov.b32 %r1, {y};\n  {op} {dest}, %r0, %r1;"
  let k ← (decodeKernelText (kernel text)).toOption
  let e := launch.env k 0 0
  return (← replay e e.start 2 e.code.length, ← replay e e.start 3 e.code.length)

theorem predicate_pair :
    both "setp.ge.bf16x2" 0x3f80bf80 0 = some (0,1) ∧
    both "setp.ge.bf16x2" 0x7fc03f80 0 = some (1,0) ∧
    both "setp.eq.f16x2" 0x80000000 0 = some (1,1) ∧
    both "setp.gt.f16x2" 0x80000000 0 = some (0,0) ∧
    both "setp.ge.bf16x2" 0 0 "%p0|%p0" = none ∧
    both "@%p0 setp.ge.bf16x2" 0 0 = none := by native_decide

#print axioms predicate_pair
#print axioms byte_dot
#print axioms h200
#print axioms combined
#print axioms boundary
end Lachesis.Tests.Packed

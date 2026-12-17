import Front.Prog
namespace Lachesis.Tests.GlobalPrefetch
open Lachesis.Front

private def probe (ins : String) := decodeKernelText (".version 8.7
.target sm_90a
.address_size 64
.visible .entry test()
{
  .reg .b64 %rd<2>;
  .reg .pred %p;
  " ++ ins ++ "
  ret;
}
")

private def shape (level : String) : Bool :=
  match probe ("@!%p prefetch.global." ++ level ++ " [%rd0+32];") with
  | .ok k =>
    match k.body with
    | [(some (p,false), .alu .mov t [.disp a 64 32]), (none,.exit), (none,.exit)] =>
      p != t && a != t && a != p
    | _ => false
  | _ => false

theorem accepts : shape "L1" = true ∧ shape "L2" = true := by native_decide

theorem rejects :
    ["prefetch.global.L3 [%rd0];", "prefetch.global.L1.L2 [%rd0];",
     "prefetch.global.L1::32B.valid_addr [%rd0];", "prefetch.global.L1 [%bad];",
     "prefetch.global.L1 %rd0;", "prefetch.global.L1 [%rd0], %rd1;",
     "prefetch.global.L2::evict_last [%rd0];", "prefetch.global.tensormap [%rd0];"].all
      (fun s => (probe s).toOption.isNone) = true := by
  native_decide

/-- For an address that evaluates, the step has no events and only updates the
    fresh register and pc. Failure to evaluate still prevents the step. -/
theorem evaluate (e : Env Reg Loc) (s : TState Reg) (a : Src Reg) (t v : Nat) :
    Instr.step e s (.alu .mov t [a]) v = some (⟨[],[]⟩, (s.set t v).adv) ↔
    s.val e a = some v := by
  cases h : s.val e a with
  | none => simp [Instr.step,h]
  | some x =>
    by_cases he : v = x
    · subst v
      simp [Instr.step,h,AluOp.arity,AluOp.gives,AluOp.unspec,AluOp.lanes,AluOp.apply]
    · simp [Instr.step,h,AluOp.arity,AluOp.gives,AluOp.unspec,AluOp.lanes,AluOp.apply,he,Ne.symm he]

#print axioms accepts
#print axioms rejects
#print axioms evaluate
end Lachesis.Tests.GlobalPrefetch

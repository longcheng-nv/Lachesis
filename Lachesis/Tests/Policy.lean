import Front.Prog

namespace Lachesis.Tests.Policy
open Lachesis.Front
private def create := "createpolicy.fractional.L2::evict_first.b64 %rd1, 1.0;"
private def copy := "cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.L2::cache_hint [%r1], [%rd0], %r2, [%r3], %rd1;"
private def probe (body : String) := decodeKernelText (".version 8.7
.target sm_90a
.address_size 64
.visible .entry test() {
  .reg .pred %p;
  .reg .b64 %rd<3>;
  .reg .b32 %r<4>;
  " ++ body ++ "
  ret;
}")

private def shape : Bool :=
  match probe (create ++ " @%p " ++ copy) with
  | .ok k =>
    match k.body with
    | (none,.alu .mov i [.imm 0]) :: (some (p,true),.alu .mov j [.reg l]) ::
      (some (q,true),.cpBulk .cluster (.sp .global) _ _ (.bytes _) (some _) none false) :: _ =>
        i == j && j == l && p == q
    | _ => false
  | _ => false

theorem dependency : shape = true := by native_decide

theorem rejects :
    [copy, create ++ create ++ copy, create ++ "mov.b64 %rd1, 1;" ++ copy,
     create ++ "mov.b64 %rd2, %rd1;", create ++ "ld.global.b32 %r1, [%rd1+8];",
     create ++ "{ .reg .b64 %rd1; " ++ copy ++ " }",
     create ++ copy.replace "%rd0" "%rd1", create ++ copy.replace "%rd1" "%rd2",
     create.replace "1.0" "0.5" ++ copy, create.replace "%rd1" "%r2"].all
        (fun s => (probe s).toOption.isNone) = true := by native_decide

#print axioms dependency
#print axioms rejects
end Lachesis.Tests.Policy

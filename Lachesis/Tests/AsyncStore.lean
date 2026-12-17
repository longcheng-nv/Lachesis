import Front.Prog
namespace Lachesis.Tests.AsyncStore
open Lachesis.Front

private def mock (count : Nat) : Env Nat Nat :=
  {code := [], tid := 0, ctaSize := 32, cluSize := count
   locate := fun w align p => if w == .cluster && p % align == 0 && p < 2048 then some p else none
   mapa := fun p rank => if rank < count then some (rank * 1024 + p % 1024) else none
   bar := fun _ => 0, round := id, meet := id}

private def probe (count dest bar : Nat) (vs : List Nat) :=
  Instr.step (mock count) {} (.stAsync (.imm dest) (vs.map Src.imm) (.imm bar)) (.num 0)

theorem scalar : probe 2 1024 1056 [4294967299] =
    some (⟨[[.issue .storeMb]],[[⟨[1024,1025,1026,1027], .write .weak 3⟩,
      .signal (List.range' 1056 8) (.mb 0 (-4)) (.num 0)]]⟩, ({pc := 1} : TState Nat)) := by rfl

theorem vector : probe 2 1024 1056 [2,3,5,7] =
    some (⟨[[.issue .storeMb]],[[⟨List.range' 1024 4, .write .weak 2⟩,
      ⟨List.range' 1028 4, .write .weak 3⟩, ⟨List.range' 1032 4, .write .weak 5⟩,
      ⟨List.range' 1036 4, .write .weak 7⟩,
      .signal (List.range' 1056 8) (.mb 0 (-16)) (.num 0)]]⟩, ({pc := 1} : TState Nat)) := by rfl

theorem blocked : probe 1 0 32 [0] = none ∧ probe 2 0 1056 [0] = none ∧
    probe 2 4 32 [1,2,3,4] = none ∧ probe 2 0 36 [1] = none ∧
    probe 2 0 32 [1,2] = none ∧ probe 2 2048 32 [0] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem proxy : AsyncOp.storeMb.asyncProxy = false ∧ AsyncOp.storeMb.bulk = false ∧
    AsyncOp.storeMb.tcgen05 = false := by decide

private def decode (op : String) := decodeKernelText (".version 8.7
.target sm_90a
.address_size 64
.visible .entry test() .reqnctapercluster 2,1,1 {
  .reg .b32 %r<8>;
  " ++ op ++ ";
  ret;
}")

private def op := "st.async.shared::cluster.mbarrier::complete_tx::bytes."
private def v4 := op ++ "v4.b32 [%r0], {%r1,%r2,%r3,%r4}, [%r5]"
private def one := op ++ "b32 [%r0], %r1, [%r5]"

theorem accepts : ([one,v4].map fun s => match (decode s).toOption.bind (·.body.head?) with
    | some (none,.stAsync _ xs _) => xs.length | _ => 0) = [1,4] := by native_decide

theorem rejects : [v4.replace "v4" "v2", one.replace "b32" "b64", one.replace ".async" ".async.release",
    one.replace "shared::cluster" "shared", one.replace ", [%r5]" "", one ++ ", 1",
    one.replace ".mbarrier::complete_tx::bytes" ""].all
    (fun s => (decode s).toOption.isNone) = true := by native_decide

#print axioms scalar
#print axioms vector
#print axioms blocked
#print axioms proxy
#print axioms accepts
#print axioms rejects
private def kernel (directive : String) := ".version 8.7
.target sm_90a
.address_size 64
.visible .entry test() " ++ directive ++ " {
  .reg .b32 %r<8>;
  " ++ one ++ ";
  ret;
}"

theorem launch_shape :
    ((decodeKernelTextAt (some (4,1,1)) (kernel "")).toOption.map (·.cluster) = some (4,1,1)) ∧
    ((decodeKernelTextAt (some (2,1,1)) (kernel ".reqnctapercluster 4,1,1")).toOption.isNone = true) ∧
    ((decodeKernelTextAt (some (0,1,1)) (kernel "")).toOption.isNone = true) := by
  native_decide

#print axioms launch_shape
end Lachesis.Tests.AsyncStore

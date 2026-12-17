import Front.Prog

/-!
# A kernel's special registers the launch fixes

A kernel's launch initializes the fixed special registers the body reads (`Front.launched`, `Front.sregOf`).
`text` and `text3d` name no cluster, so each CTA is its own cluster (`KDecoded.cluster`); `clusterKern` names clusters of two. Driver values such as `%envreg0` are outside this launch interface (S:47569–47573): any value (`envreg_any`).
-/

namespace Lachesis.Front.KernelSregs

/-- A kernel reading `%laneid`, `%cluster_ctarank`, `%lanemask_le` and `%cluster_nctaid.x`, storing their sum. -/
def text : String := "
.version 8.7
.target sm_100a
.address_size 64
.visible .entry ks(.param .u64 ks_param_0)
{
  .reg .b32 %r<6>;
  .reg .b64 %rd<3>;
  ld.param.u64 %rd1, [ks_param_0];
  mov.u32 %r1, %laneid;
  mov.u32 %r2, %cluster_ctarank;
  mov.u32 %r3, %lanemask_le;
  mov.u32 %r4, %cluster_nctaid.x;
  add.s32 %r5, %r1, %r2;
  st.global.u32 [%rd1], %r5;
  ret;
}
"

/-- A launch of 2 CTAs of 64 threads (each CTA its own cluster, `KDecoded.cluster`). -/
def ℓ : KLaunch := { grid := (2, 1, 1), block := (64, 1, 1), dyn := 0, args := [0], allocs := [] }

/-- The four initial slots are in first-use order. -/
theorem decodes : (decodeKernelText text).toOption.map (·.sregs) =
    some [.laneid, .clusterCtarank, .lanemask .le, .clusterNctaid .x] := by native_decide

/-- Thread 37 of CTA 1 starts in lane 5, at rank 0 of its singleton cluster. The first ordinary register starts absent. -/
theorem initial_37 : (decodeKernelText text).toOption.map (fun d => (List.range 5).map (ℓ.env d 1 37).start.regs) =
    some [some 5, some 0, some 63, some 1, none] := by native_decide

theorem initial_0 : (decodeKernelText text).toOption.map (fun d => (List.range 4).map (ℓ.env d 0 0).start.regs) =
    some ([0, 0, 1, 1].map some) := by native_decide

/-- Thread 70 of a 31×4×1 CTA has coordinates (8, 2, 0) and lane 6. CTA 5 has coordinates (1, 2, 0). -/
theorem place_3d :
    let ℓ3 : KLaunch := { grid := (2, 3, 1), block := (31, 4, 1), dyn := 0, args := [0], allocs := [] }
    pos ℓ3.block 70 = (8, 2, 0) ∧ pos ℓ3.grid 5 = (1, 2, 0) ∧
      (decodeKernelText text).toOption.map (fun d => (ℓ3.env d 5 70).start.regs 0) = some (some 6) := by
  native_decide

/-- A kernel reading `%tid`, `%ntid`, `%ctaid` and `%nctaid`, each `.x`, `.y`, `.z`. -/
def text3d : String := "
.version 8.7
.target sm_100a
.address_size 64
.visible .entry ks3()
{
  .reg .b32 %r<13>;
  mov.u32 %r1, %tid.x;
  mov.u32 %r2, %tid.y;
  mov.u32 %r3, %tid.z;
  mov.u32 %r4, %ntid.x;
  mov.u32 %r5, %ntid.y;
  mov.u32 %r6, %ntid.z;
  mov.u32 %r7, %ctaid.x;
  mov.u32 %r8, %ctaid.y;
  mov.u32 %r9, %ctaid.z;
  mov.u32 %r10, %nctaid.x;
  mov.u32 %r11, %nctaid.y;
  mov.u32 %r12, %nctaid.z;
  ret;
}
"

/-- Thread 358 of CTA 29 in a 2×3×5 grid of 32×4×3 CTAs: `%tid` (6, 3, 2), `%ntid` (32, 4, 3), `%ctaid` (1, 2, 4),
`%nctaid` (2, 3, 5) (S:46588–46610, S:46640–46660, S:46802–46820, S:46843–46850), `.y` and `.z` unequal in each, so
exchanging them in any of the four fails here. -/
theorem initial_3d :
    let ℓ3 : KLaunch := { grid := (2, 3, 5), block := (32, 4, 3), dyn := 0, args := [], allocs := [] }
    (decodeKernelText text3d).toOption.map (fun d => (List.range 12).map (ℓ3.env d 29 358).start.regs) =
      some ([6, 3, 2, 32, 4, 3, 1, 2, 4, 2, 3, 5].map some) := by native_decide

/-- CTA 365, at grid coordinates (5, 3, 7), has rank 19 in its 2×3×4 cluster (S:47137–47146, S:47219–47224, T941). -/
theorem cluster_sregs_3d :
    let env : Env Reg Loc :=
      { code := [], tid := 0, locate := fun _ _ _ => none, ctaSize := 32, cluSize := 24,
        bar := .bar 365, round := .cround 0, meet := .meet 365 0 }
    let vals := sregOf ⟨(8, 6, 8), (2, 3, 4)⟩ (1, 1, 1) 365 env
    [.clusterCtaid .x, .clusterCtaid .y, .clusterCtaid .z, .clusterNctaid .x, .clusterNctaid .y,
      .clusterNctaid .z, .clusterCtarank].map vals = [1, 0, 3, 2, 3, 4, 19] := by decide

/-- A kernel reading `%clusterid.x` and storing it, under the entry directives `dirs`. -/
def clusterKernWith (dirs : String) : String := "
.version 8.7
.target sm_100a
.address_size 64
.visible .entry kc(.param .u64 kc_param_0)
" ++ dirs ++ "
{
  .reg .b32 %r<2>;
  .reg .b64 %rd<2>;
  ld.param.u64 %rd1, [kc_param_0];
  mov.u32 %r1, %clusterid.x;
  st.global.u32 [%rd1], %r1;
  ret;
}
"

/-- `clusterKernWith` whose `.reqnctapercluster 2, 1, 1` makes each cluster two CTAs (`KDecoded.cluster`). -/
def clusterKern : String := clusterKernWith ".reqnctapercluster 2, 1, 1"

/-- The front end reads `%clusterid.x` as a special register the launch fixes (`launched`): the kernel decodes, its one
initial slot `%clusterid.x`. -/
theorem cluster_decodes : (decodeKernelText clusterKern).toOption.map (·.sregs) = some [.clusterid .x] := by
  native_decide

/-- On a launch of 4 CTAs in clusters of 2, `%clusterid.x` is `%ctaid.x` over the cluster extent — 0 for CTAs 0 and 1,
1 for CTAs 2 and 3 — the quotient complementary to `%cluster_ctaid.x`'s remainder (`sregOf`). -/
theorem cluster_values :
    let ℓc : KLaunch := { grid := (4, 1, 1), block := (64, 1, 1), dyn := 0, args := [0], allocs := [] }
    (decodeKernelText clusterKern).toOption.map (fun d =>
      (List.range 4).map (fun c => (ℓc.env d c 0).start.regs 0)) = some [some 0, some 0, some 1, some 1] := by
  native_decide

/-- With no cluster directive, a launch of 3 CTAs is an implicit cluster launch, of extent 1x1x1 (S:1681–1685): each CTA
is its own cluster, so `%clusterid.x` is `%ctaid.x`, 0, 1 and 2 (not 0 for want of a cluster). -/
theorem clusterid_implicit :
    let ℓi : KLaunch := { grid := (3, 1, 1), block := (64, 1, 1), dyn := 0, args := [0], allocs := [] }
    (decodeKernelText (clusterKernWith "")).toOption.map (fun d =>
      (List.range 3).map (fun c => (ℓi.env d c 0).start.regs 0)) = some [some 0, some 1, some 2] := by
  native_decide

/-- `%clusterid`'s three dimensions (`sregOf`): CTA 173 at grid place (5, 3, 3) over a (2, 3, 4) cluster lies in cluster
(2, 1, 0), the quotient whose remainder `%cluster_ctaid` is (1, 0, 3), the one `cluster_sregs_3d` checks at CTA 365; the
three coordinates are distinct, so exchanging any two fails. -/
theorem clusterid_3d :
    let env : Env Reg Loc :=
      { code := [], tid := 0, locate := fun _ _ _ => none, ctaSize := 32, cluSize := 24,
        bar := .bar 173, round := .cround 0, meet := .meet 173 0 }
    let vals := sregOf ⟨(8, 6, 8), (2, 3, 4)⟩ (1, 1, 1) 173 env
    pos (8, 6, 8) 173 = (5, 3, 3) ∧
      [.clusterid .x, .clusterid .y, .clusterid .z, .clusterCtaid .x, .clusterCtaid .y, .clusterCtaid .z].map vals =
        [2, 1, 0, 1, 0, 3] := by decide

/-- PTX assigns `%envreg0` to the driver (S:47569–47573), so it is any 32-bit value (`Front.varying`). -/
def envreg : String := "
.version 8.7
.target sm_100a
.address_size 64
.visible .entry kn(.param .u64 kn_param_0)
{
  .reg .b32 %r<2>;
  mov.u32 %r1, %envreg0;
  ret;
}
"

theorem envreg_any : (match decodeKernelText envreg with
    | .ok d => d.body.any fun (_, i) => (i matches .havoc 32 _ [])
    | .error _ => false) = true := by native_decide

/-- A kernel reading two fixed special registers and branching by `brx.idx`. -/
def brxKern : String := "
.version 8.7
.target sm_100a
.address_size 64
.visible .entry kb(.param .u64 kb_param_0)
{
  .reg .b32 %r<4>;
  .reg .b64 %rd<2>;
  ld.param.u64 %rd1, [kb_param_0];
  mov.u32 %r1, %laneid;
  mov.u32 %r2, %ctaid.x;
  TB: .branchtargets L0, L1;
  brx.idx %r1, TB;
L0:
  st.global.u32 [%rd1], %r2;
  ret;
L1:
  add.u32 %r3, %r2, 1;
  st.global.u32 [%rd1], %r3;
  ret;
}
"

def brxTargets (code : List (Guard Reg × Instr Reg)) : List (List Nat) :=
  code.filterMap fun | (_, .brx _ ts) => some ts | _ => none

/-- The branch targets name the store at L0 and the add at L1. -/
theorem brx_targets :
    (decodeKernelText brxKern).toOption.map (fun d =>
      (d.sregs.length, brxTargets (ℓ.env d 0 0).code,
       ((ℓ.env d 0 0).code[4]?).map (fun (_, i) => i matches .st ..),
       ((ℓ.env d 0 0).code[6]?).map (fun (_, i) => i matches .alu ..))) =
    some (2, [[4, 6]], some true, some true) := by native_decide

/-- Check the values installed at launch, including the warp boundary at thread 32.
The launch contains two complete warps. All five masks are independent of the active set. -/
def masks : String := "
.version 8.7
.target sm_90
.address_size 64
.visible .entry masks()
{
  .reg .b32 %r<5>;
  mov.u32 %r0, %lanemask_lt;
  mov.u32 %r1, %lanemask_le;
  mov.u32 %r2, %lanemask_eq;
  mov.u32 %r3, %lanemask_ge;
  mov.u32 %r4, %lanemask_gt;
  ret;
}
"

theorem masks_decode : (decodeKernelText masks).toOption.map (·.sregs) =
    some [.lanemask .lt, .lanemask .le, .lanemask .eq, .lanemask .ge, .lanemask .gt] := by
  native_decide

theorem mask_bits :
    (decodeKernelText masks).toOption.map (fun d =>
      (List.range 64).all fun t =>
        let s := (ℓ.env d 0 t).start
        let lane := t % 32
        (List.range 32).all fun i =>
          let bit := fun r => (s.regs r).map (fun v => v.testBit i)
          [bit 0, bit 1, bit 2, bit 3, bit 4] ==
          [decide (i < lane), decide (i ≤ lane), decide (i = lane),
           decide (i ≥ lane), decide (i > lane)].map some) = some true := by
  native_decide

theorem mask_unknown :
    (decodeKernelText (masks.replace "%lanemask_lt" "%lanemask_bad")).toOption.isSome = false := by
  native_decide

#print axioms masks_decode
#print axioms mask_bits
#print axioms mask_unknown
#print axioms decodes
#print axioms initial_37
#print axioms initial_0
#print axioms place_3d
#print axioms initial_3d
#print axioms cluster_sregs_3d
#print axioms cluster_decodes
#print axioms cluster_values
#print axioms clusterid_implicit
#print axioms clusterid_3d
#print axioms envreg_any
#print axioms brx_targets

end Lachesis.Front.KernelSregs

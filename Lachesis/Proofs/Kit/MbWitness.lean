import Proofs.Kit.MbCycle
import Proofs.Kit.MbPrefix

/-! For every completed phase of one accepted mbarrier history,
locate its unique completing operation. The parity test changes from
false to true there. The theorem makes no scheduling assumption about
which parity a waiter actually observes. -/
namespace Lachesis.MbWitness
open MbHistory MbCycle
set_option maxHeartbeats 1200000

variable {xs : List Delta} {s t : MbState} {k i j : Nat}

def Crossing (s : MbState) (xs : List Delta) (k i : Nat) :=
  ∃ front d back u, xs = front ++ d :: back ∧ front.length = i ∧
    applyAll front (.mbar s) = some (.mbar u) ∧ u.phase = k ∧ u.count = s.count ∧
    d.1 = u.pending ∧ u.tx + d.2 = 0 ∧
    Upd.mbStep d.1 d.2 (.mbar u) = some (reset s.count (k+1)) ∧
    ready k (.mbar u) = some false ∧ ready k (reset s.count (k+1)) = some true

theorem delta {d : Delta} (h : Upd.mbStep d.1 d.2 (.mbar s) = some (.mbar t)) :
    t.phase = s.phase ∨ (t.phase = s.phase+1 ∧ t.pending = s.count ∧ t.tx = 0) := by
  simp only [Upd.mbStep] at h
  split at h
  · simp only [Option.some.injEq,Val.mbar.injEq] at h
    rw [← h,MbState.step]
    split <;> simp
  contradiction

theorem find (live : Live s) (ok : applyAll xs (.mbar s) = some (.mbar t))
    (lo : s.phase ≤ k) (hi : k < t.phase) : ∃ i, Crossing s xs k i := by
  induction xs generalizing s with
  | nil =>
    simp [applyAll] at ok
    subst t
    omega
  | cons d xs ih =>
    obtain ⟨a,b⟩ := d
    rw [applyAll,Option.bind_eq_some_iff] at ok
    obtain ⟨w,h,rest⟩ := ok
    obtain ⟨m,rfl,lm,cm,_,_,done⟩ := step live h
    by_cases le : m.phase ≤ k
    · obtain ⟨i,front,d,back,u,eq,len,run,ph,c,x,y,endStep,f,r⟩ := ih lm rest le
      rw [cm] at c endStep r
      refine ⟨i+1,(a,b)::front,d,back,u,by simp [eq],by simp [len],?_,ph,c,x,y,endStep,f,r⟩
      simpa [applyAll,h] using run
    obtain bad|⟨p,pending,tx⟩ := delta (d:=(a,b)) h
    · omega
    obtain ⟨arr,bal⟩ := done.mp p
    obtain rfl : s.phase = k := by omega
    refine ⟨0,[],(a,b),xs,s,rfl,rfl,rfl,rfl,rfl,arr,bal,?_,?_,after _ _⟩
    · change Upd.mbStep a b (.mbar s) = _
      rw [h]
      simp [reset,show m = ⟨s.count,s.phase+1,s.count,0⟩ by
        cases m;simp_all]
    · simpa [ready,reset,Cond.eval] using before s.count s.phase

theorem monotone (ok : applyAll xs (.mbar s) = some (.mbar t)) : s.phase ≤ t.phase := by
  induction xs generalizing s with
  | nil => simp [applyAll] at ok;subst t;exact le_rfl
  | cons d xs ih =>
    obtain ⟨a,b⟩ := d
    rw [applyAll,Option.bind_eq_some_iff] at ok
    obtain ⟨w,h,rest⟩ := ok
    have state : ∃ u, w = .mbar u := by
      simp only [Upd.mbStep] at h
      split at h
      · exact ⟨_,(Option.some.inj h).symm⟩
      contradiction
    obtain ⟨u,rfl⟩ := state
    have := ih rest
    have step := delta (d:=(a,b)) h
    omega

theorem once (a : Crossing s xs k i) (b : Crossing s xs k j) : i = j := by
  suffices lt : ∀ {i j}, Crossing s xs k i → Crossing s xs k j → i < j → False by
    exact Nat.le_antisymm (Nat.le_of_not_gt (lt b a)) (Nat.le_of_not_gt (lt a b))
  rintro i j ⟨pre,d,suf,u,eq,li,ru,_,_,_,_,h,_⟩ ⟨xs',e,ys,v,eq',lj,rv,ph,_⟩ le
  have cut : pre ++ [d] <+: xs' := by
    have left : pre ++ [d] <+: xs := ⟨suf,by simp [eq]⟩
    have right : xs' <+: xs := ⟨e::ys,eq'.symm⟩
    have ret : xs.take (pre ++ [d]).length = pre ++ [d] := by
      obtain ⟨tail,h⟩ := left
      rw [←h,List.take_left]
    have short : (pre ++ [d]).length ≤ xs'.length := by simp;omega
    obtain ⟨tail,h⟩ := right
    rw [←h,List.take_append_of_le_length short] at ret
    exact ret ▸ List.take_prefix (pre ++ [d]).length xs'
  obtain ⟨tail,rfl⟩ := cut
  rw [append,append,ru,Option.bind_some] at rv
  have one : applyAll [d] (.mbar u) = some (reset s.count (k+1)) := by
    cases d
    simpa [applyAll] using h
  rw [one,Option.bind_some] at rv
  have impossible := monotone (s:=⟨s.count,k+1,s.count,0⟩) rv
  change k+1 ≤ v.phase at impossible
  omega

theorem every {ns : List Nat} (perm : xs.Perm (dispatch ns)) (legal : MbPrefix.Legal xs)
    (lt : k < ns.length) : ∃! i, Crossing (.fresh 1) xs k i := by
  obtain ⟨i,h⟩ := find (init (by decide : 0 < 1)) ((MbPrefix.finish perm).mpr legal)
    (Nat.zero_le k) lt
  exact ⟨i,h,fun _ g => once g h⟩

end Lachesis.MbWitness

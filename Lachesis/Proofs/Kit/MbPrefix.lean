import Proofs.Kit.MbHistory

/-! Arithmetic characterization of all accepted orderings in one lifetime
of a count-one transaction barrier. The criterion only uses the deltas.
It permits a completion before its credit. It says nothing about the
ordering of waits, the origin of the updates or lifetime boundaries. -/
namespace Lachesis.MbPrefix
open MbHistory
set_option maxHeartbeats 1000000

/-- A zero balance has been reached since the most recent arrival. -/
def Available (xs : List Delta) : Prop :=
  ∃ left rest, xs = left ++ rest ∧ balance left = 0 ∧ arrivals rest = 0

/-- Local bounds and sign rule plus the separator between arrivals. -/
def Allowed (xs : List Delta) (d : Delta) : Prop :=
  d.1 ≤ 1 ∧ (d.1 = 1 → Available xs) ∧
    d.2.natAbs < 2^20 ∧ (balance xs + d.2).natAbs < 2^20 ∧
    (balance xs ≤ 0 ∨ 0 ≤ balance xs + d.2)

def Legal (ds : List Delta) : Prop :=
  ∀ xs d ys, ds = xs ++ d :: ys → Allowed xs d

theorem available_snoc (xs : List Delta) (d : Delta) :
    Available (xs ++ [d]) ↔ balance (xs ++ [d]) = 0 ∨ (Available xs ∧ d.1 = 0) := by
  constructor
  · rintro ⟨left,rest,eq,zero,no⟩
    induction rest using List.reverseRecOn with
    | nil => left; rwa [eq,List.append_nil]
    | append_singleton tail a _ =>
      rw [←List.append_assoc] at eq
      have same : xs.length = (left ++ tail).length := by
        have sz := congrArg List.length eq
        simp only [List.length_append,List.length_cons] at sz ⊢
        omega
      obtain ⟨pre,h⟩ := List.append_inj eq same
      cases h
      have add : arrivals tail + d.1 = 0 := by
        simpa [arrivals] using no
      exact .inr ⟨⟨left,tail,pre,zero,by omega⟩,by omega⟩
  · rintro (zero|⟨⟨left,tail,rfl,zero,no⟩,a⟩)
    · exact ⟨_,[],(List.append_nil _).symm,zero,rfl⟩
    · refine ⟨left,tail ++ [d],List.append_assoc _ _ _,zero,?_⟩
      simpa [arrivals,a] using no

theorem legal_snoc (xs : List Delta) (d : Delta) :
    Legal (xs ++ [d]) ↔ Legal xs ∧ Allowed xs d := by
  constructor
  · intro ok
    exact ⟨fun p a q h => ok p a (q ++ [d]) (by simp [h]),ok xs d [] rfl⟩
  · rintro ⟨ok,last⟩ p a q eq
    induction q using List.reverseRecOn with
    | nil =>
      have same : xs.length = p.length := by
        have sz := congrArg List.length eq
        simp only [List.length_append,List.length_cons] at sz ⊢
        omega
      obtain ⟨rfl,h⟩ := List.append_inj eq same
      cases h
      exact last
    | append_singleton tail z _ =>
      rw [←List.cons_append,←List.append_assoc] at eq
      have same : xs.length = (p ++ a :: tail).length := by
        have sz := congrArg List.length eq
        simp only [List.length_append,List.length_cons] at sz ⊢
        omega
      exact ok p a tail (List.append_inj eq same).1

def start : Val := .mbar (.fresh 1)

/-- A successful prefix determines the exact arrival budget even at a
negative balance. The budget can be one while the balance is nonzero. -/
theorem budget {xs : List Delta} {v : Val} (ok : applyAll xs start = some v) :
    ∃ t, v = .mbar t ∧ Live t ∧ t.count = 1 ∧ t.tx = balance xs ∧
      t.phase + 1 = arrivals xs + t.pending ∧ (t.pending = 1 ↔ Available xs) := by
  induction xs using List.reverseRecOn generalizing v with
  | nil =>
    have h : start = v := Option.some.inj ok
    subst v
    exact ⟨_,rfl,init (by decide),rfl,rfl,rfl,iff_of_true rfl ⟨[],[],rfl,rfl,rfl⟩⟩
  | append_singleton xs d ih =>
    obtain ⟨a,b⟩ := d
    rw [append,Option.bind_eq_some_iff] at ok
    obtain ⟨w,bef,last⟩ := ok
    obtain ⟨t,rfl,live,c,tx,ph,p⟩ := ih bef
    have update : Upd.mbStep a b (.mbar t) = some v := by simpa [applyAll] using last
    have valid : a ≤ t.pending := by
      simp only [Upd.mbStep] at update
      split at update
      · rename_i h
        exact h.1
      · contradiction
    obtain ⟨s,rfl,alive,count,bal,phase,turn⟩ := step live update
    have mono : t.phase ≤ s.phase := by
      simp only [Upd.mbStep] at update
      split at update
      · have e := Val.mbar.inj (Option.some.inj update)
        rw [←e,MbState.step]
        split <;> simp
      · contradiction
    rw [c,Nat.mul_one,Nat.mul_one] at phase
    have delta : balance (xs ++ [(a,b)]) = balance xs + b := by simp [balance]
    have inc : arrivals (xs ++ [(a,b)]) = arrivals xs + a := by simp [arrivals]
    have lower := live.bound
    have upper := alive.bound
    have active := alive.active
    refine ⟨s,rfl,alive,count.trans c,by rw [bal,tx,delta],by omega,?_⟩
    rw [available_snoc,←p]
    change s.pending = 1 ↔ balance (xs ++ [(a,b)]) = 0 ∨ (t.pending = 1 ∧ a = 0)
    omega

theorem possible {xs : List Delta} {v : Val} (ok : applyAll xs start = some v) (d : Delta) :
    (∃ w, applyAll (xs ++ [d]) start = some w) ↔ Allowed xs d := by
  obtain ⟨t,rfl,live,c,tx,_,available⟩ := budget ok
  obtain ⟨a,b⟩ := d
  have bound := live.bound
  rw [append,ok,Option.bind_some]
  simp only [applyAll,Upd.mbStep,MbState.txOk,Allowed,tx,←available,decide_eq_true_eq]
  split <;> simp <;> omega

theorem exactOrder (xs : List Delta) :
    (∃ v, applyAll xs start = some v) ↔ Legal xs := by
  induction xs using List.reverseRecOn with
  | nil => exact iff_of_true ⟨_,rfl⟩ (by intro p a q h; simp at h)
  | append_singleton xs d ih =>
    rw [legal_snoc,←ih]
    constructor
    · rintro ⟨v,ok⟩
      have prev := ok
      rw [append,Option.bind_eq_some_iff] at prev
      obtain ⟨w,bef,_⟩ := prev
      exact ⟨⟨w,bef⟩,(possible bef d).mp ⟨v,ok⟩⟩
    · rintro ⟨⟨v,bef⟩,allow⟩
      exact (possible bef d).mpr allow

theorem finish {xs : List Delta} {ns : List Nat} (perm : xs.Perm (dispatch ns)) :
    applyAll xs start = some (.mbar ⟨1,ns.length,1,0⟩) ↔ Legal xs := by
  rw [←exactOrder]
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨v,h⟩
  exact (unique perm h) ▸ h

theorem atCut {xs : List Delta} (ok : Legal xs) (front back : List Delta)
    (eq : xs = front ++ back) :
    ∃ t, applyAll front start = some (.mbar t) ∧ Live t ∧ t.count = 1 ∧
      t.tx = balance front ∧ t.phase + 1 = arrivals front + t.pending ∧
      (t.pending = 1 ↔ Available front) := by
  obtain ⟨_,run⟩ := (exactOrder xs).mpr ok
  rw [eq,append,Option.bind_eq_some_iff] at run
  obtain ⟨v,pre,_⟩ := run
  obtain ⟨t,rfl,s⟩ := budget pre
  exact ⟨t,pre,s⟩

theorem examples : Legal [(0,-32),(1,32),(1,64),(0,-64)] ∧
    ¬ Legal [(1,32),(1,32),(0,-32),(0,-32)] := by
  rw [←exactOrder,←exactOrder]
  refine ⟨⟨.mbar ⟨1,2,1,0⟩,by decide⟩,?_⟩
  rintro ⟨v,ok⟩
  unfold start at ok
  rw [rejected.2] at ok
  contradiction

end Lachesis.MbPrefix

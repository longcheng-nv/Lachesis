import Proofs.Kit.Events

/-! A finite class of non-initial writes closed under taking a
reads-from predecessor cannot occur in an admitted execution. The
ambient event type need not be finite. -/
namespace Lachesis.ReadDescent
open Relation

private theorem minimal {E : Type} {r : E → E → Prop} {s : Set E} (finite : s.Finite)
    (acyclic : ∀ a ∈ s, ¬TransGen r a a) (ne : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, ¬TransGen r y x := by
  classical
  induction s,finite using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty ne).elim
  | @insert a s _ _ ih =>
    by_cases m : s.Nonempty
    · obtain ⟨x,hx,low⟩ := ih (fun t ht => acyclic t (.inr ht)) m
      by_cases prev : TransGen r a x
      · refine ⟨a,.inl rfl,?_⟩
        rintro y (rfl|hy) e
        · exact acyclic _ (.inl rfl) e
        · exact low y hy (e.trans prev)
      · refine ⟨x,.inr hx,?_⟩
        rintro y (rfl|hy)
        · exact prev
        · exact low y hy
    · refine ⟨a,.inl rfl,?_⟩
      rintro y (rfl|hy)
      · exact acyclic _ (.inl rfl)
      · exact (m ⟨y,hy⟩).elim

/-- Trace a particular write back to a minimal predecessor in a finite
class of writes. Only reads-from edges between class members on the
selected bytes are followed. No control-dependency edge is assumed. -/
theorem origin {I : Ids} {E : Type} {G : Exec I E} {Q : E → Prop} (adm : G.Admitted)
    (fin : {x | Q x}.Finite) (wr : ∀ x, Q x → G.Writes x ∧ ¬G.IsInit x)
    (bytes : I.Loc → Prop) {a : E} (ha : Q a) :
    ∃ x, Q x ∧ ReflTransGen (fun b c => Q b ∧ Q c ∧ ∃ l, bytes l ∧ G.rf b l c) x a ∧
      ∀ y l, bytes l → G.rf y l x → ¬Q y := by
  let edge := fun b c => Q b ∧ Q c ∧ ∃ l, bytes l ∧ G.rf b l c
  let S := {x | Q x ∧ ReflTransGen edge x a}
  have fs : S.Finite := fin.subset (fun _ hx => hx.1)
  obtain ⟨x,hx,low⟩ := minimal (r := G.Dep) fs
    (fun y hy => adm.noThinAir y (wr y hy.1).1 (wr y hy.1).2) ⟨a,ha,.refl⟩
  refine ⟨x,hx.1,hx.2,?_⟩
  intro y l hl rf hq
  have step : edge y x := ⟨hq,hx.1,l,hl,rf⟩
  exact low y ⟨hq,hx.2.head step⟩ (.single (.inr (.inr ⟨l,rf⟩)))

theorem exclude {I : Ids} {E : Type} {G : Exec I E} {Q : E → Prop} (adm : G.Admitted)
    (fin : {a | Q a}.Finite) (wr : ∀ a, Q a → G.Writes a ∧ ¬G.IsInit a)
    (step : ∀ a, Q a → ∃ b l, G.rf b l a ∧ Q b) : ∀ a, ¬Q a := by
  intro a ha
  obtain ⟨x,hx,low⟩ := minimal (r := G.Dep) fin
    (fun y hy => adm.noThinAir y (wr y hy).1 (wr y hy).2) ⟨a,ha⟩
  obtain ⟨y,l,h,hy⟩ := step x hx
  exact low y hy (.single (.inr (.inr ⟨l,h⟩)))

end Lachesis.ReadDescent

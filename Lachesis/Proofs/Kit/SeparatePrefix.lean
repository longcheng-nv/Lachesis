import Proofs.Kit.Separate

/-! Safety by comparison with a finite trace of loads, stores and exits.
Only the reference trace must be separated. Off-path code may contain
blocking instructions and unit operations. The restriction of a putative
hang retains the next nonblocking read after a matching prefix. -/
namespace Lachesis.Sep
open Lachesis.Front Lachesis.Exec

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {ref rs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {own : Fin ℓ.nctas × Fin ℓ.nthreads → Loc → Prop} {ro : Loc → Prop}

theorem restrict (sep : Sep (ℓ := ℓ) ref own ro) (pre : ∀ t, rs t <+: ref t) :
    Sep (ℓ := ℓ) rs own ro := by
  have pos (t i k j x) (hm : (i,k,j,x) ∈ positions (rs t)) :=
    (positions_prefix (pre t) hm).1
  exact ⟨fun t r hr => sep.units t r ((pre t).subset hr),
    fun t i k j x hm => sep.ev t i k j x (pos _ _ _ _ _ hm),
    fun t i k j f o hm => sep.rd t i k j f o (pos _ _ _ _ _ hm),
    fun t i k j f o hm => sep.wr t i k j f o (pos _ _ _ _ _ hm),
    fun t i k j j' x y hx hy => sep.apart t i k j j' x y (pos _ _ _ _ _ hx)
      (pos _ _ _ _ _ hy), sep.disj,sep.own_ro⟩

/-- Traces with no meetings or issues satisfy both scheduling conditions. -/
theorem runs_of_exit (sep : Sep (ℓ := ℓ) ref own ro)
    (ok : ∀ t, let e := (ℓ.prog d).env t
      ∃ u, Run e e.start (ref t) u ∧ Exited e u) :
    (ℓ.prog d).Runs ref ∧ (ℓ.prog d).Complete ref := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro t
    obtain ⟨u,run,_⟩ := ok t
    exact ⟨u,run⟩
  · intro t i k j l x ins meet
    rcases sep.ev t i k j _ (ownAt_mem meet) with eq|⟨_,_,⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩⟩ <;> cases eq
  · intro t i j r issue
    rcases sep.ev t i 0 j _ (ownAt_mem issue) with eq|⟨_,_,⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩⟩ <;> cases eq
  · rintro t i c ⟨r,j,issue,_⟩
    rcases sep.ev t i 0 j _ (ownAt_mem issue) with eq|⟨_,_,⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩⟩ <;> cases eq
  · intro t
    obtain ⟨u,run,exit⟩ := ok t
    exact ⟨u,run,.inl exit⟩

/-- Every nonblocking stage-zero access following a matching prefix is present. -/
def Visible {ℓ : KLaunch} (ref rs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) : Prop :=
  ∀ t i j fp (o : Op Empty .thread),
    (rs t).take i = (ref t).take i →
    (i,0,j,Ev.acc ⟨fp,o⟩) ∈ positions (rs t) → o.blocks = false →
    ∃ r, G.ev r = .own t (t,i) 0 (.acc ⟨fp,o⟩)

theorem visible_of_hang (sep : Sep (ℓ := ℓ) ref own ro)
    (ex : (ℓ.prog d).Executes rs G) {D : E → Prop} (hang : G.HangAt D)
    {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {r // D r}}
    (restriction : G.RestrictsTo D H) : Visible (ℓ := ℓ) ref rs H := by
  intro t i j fp o prev hm nb
  obtain ⟨r,he⟩ := ex.own_event (ownAt_of_mem hm)
  have dr : D r := by
    by_contra nr
    obtain ⟨b,⟨⟨u,z,k,x,hb⟩,_,block,_⟩,same|before⟩ :=
      hang.2.2.2.1 r ⟨_,_,_,_,he⟩ nr
    · subst b
      simp [Exec.blocks,Exec.acc?,he,nb] at block
    · obtain ⟨name,_,_,hn,_⟩ := ex.upTo
      obtain ⟨idx,slot,rfl,_,event⟩ := Prog.own_name hn hb
      obtain ⟨rfl,lt⟩ := ex.upTo.po_at before hb he
      have low : idx < i := by omega
      have early : ownAt (ref) u idx k slot = some x := by
        unfold ownAt at event ⊢
        have eq := congrArg (fun xs : List (StepOut Loc) => xs[idx]?) prev
        simp only [List.getElem?_take_of_lt low] at eq
        rw [← eq]
        exact event
      rcases sep.ev u idx k slot x (ownAt_mem (runs := ref) (t := u) early) with
        rfl|⟨_,_,⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩⟩ <;>
        simp [Exec.blocks,Exec.acc?,hb,Op.mapR,Op.blocks] at block
  refine ⟨⟨r,dr⟩,?_⟩
  have he' := (restriction.1 ⟨r,dr⟩).trans he
  cases hx : H.ev ⟨r,dr⟩ <;> rw [hx] at he' <;> simp [Event.mapE] at he'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he'
  rfl

/-- A comparison proof for arbitrary admitted restrictions suffices for safety.
The reference bound is independent of the actual prefix and graph. -/
theorem safe_of_reference (sep : Sep (ℓ := ℓ) ref own ro) {n : Nat}
    (bound : ∀ t, (ref t).length ≤ n) (init : ∀ l, ro l → ℓ.init d l ≠ .leftover)
    (compare : ∀ rs, (ℓ.prog d).Runs rs →
      ∀ (F : Type) (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) F),
      (ℓ.prog d).ExecutesUpTo rs X → X.Admitted → Visible (ℓ := ℓ) ref rs X →
      (∀ t, rs t <+: ref t) ∧ ¬(ℓ.prog d).Stuck rs) : (ℓ.prog d).Safe := by
  refine ⟨?_,⟨n,?_⟩,?_⟩
  · rintro ⟨rs,hr,st,F,X,ex,adm⟩
    exact (compare rs hr F X ex.upTo adm
      (fun _ _ _ _ _ _ hm _ => ex.own_event (ownAt_of_mem hm))).2 st
  · intro rs hr F X ex adm
    have pre := (compare rs hr F X ex.upTo adm
      (fun _ _ _ _ _ _ hm _ => ex.own_event (ownAt_of_mem hm))).1
    have nf := (Sep.safe ex (sep.restrict pre) adm init (fun _ _ _ h => .inl h)).1
    exact ⟨fun t => (pre t).length_le.trans (bound t),fun bad => nf (.inl bad),fun _ => nf⟩
  · rintro ⟨rs,hr,F,X,D,ex,hang,_⟩
    obtain ⟨H,res,adm,_⟩ := hang.2.2.2.2.2
    have seen := sep.visible_of_hang ex hang res
    have pre := (compare rs hr _ H (ex.performs hang.2.1 res) adm seen).1
    have sub := sep.restrict pre
    exact calm_not_hang sub.units
      (fun t i k j fp o hm => (sub.ev t i k j _ hm).blocks fp o rfl) ex D hang

end Lachesis.Sep

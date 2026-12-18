import Proofs.Kit.Realizable.Exhaust
import Proofs.Kit.Realizable.Front.LayoutFacts

/-! A progress test on ranked cuts. No caller-supplied execution graph
or assumption of safety is needed for the alternative. A maximal cut is
taken only after the possibility of an arbitrarily long cut is split off. -/
namespace Lachesis.Realizable
open Front Exec List
open Finish (Th)
variable {ℓ : KLaunch} {d : KDecoded}

/-- A live instruction without any valid successor in an answered prefix. -/
def Disabled (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ p : Prefix ℓ d, Answers p.full ∧ ∃ t, ¬Exited ((ℓ.prog d).env t) (p.s t) ∧
    ∀ r z, ¬Valid ((ℓ.prog d).env t) (p.s t) r z

theorem Disabled.undefined (h : Disabled ℓ d) : (ℓ.prog d).Undefined := by
  obtain ⟨p,ok,t,live,off⟩ := h
  obtain ⟨hr,E,G,hx,ha⟩ := p.sound ok
  exact ⟨p.rs,hr,⟨t,p.s t,p.run t,live,off⟩,E,G,hx,ha⟩

theorem Stuck.hangs (h : Stuck ℓ d) : (ℓ.prog d).Hangs := by
  obtain ⟨p,stop,ok,stopped,each⟩ := h
  exact p.at_stops stop ok stopped each

/-- A single live cut can always be extended unless there is a
witness of a disabled instruction or a jointly blocked prefix. -/
theorem advance {text : String} (hd : decodeKernelText text = .ok d)
    (h1 : d.cluster = (1,1,1)) (hp : d.paired = false) (hc : Counts ℓ d) (hm : Elements ℓ)
    (a : Cut ℓ d) (live : ∃ t, ¬Exited ((ℓ.prog d).env t) (a.s t)) :
    Grows a ∨ Disabled ℓ d ∨ Stuck ℓ d := by
  by_cases no : Grows a
  · exact .inl no
  right
  by_cases bad : Disabled ℓ d
  · exact .inl bad
  right
  have geo := Layout.facts hd hm h1 hp
  have stepAt (p : Prefix ℓ d) (ok : Answers p.full) (t : Th ℓ)
      (on_ : ¬Exited ((ℓ.prog d).env t) (p.s t)) :
      ∃ r z, Valid ((ℓ.prog d).env t) (p.s t) r z := by
    by_contra! off
    exact bad ⟨p,ok,t,on_,off⟩
  have choices := stepAt a.toPrefix a.ok
  have active : ∀ u g i, ((ℓ.prog d).env u).code[(a.s u).pc]? = some (g,i) →
      g.eval ((ℓ.prog d).env u) (a.s u) = some true ∧ independent i = false := by
    intro u g i line
    obtain ⟨r,z,hv⟩ := choices u (by unfold Exited; rw [line]; simp)
    have notOrd : ¬(g.eval ((ℓ.prog d).env u) (a.s u) = some false ∨ independent i) :=
      fun h => no (ordinary geo a line h hv)
    unfold Valid at hv
    rw [line] at hv
    rcases post_of_step hv with ⟨on_,_⟩ | ⟨off,_⟩
    · exact ⟨on_,Bool.eq_false_iff.mpr fun h => notOrd (.inr h)⟩
    · exact (notOrd (.inl off)).elim
  rcases waiting hd geo hc a (fun w hw b hb => no ⟨b,w.longer hw b hb⟩)
    choices active live with ⟨p,ok,u,live',fault⟩ | h
  · obtain ⟨r,s,hv⟩ := stepAt p ok u live'
    unfold Valid at hv
    split at hv
    · obtain ⟨_,h⟩ := hv
      simp [step,fault] at h
    · exact hv.elim
  · exact h

/-- Every fuel bound has a checkable obstruction or an all-exited cut.
Only the constructed ranked cuts, not all candidate executions, matter. -/
theorem frontier {text : String} (hd : decodeKernelText text = .ok d)
    (h1 : d.cluster = (1,1,1)) (hp : d.paired = false) (hc : Counts ℓ d) (hm : Elements ℓ)
    (fuel : Nat) :
    Disabled ℓ d ∨ Stuck ℓ d ∨ (∃ a : Cut ℓ d, ∃ t, fuel < (a.rs t).length) ∨
      ∃ a : Cut ℓ d, ∀ t, Exited ((ℓ.prog d).env t) (a.s t) := by
  by_cases over : ∃ a : Cut ℓ d, ∃ t, fuel < (a.rs t).length
  · exact .inr (.inr (.inl over))
  have bound (a : Cut ℓ d) (t) : (a.rs t).length ≤ fuel :=
    Nat.le_of_not_gt (fun lt => over ⟨a,t,lt⟩)
  obtain ⟨a,largest⟩ := longest (fun a : Cut ℓ d => a.rs) (initial ℓ d) ⟨fuel,bound⟩
  by_cases live : ∃ t, ¬Exited ((ℓ.prog d).env t) (a.s t)
  · rcases advance hd h1 hp hc hm a live with ⟨b,hb,u,lt⟩|bad|stalled
    · exact False.elim ((not_lt_of_ge (largest b))
        (Finset.sum_lt_sum (fun j _ => (hb j).length_le) ⟨u,Finset.mem_univ _,lt⟩))
    · exact .inl bad
    · exact .inr (.inl stalled)
  · push Not at live
    exact .inr (.inr (.inr ⟨a,live⟩))

end Lachesis.Realizable

import Proofs.Kit.Warp.Named
import Proofs.Kit.Barriers.Access.Physical
import Proofs.Kit.Barriers.Trace.Footprints

/-!
# A CTA's named words need no data-layout assumptions

A window can select a byte or cell, never a CTA barrier. Reuse the
step footprint proof. Off the bar instruction its only imprecision
here is the allowance for the unused barrier field of the environment.
-/

namespace Lachesis

open Front Exec.Protocol Prog Flow.Barriers

namespace Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {c : Nat} {b : BarId} {a : E}
  (B : Prefix (ℓ.prog d) runs G) (hr : (ℓ.prog d).Runs runs)

include B hr

theorem Prefix.named (unpaired : d.paired = false) (hi : ¬G.IsInit a) (mem : G.Reads a ∨ G.Writes a) (hit : G.In a (.bar c b)) :
    G.ctaOf a = c ∧ G.strong a ∧ G.proxy a = .generic ∧
      G.IsThread a ∧ (G.Writes a → ∃ u, G.upd? a = some u ∧ contribution u) := by
  obtain ⟨name,_,_,hn,_⟩ := B.events
  cases he : G.ev a with
  | init => exact (hi ⟨_,_,he⟩).elim
  | unit u y =>
    obtain ⟨t,i,m,j,r,o,_,h,ha,_,eq⟩ := unit_name hn he
    obtain ⟨_,_,hv⟩ := Warp.valid_at (hr.1 t).choose_spec h
    have same := congrArg Access.fp eq
    change y.fp = o.fp at same
    simp only [In,fp,he,same] at hit
    exact ((Warp.named_record unpaired hv).2 ha hit).elim
  | own t rec k x =>
    obtain ⟨n,j,_,_,h⟩ := own_name hn he
    obtain ⟨r,h,ha⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,hv⟩ := Warp.valid_at (hr.1 t).choose_spec h
    cases x with
    | acc y =>
      have inY : Loc.bar c b ∈ y.fp := by simpa [In,fp,he,Ev.fp] using hit
      obtain ⟨hc,_,_,hop⟩ := (Warp.named_record unpaired hv).1 ha inY
      refine ⟨(B.events.own_cta he).trans hc,?_,by rw [proxy,he],⟨_,_,_,_,he⟩,?_⟩
      · rcases hop with ⟨_,_,_,_,eq⟩|⟨_,_,eq⟩ <;> rw [strong,scope?,he,acc?,he] <;>
          simp [eq,Op.mapR,Op.scope?]
      rcases hop with ⟨m,n,w,_,eq⟩|⟨_,_,eq⟩
      · exact fun _ => ⟨.bar m n w,by simp [upd?,acc?,he,eq,Op.mapR],trivial⟩
      simp [Writes,acc?,he,eq,Op.mapR,Op.writes]
    | _ => simp [Reads,Writes,acc?,he] at mem

/-- Every retained named barrier is ready to use in the Plan proof,
independently of any shared-memory invariants or initialization. -/
theorem Located.bar (unpaired : d.paired = false) {p : Fin ℓ.nctas → Plan LocalWord E} {keep : LocalWord → Bool}
    {v : String} (h : Located p G (fun j => LocalWord.fp v j) keep)
    {j : Fin ℓ.nctas} (enabled : keep (.bar b.val))
    (kind : ((p j).mode (.bar b.val)).named)
    (update : ∀ {a}, (p j).Arr (.bar b.val) a → ∃ u, Update G a u) :
    ∃ z, (p j).Word G (.bar b.val) z := by
  obtain ⟨z,hz⟩ := B.initial (.bar j b)
  have atZ : G.In z (.bar j b) := by simp [In,fp,hz]
  have props {a} (ha : G.Reads a) (he : G.SameFp a z) :=
    B.named hr unpaired (by rintro ⟨_,_,hi⟩; simp [Reads,acc?,hi] at ha) (.inl ha) ((he _).mpr atZ)
  refine ⟨z,h.word enabled update ⟨.bar j b,by simp [LocalWord.fp,b.isLt]⟩
    (by simp [fp,hz,LocalWord.fp,b.isLt]) (by simp [Writes,hz]) (by simp [Reads,acc?,hz]) ?_
    ?_ (fun _ ha he _ => ⟨.inl ⟨_,_,hz⟩,(props ha he).2.1,(props ha he).2.2.1⟩)
    (fun _ _ ha he hb hf => same_cta_scope ((props ha he).1.trans (props hb hf).1.symm))⟩
  · rw [wv,hz]
    cases eq : (p j).mode (.bar b.val) <;> rw [eq] at kind <;> first | rfl | cases kind
  rintro a ha ⟨l,al,zl⟩
  simp [In,fp,hz] at zl
  subst l
  by_cases hi : G.IsInit a
  · obtain ⟨_,_,eq⟩ := hi
    simp [In,fp,eq] at al
    subst_vars
    exact .inr (.inl (B.events.init_unique eq hz))
  exact .inr (.inr ((B.named hr unpaired hi (.inr ha) al).2.2.2.2 ha))

end Exec.Protocol

end Lachesis

import Proofs.Kit.Facts

/-! Derive a bytewise reads-from chain for a reset and a finite collection
of atomic updates. The client supplies neither their order nor return
values. External writes may be initial, earlier than the reset, or later
than the update. This only uses the indicated fields of the memory model. -/
namespace Lachesis.AtomicWindow
variable {I : Ids} {E : Type} {G : Exec I E} {fp : List I.Loc} {z : E} {A : List E}

inductive Chain (G : Exec I E) (fp : List I.Loc) : E → List E → Prop
  | nil (p) : Chain G fp p []
  | cons {p a tail} (source : ∀ l ∈ fp, G.rf p l a) (rest : Chain G fp a tail) :
      Chain G fp p (a::tail)

structure Window (G : Exec I E) (fp : List I.Loc) (z : E) (A : List E) : Prop where
  nonempty : fp ≠ []
  reset : G.Writes z ∧ ¬ G.IsInit z ∧ G.fp z = fp
  unique : A.Nodup
  shape : ∀ a ∈ A, G.Writes a ∧ G.Reads a ∧ ¬ G.IsInit a ∧ G.fp a = fp
  prior : ∀ a ∈ A, z ≠ a ∧ G.Cause z a
  together : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.AtomicWith a b
  external : ∀ a ∈ A, ∀ l ∈ fp, ∀ w, G.Writes w → G.In w l → w ≠ z → w ∉ A →
    G.IsInit w ∨ G.Cause w z ∨ G.Cause a w

variable (wf : G.WF) (cc : G.CohCause) (atomic : G.Atomicity) (h : Window G fp z A)

include wf in
private theorem asymm {a b : E} (x : G.co a b) (y : G.co b a) : False := by
  obtain ⟨_,_,l,ha,_⟩ := wf.co_wf _ _ x
  exact wf.co_irrefl a (wf.co_trans _ _ _ x y ⟨l,ha,ha⟩)

include wf cc in
theorem coherent {a b : E} (wa : G.Writes a) (wb : G.Writes b)
    (ol : G.Overlap a b) (ne : a ≠ b) (ca : G.Cause a b) : G.co a b :=
  (wf.co_total _ _ wa wb ol ne).resolve_right fun rev =>
    cc b a (Exec.not_nc_writes wb) (Exec.not_nc_writes wa) (.inr (.inl ⟨wb,wa,rev⟩)) ca

include h in
private theorem overlap {a b : E} (ha : a ∈ A) (hb : b ∈ A) : G.Overlap a b := by
  obtain ⟨l,mem⟩ := List.exists_mem_of_ne_nil _ h.nonempty
  exact ⟨l,by rwa [Exec.In,(h.shape _ ha).2.2.2],by rwa [Exec.In,(h.shape _ hb).2.2.2]⟩

include wf h in
private theorem insert {a : E} {xs : List E} (ha : a ∈ A) (xsA : xs ⊆ A)
    (fresh : a ∉ xs) (sorted : xs.Pairwise G.co) :
    ∃ ys : List E, ys.Perm (a::xs) ∧ ys.Pairwise G.co := by
  induction xs with
  | nil => exact ⟨[a],.refl _,by simp⟩
  | cons b bs ih =>
    have hb := xsA List.mem_cons_self
    have notEq : a ≠ b := fun e => fresh (List.mem_cons.mpr (.inl e))
    have notIn : a ∉ bs := fun m => fresh (List.mem_cons_of_mem _ m)
    obtain ⟨before,ordered⟩ := List.pairwise_cons.mp sorted
    rcases wf.co_total a b (h.shape _ ha).1 (h.shape _ hb).1 (overlap h ha hb) notEq with ab|ba
    · refine ⟨_,.refl _,List.pairwise_cons.mpr ⟨?_,sorted⟩⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ab
      exact wf.co_trans _ _ _ ab (before c hc) (overlap h ha (xsA (List.mem_cons_of_mem _ hc)))
    · obtain ⟨ys,perm,ok⟩ := ih (fun _ m => xsA (List.mem_cons_of_mem _ m)) notIn ordered
      refine ⟨b::ys,(perm.cons b).trans (.swap _ _ _),List.pairwise_cons.mpr ⟨?_,ok⟩⟩
      intro c hc
      rcases List.mem_cons.mp (perm.mem_iff.mp hc) with rfl|hc
      · exact ba
      exact before _ hc

include wf h in
theorem sort : ∃ xs : List E, xs.Perm A ∧ xs.Pairwise G.co := by
  suffices ∀ ys : List E, ys ⊆ A → ys.Nodup → ∃ xs : List E, xs.Perm ys ∧ xs.Pairwise G.co from
    this A (List.Subset.refl _) h.unique
  intro ys
  induction ys with
  | nil => exact fun _ _ => ⟨[],.refl _,by simp⟩
  | cons a ys ih =>
    intro sub nd
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    have sub' : ys ⊆ A := fun _ m => sub (List.mem_cons_of_mem _ m)
    obtain ⟨xs,perm,ok⟩ := ih sub' nd'
    obtain ⟨zs,eq,good⟩ := insert wf h (sub List.mem_cons_self)
      (fun _ m => sub' (perm.mem_iff.mp m)) (fun m => ne (perm.mem_iff.mp m)) ok
    exact ⟨zs,eq.trans (perm.cons _),good⟩

include wf cc atomic h in
private theorem read {a p : E} (ha : a ∈ A) (pred : p = z ∨ p ∈ A)
    (pa : G.co p a) (adj : ∀ w ∈ A, G.co w a → w = p ∨ G.co w p) :
    ∀ l ∈ fp, G.rf p l a := by
  intro l hl
  obtain ⟨wa,ra,ni,fa⟩ := h.shape _ ha
  obtain ⟨w,rf⟩ := wf.rf_total a l ra ni (by rwa [Exec.In,fa])
  obtain ⟨ww,_,hit,_⟩ := wf.rf_wf _ _ _ rf
  obtain ⟨ca,atom⟩ := atomic _ _ _ rf ra wa
  have zw := h.reset.1
  have zl : G.In z l := by rwa [Exec.In,h.reset.2.2]
  have poss : w = z ∨ w ∈ A := by
    by_cases wz : w = z
    · exact .inl wz
    by_cases inside : w ∈ A
    · exact .inr inside
    have no : ¬G.co w z := fun prior => cc a z (Exec.not_nc_writes wa) (Exec.not_nc_writes zw)
      (.inr (.inr ⟨w,l,rf,zl,zw,(h.prior a ha).1.symm,prior⟩)) (h.prior a ha).2
    rcases h.external a ha l hl w ww hit wz inside with init|early|late
    · exact (no (wf.co_init _ _ init ww zw ⟨l,hit,zl⟩ wz)).elim
    · exact (no (coherent wf cc ww zw ⟨l,hit,zl⟩ wz early)).elim
    · exact (cc _ _ (Exec.not_nc_writes ww) (Exec.not_nc_writes wa) (.inl ⟨l,rf⟩) late).elim
  by_cases eq : w = p
  · rwa [←eq]
  rcases pred with rfl|hp
  · rcases poss with same|hw
    · contradiction
    rcases adj w hw ca with same|reverse
    · contradiction
    exact (asymm wf reverse (coherent wf cc h.reset.1 ww ⟨l,zl,hit⟩ (Ne.symm eq) (h.prior _ hw).2)).elim
  have pl : G.In p l := by rwa [Exec.In,(h.shape _ hp).2.2.2]
  have wp : G.co w p := by
    rcases poss with rfl|hw
    · exact coherent wf cc ww (h.shape _ hp).1 ⟨l,hit,pl⟩ eq (h.prior _ hp).2
    exact (adj w hw ca).resolve_left eq
  have ne : p ≠ a := fun e => wf.co_irrefl _ (e ▸ pa)
  exact (atom p (h.shape _ hp).1 pl (Ne.symm eq) ne (h.together p hp a ha ne) ⟨wp,pa⟩).elim

include wf cc atomic h in
theorem serialize : ∃ xs : List E, xs.Perm A ∧ xs.Pairwise G.co ∧ Chain G fp z xs := by
  obtain ⟨xs,perm,order⟩ := sort wf h
  refine ⟨xs,perm,order,?_⟩
  have init : ∀ a ∈ A, G.co z a := by
    intro a ha
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h.nonempty
    exact coherent wf cc h.reset.1 (h.shape a ha).1
      ⟨l,by rwa [Exec.In,h.reset.2.2],by rwa [Exec.In,(h.shape _ ha).2.2.2]⟩
      (h.prior a ha).1 (h.prior a ha).2
  suffices ∀ (ys : List E) (p : E), (p = z ∨ p ∈ A) → ys ⊆ A → ys.Pairwise G.co →
      (∀ a ∈ ys, G.co p a) →
      (∀ w ∈ A, w ∉ ys → w = p ∨ G.co w p) → Chain G fp p ys by
    exact this xs z (.inl rfl) (fun _ m => perm.mem_iff.mp m) order
      (fun _ m => init _ (perm.mem_iff.mp m)) (fun _ m no => (no (perm.mem_iff.mpr m)).elim)
  intro ys
  induction ys with
  | nil => intros; exact .nil _
  | cons a ys ih =>
    intro p pred sub sorted earlier past
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp sorted
    have ha := sub List.mem_cons_self
    have step := earlier a List.mem_cons_self
    refine .cons (read wf cc atomic h ha pred step ?_)
      (ih a (.inr ha) (fun _ m => sub (List.mem_cons_of_mem _ m)) tail front ?_)
    · intro w hw ca
      apply past w hw
      intro inside
      rcases List.mem_cons.mp inside with rfl|hm
      · exact wf.co_irrefl _ ca
      exact asymm wf ca (front w hm)
    · intro w hw outside
      by_cases eq : w = a
      · exact .inl eq
      rcases past w hw (fun m => outside ((List.mem_cons.mp m).resolve_left eq)) with rfl|old
      · exact .inr step
      exact .inr (wf.co_trans _ _ _ old step (overlap h hw ha))

end Lachesis.AtomicWindow

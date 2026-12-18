import Proofs.Kit.Realizable.Front.PollForms
import Lean.Elab.Tactic.Unfold

/-!
# Deriving poll operands from the instruction table

Lookup in the qualifier bag limits the types and spaces. A floating
atomic can only emit an exchange. An integer atomic that can be a CAS
has width four or eight. A parameter store emits only register moves.
-/

namespace Lachesis.Realizable.Reader

open Front

variable {α β : Type}

theorem one_mem {xs : List (String × α)} {a : α} (h : Gets (one xs) (some a)) :
    ∃ s, (s,a) ∈ xs := by
  unfold one at h
  obtain ⟨_,_,h⟩ := gets_bind h
  unfold take? at h
  obtain ⟨_,_,h⟩ := gets_bind h
  split at h
  · obtain ⟨_,_,h⟩ := gets_bind h
    exact ⟨_,Layout.lookup_mem (gets_pure h)⟩
  · cases gets_pure h

theorem need_mem {xs : List (String × α)} {a : α} {what : String} (h : Gets (need what xs) a) :
    ∃ s, (s,a) ∈ xs := by
  unfold need at h
  obtain ⟨_ | b,hb,h⟩ := gets_bind h
  · exact (gets_throw h).elim
  · obtain rfl := gets_pure h
    exact one_mem hb

theorem named_mem {s : String} {t : PTX.Ty} {xs} (h : Gets (tyNamed xs) (s,t)) :
    (s,t) ∈ PTX.types ∧ s ∈ xs := by
  unfold tyNamed at h
  obtain ⟨⟨u,v⟩,hn,h⟩ := gets_bind h
  dsimp only at h
  split at h
  · rename_i he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (gets_pure h)
    obtain ⟨q,hq⟩ := need_mem hn
    obtain ⟨⟨a,b⟩,hab,h⟩ := List.mem_map.mp hq
    obtain ⟨_,e⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨hab,List.contains_iff_mem.mp he⟩
  · exact (gets_throw h).elim

theorem ld_width {t : PTX.Ty} (h : Gets (ty memTys) t) : 0 < t.width / 8 := by
  unfold ty at h
  obtain ⟨⟨s,t'⟩,ht,h⟩ := gets_bind h
  obtain rfl := gets_pure h
  have check : PTX.types.all (fun p => !(memTys.contains p.1) || 0 < p.2.width / 8) := by decide
  obtain ⟨hm,hx⟩ := named_mem ht
  simpa [hx] using List.all_eq_true.mp check (s,t') hm

theorem cas_width {p : String × PTX.Ty} {xs ops} (h : Gets (tyNamed xs) p)
    (ho : atomInts.lookup p.1 = some ops) : p.2.width / 8 = 4 ∨ p.2.width / 8 = 8 := by
  have check : PTX.types.all (fun p =>
      !(atomInts.lookup p.1).isSome || (p.2.width / 8 == 4 || p.2.width / 8 == 8)) := by decide
  simpa [ho] using List.all_eq_true.mp check p (named_mem h).1

theorem window {xs : List (String × Win)} {w} (h : Gets (one xs) w)
    (hw : xs.all (fun p => p.2 != .sp .tmem)) : w.getD .generic ≠ .sp .tmem := by
  cases w with
  | none => decide
  | some w =>
    obtain ⟨s,hs⟩ := one_mem h
    simpa using List.all_eq_true.mp hw (s,w) hs

theorem wide {w ww : Win} {n t} (hw : w ≠ .sp .tmem) (h : Gets (wideOf n t w) ww) :
    ww ≠ .sp .tmem := by
  unfold wideOf at h
  split at h
  · split at h
    all_goals first | obtain rfl := gets_pure h; decide | exact (gets_throw h).elim
  · split at h
    · exact (gets_throw h).elim
    · exact gets_pure h ▸ hw

theorem bind {u : R α} {k : α → Form} (h : ∀ a, Gets u a → Emits (k a)) : Emits (u >>= k) := by
  intro o ho
  obtain ⟨a,ha,hk⟩ := gets_bind ho
  exact h a ha o hk

theorem alu_lines {xs : List α} {f : α → R (Instr Reg)} {ys}
    (h : Gets (xs.mapM f) ys)
    (good : ∀ x i, Gets (f x) i → Raw i) : ∀ i ∈ ys, Raw i := by
  induction xs generalizing ys with
  | nil =>
    rw [List.mapM_nil] at h
    obtain rfl := gets_pure h
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨i,hi,h⟩ := gets_bind h
    obtain ⟨is,his,h⟩ := gets_bind h
    obtain rfl := gets_pure h
    exact List.forall_mem_cons.mpr ⟨good _ _ hi,ih his⟩

/-- Every value a reader can return satisfies `P`. The reader's guards,
matches and binds are opened by `yields`; only the returned tuples remain. -/
def Yields (P : α → Prop) (f : R α) : Prop := ∀ x, Gets f x → P x

theorem yields_bind {P : β → Prop} {u : R α} {k : α → R β} (h : ∀ a, Gets u a → Yields P (k a)) :
    Yields P (u >>= k) := fun o ho => let ⟨a,ha,hk⟩ := gets_bind ho; h a ha o hk

theorem yields_pure {P : α → Prop} {a : α} (h : P a) : Yields P (pure a) := fun _ hx => gets_pure hx ▸ h

theorem yields_throw {P : α → Prop} (e : String) : Yields P (throw e) := fun _ h => (gets_throw h).elim

scoped macro "yields" : tactic => `(tactic|
  repeat' first
  | with_reducible apply yields_bind; intro _ _
  | with_reducible apply yields_pure
  | with_reducible exact yields_throw _
  | dsimp only
  | split)

/-- Neither memory reader can name Tensor Memory. Every element has a byte. -/
theorem access_width {O : Type} {rel : O} {own wins} (hw : wins.all (fun p => p.2 != .sp .tmem)) :
    Yields (fun r : Option String × Strength O × Win × Nat × PTX.Ty =>
      r.2.2.1 ≠ .sp .tmem ∧ 0 < r.2.2.2.2.width / 8) (access rel own wins) := by
  unfold access
  yields
  all_goals exact ⟨window ‹_› hw,ld_width ‹_›⟩

/-- The operations shared by atom, red and cp.reduce: a compare-and-swap takes a 32- or 64-bit type. -/
theorem atomOp_width {fts ftz swaps} : Yields (fun r : PTX.Ty × Nat × AtomOp =>
    r.2.2 = .cas → r.1.width / 8 = 4 ∨ r.1.width / 8 = 8) (atomOp fts ftz swaps) := by
  unfold atomOp
  yields
  all_goals intro h; first | exact cas_width ‹_› ‹_› | cases h

/-- The qualifiers shared by atom and red name no Tensor Memory. -/
theorem atomic_width {sems fts swaps} :
    Yields (fun r : Strength (Rd × Wr) × Win × PTX.Ty × Nat × AtomOp => r.2.1 ≠ .sp .tmem ∧
      (r.2.2.2.2 = .cas → r.2.2.1.width / 8 = 4 ∨ r.2.2.1.width / 8 = 8)) (atomic sems fts swaps) := by
  unfold atomic
  yields
  all_goals exact ⟨window ‹_› (by decide),atomOp_width _ ‹_›⟩

theorem load_safe : Emits ld := by
  unfold ld
  apply skip; intro _
  apply skip; intro _
  apply bind; rintro ⟨sem,s,w,n,t⟩ ht
  obtain ⟨hw',pos⟩ := access_width (by decide) _ ht
  dsimp only
  repeat' first
    | with_reducible apply guarded
    | with_reducible apply bind (u := wideOf _ _ _); intro ww hww
    | with_reducible apply skip; intro x
  apply returns
  have good := wide hw' (by assumption)
  simp only [Output,List.forall_mem_cons]
  constructor
  · split <;> simp [Raw,good,pos]
  · split_ifs <;> simp [Raw]

theorem atom_safe : Emits atom := by
  unfold atom
  apply bind; rintro ⟨s,w,t,k,op⟩ ht
  obtain ⟨hw,hk⟩ := atomic_width _ ht
  dsimp only at hw hk
  repeat' first
    | with_reducible apply skip; intro x
    | with_reducible apply branches
  all_goals apply returns; cases op <;> simp_all [Output,Raw]

theorem mapped {xs : List α} {f : α → R (Instr Reg)}
    (good : ∀ x i, Gets (f x) i → Raw i) :
    Emits (xs.mapM f >>= fun ys => pure (.ins ys)) :=
  bind (fun _ h => returns (alu_lines h good))

theorem store_safe : Emits st := by
  unfold st
  repeat' first
    | with_reducible apply guarded
    | with_reducible apply branches
    | with_reducible exact failed
    | with_reducible apply mapped; intro x i h
    | with_reducible apply skip; intro x
    | with_reducible apply returns; simp [Output,Raw]
    | dsimp only
    | split
  all_goals
    rename_i h
    obtain ⟨_,_,h⟩ := gets_bind h
    obtain ⟨_,_,h⟩ := gets_bind h
    obtain rfl := gets_pure h
    exact True.intro

/-! ## The instruction table supplies no other source of a loop

After the qualifier-sensitive entries have been checked, it suffices
to inspect the final constructors returned by the other readers. -/

theorem checked_tc {f : Form} (h : Emits f) : Emits (tc f) := by
  unfold tc
  exact skip (fun _ => h)

private theorem query_safe : Emits clcQuery := by
  unfold clcQuery
  simp only [pure_bind]
  checkForms

/-- A call's lines, the CUDA runtime's (`Front.runtime`, D-RT), are raw. -/
private theorem runtime_raw {f : String} {is : List (Instr Reg)} (h : runtime.lookup f = some is) :
    ∀ i ∈ is, Raw i := by
  unfold runtime at h
  simp only [List.lookup] at h
  split at h
  · cases h; simp
  · split at h
    · cases h; simp [Raw]
    · cases h

set_option maxHeartbeats 6000000 in
theorem table_ok : ∀ p ∈ table, Emits p.2 := by
  simp only [table,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.forall_mem_cons,
    load_safe,atom_safe,store_safe,refused,mov_safe,query_safe,true_and]
  repeat' apply And.intro
  all_goals try with_reducible exact List.forall_mem_nil _
  all_goals try with_reducible apply checked_tc
  all_goals try with_reducible exact tcMma_safe
  all_goals
    -- Unfold the reader named by this table entry, once, exposing its binds.
    run_tac
      let .app _ f ← Lean.Elab.Tactic.getMainTarget | throwError "expected a form"
      let .const reader _ := f.getAppFn | throwError "expected a named reader"
      Lean.Elab.Tactic.unfoldTarget reader
    checkForms
  all_goals first
    | exact alu_safe _ _ _ | exact flt_safe _ _ _ | exact compare_safe _ _ _ _ | exact mixed_safe _ _ _
    | exact runtime_raw (by assumption)
    | (unfold packedBinary16; checkForms)
    | (unfold prefetchMap; checkForms)
    | (rintro _ _ _ (rfl | rfl | rfl) <;> trivial)

end Lachesis.Realizable.Reader

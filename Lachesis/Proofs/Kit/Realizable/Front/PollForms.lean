import Proofs.Kit.Realizable.Front.LayoutDecode

/-!
# Operand guarantees of the statement reader

Only the load and atomic forms can supply the poll of a numeric loop.
Prove this on the actual table and derive the widths and windows of
those two forms from the qualifier lookups. Other forms are checked by
discarding the results of binds that have no bearing on a return.
-/

namespace Lachesis.Realizable.Reader

open Front

/-- The properties needed of a load or CAS before recognition. No form
itself emits a recognized numeric loop. -/
def Raw : Instr Reg → Prop
  | .ld _ w k .. => w ≠ .sp .tmem ∧ 0 < k
  | .atom _ w k .cas .. => w ≠ .sp .tmem ∧ (k = 4 ∨ k = 8)
  | .spin .. | .casSpin .. => False
  | _ => True

def Output : Out → Prop
  | .ins xs => ∀ i ∈ xs, Raw i
  | _ => True

def Gets {α : Type} (f : R α) (x : α) : Prop :=
  ∃ env s d s' d', ((f.run env).run s).run d = .ok ((x,s'),d')

variable {α β : Type} {u : R α} {f : α → R β} {x : β}

theorem gets_bind (h : Gets (u >>= f) x) : ∃ y, Gets u y ∧ Gets (f y) x := by
  obtain ⟨env,s,d,s',d',h⟩ := h
  rw [ReaderT.run_bind,StateT.run_bind,StateT.run_bind] at h
  obtain ⟨⟨⟨y,t⟩,d₀⟩,hu,hf⟩ := Layout.bind_ok.mp h
  exact ⟨y,⟨env,s,d,t,d₀,hu⟩,env,t,d₀,s',d',hf⟩

theorem gets_pure {a : α} {b} (h : Gets (pure a) b) : a = b := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  exact (Prod.mk.inj (Prod.mk.inj (Except.ok.inj h)).1).1

theorem gets_throw {e : String} {a : α} (h : Gets (throw e) a) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  cases h

def Emits (f : Form) : Prop := ∀ o, Gets f o → Output o

theorem skip {k : α → Form} (h : ∀ a, Emits (k a)) : Emits (u >>= k) := by
  intro o ho
  obtain ⟨a,_,ha⟩ := gets_bind ho
  exact h a o ha

theorem returns {o : Out} (h : Output o) : Emits (pure o) := by
  intro x hx
  exact gets_pure hx ▸ h

theorem abort {s : String} : Emits (throw s) := fun _ h => (gets_throw h).elim

theorem refused {s : String} : Emits (refuse s) := abort

theorem guarded {p : Prop} [Decidable p] {u : R Unit} {k : Unit → Form} (h : Emits (k ())) :
    Emits (if p then u >>= k else k ()) := by
  split
  · exact skip (fun _ => h)
  · exact h

theorem branches {p : Prop} [Decidable p] {a b : Form} (h : Emits a) (g : Emits b) :
    Emits (if p then a else b) := by split <;> assumption

theorem failed {k : α → Form} {e : String} : Emits ((throw e : R α) >>= k) := by
  intro o ho
  obtain ⟨_,h,_⟩ := gets_bind ho
  exact (gets_throw h).elim

scoped macro "checkForms" : tactic => `(tactic|
  repeat' first
  | with_reducible apply guarded
  | with_reducible apply branches
  | with_reducible exact failed
  | with_reducible apply skip; intro x
  | with_reducible apply returns; (try split_ifs) <;> simp [Output,Raw]
  | with_reducible exact refused
  | with_reducible exact abort
  | dsimp only
  | split)

theorem alu_safe (o dt sts) : Emits (alu o dt sts) := by
  unfold alu
  checkForms

theorem mixed_safe (o e m) : Emits (mixed o e m) := by
  unfold mixed
  checkForms
  all_goals rintro _ (⟨_, _, _, rfl⟩ | rfl) <;> trivial

theorem flt_safe (o s t) : Emits (fltBin o s t) := by
  unfold fltBin
  checkForms
  all_goals first | exact alu_safe _ _ _ | exact mixed_safe _ _ _

theorem compare_safe (st v d pred) : Emits (Front.compare st v d pred) := by
  unfold Front.compare
  checkForms
  unfold packedBinary16
  checkForms

theorem mov_safe : Emits mov := by
  unfold mov
  checkForms

theorem tcMma_safe : Emits tcMma := by
  unfold tcMma
  checkForms

end Lachesis.Realizable.Reader

import Proofs.Kit.BytePhase
import Model.Model

/-!
A successful wait on one count-one byte barrier in an admitted graph.
Recover the observed prefix from reads-from and No Thin Air. No serialization
or reads-from path to the wait is supplied by a caller. The application
identifies the object footprint, the writes and the transaction budget.
-/
namespace Lachesis.BytePhase

open Relation
variable {I : Ids} {E : Type} {G : Exec I E}

/-- The object footprint, its update events and their amounts. Other writes
    of object values overlapping this phase can only supply the fresh state. -/
structure ObjectPhase (G : Exec I E) where
  fp : List I.Loc
  updates : List E
  missing : List Action
  act : E → Action
  total : Nat
  once : arrivals (updates.map act ++ missing) = 1
  budget : bytes (updates.map act ++ missing) = total
  fit : total < 2^20
  owners : ∀ w l, G.Writes w → l ∈ fp → G.In w l → (G.wv w).obj →
    w ∈ updates ∨ G.wv w = .mbar (.fresh 1)
  shape : ∀ w ∈ updates, G.Reads w ∧ G.Writes w ∧ ¬ G.IsInit w ∧ G.obj w ∧ G.fp w = fp ∧
    G.wv w = (Upd.mbStep (act w).arr ((act w).delta total) (G.rv w)).getD (G.rv w)

private theorem total_eq {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem totals {xs ys : List Action} (h : xs.Perm ys) :
    arrivals xs = arrivals ys ∧ bytes xs = bytes ys :=
  ⟨total_eq (h.map Action.arr), total_eq (h.map Action.size)⟩

def Edge (G : Exec I E) (w r : E) := (∃ l, G.rf w l r) ∧ G.AtomicWith w r

private theorem snoc (T : Nat) (v : Val) (xs : List Action) (a : Action) :
    run T v (xs ++ [a]) =
      (run T v xs).bind (Upd.mbStep a.arr (a.delta T)) := by
  induction xs generalizing v with
  | nil => simp [run]
  | cons x xs ih => simp [run, ih, Option.bind_assoc]

private theorem source (h : G.Admitted) {r : E} (rd : G.Reads r) (ni : ¬ G.IsInit r)
    (obj : (G.rv r).obj) :
    ∃ w l, G.rf w l r ∧ (G.wv w).obj ∧ G.rv r = G.wv w := by
  have ret := h.wf.rv_wf r rd ni
  apply ret.1
  by_contra miss
  have zero : ∀ w l, G.rf w l r → (G.wv w).obj = false := by
    intro w l rf
    by_contra bad
    exact miss ⟨w,l,rf,by simpa using bad⟩
  obtain ⟨⟨n,eq,_⟩,_⟩ := ret.2 zero
  rw [eq] at obj
  contradiction

private theorem old_obj (a : Action) (t : Nat) (v : Val)
    (h : ((Upd.mbStep a.arr (a.delta t) v).getD v).obj) : v.obj := by
  cases v <;> first | rfl | exact h

variable (P : ObjectPhase G)

private theorem extend {w : E} (hw : w ∈ P.updates) {xs rest : List E}
    (perm : ((xs ++ [w]) ++ rest).Perm P.updates)
    (prev : run P.total (.mbar (.fresh 1)) (xs.map P.act) = some (G.rv w)) :
    run P.total (.mbar (.fresh 1)) ((xs ++ [w]).map P.act) = some (G.wv w) := by
  have perm' := (perm.map P.act).append_right P.missing
  rw [List.map_append,List.append_assoc] at perm'
  have ok := run_prefix perm' P.once P.budget P.fit
  rw [List.map_append, List.map_singleton, snoc,prev,Option.bind_some] at ok ⊢
  rw [(P.shape w hw).2.2.2.2.2, ok]
  rfl

private theorem recover (h : G.Admitted) (remaining : List E) (seen : List E)
    (pool : (remaining ++ seen).Perm P.updates) (r : E)
    (read : G.Reads r) (ni : ¬G.IsInit r) (ob : G.obj r) (fp : G.fp r = P.fp)
    (value : (G.rv r).obj)
    (later : ∀ y ∈ seen, r = y ∨ TransGen (Edge G) r y) :
    ∃ pre tail : List E, (pre ++ tail).Perm remaining ∧
      run P.total (.mbar (.fresh 1)) (pre.map P.act) = some (G.rv r) ∧
      ∀ w ∈ pre, TransGen (Edge G) w r := by
  classical
  obtain ⟨w,l,rf,obj,eq⟩ := source h read ni value
  obtain ⟨wr,_,il,rl⟩ := h.wf.rf_wf _ _ _ rf
  have mem : l ∈ P.fp := by rw [← fp]; exact rl
  rcases P.owners w l wr mem il obj with update | seed
  · obtain ⟨rd,_,nw,ow,fw,up⟩ := P.shape w update
    have edge : Edge G w r := ⟨⟨l,rf⟩,.inr ⟨ow,ob,by simp [Exec.SameFp,Exec.In,fw,fp]⟩⟩
    have fresh : w ∉ seen := by
      intro hit
      have cyc : TransGen (Edge G) w w := by
        rcases later w hit with e | p
        · subst r; exact .single edge
        · exact .head edge p
      exact h.noThinAir w wr nw (TransGen.mono (fun _ _ e => .inr (.inr e.1)) _ _ cyc)
    have hw : w ∈ remaining := (List.mem_append.mp (pool.mem_iff.mpr update)).resolve_right fresh
    have peel := List.perm_cons_erase hw
    have sub : (remaining.erase w ++ w :: seen).Perm P.updates :=
      List.perm_middle.trans ((peel.symm.append_right seen).trans pool)
    have next : ∀ y ∈ w :: seen, w = y ∨ TransGen (Edge G) w y := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hit
      · exact .inl rfl
      rcases later y hit with rfl|path
      · exact .inr (.single edge)
      · exact .inr (.head edge path)
    have vr : (G.rv w).obj := old_obj (P.act w) P.total _ (by rw [← up]; exact obj)
    obtain ⟨pre,tail,parts,prev,chain⟩ := recover h (remaining.erase w) (w::seen) sub w rd nw ow fw vr next
    have parts' : ((pre ++ [w]) ++ tail).Perm remaining := by
      rw [List.append_assoc,List.singleton_append]
      exact List.perm_middle.trans ((parts.cons w).trans peel.symm)
    have whole : ((pre ++ [w]) ++ (tail ++ seen)).Perm P.updates := by
      rw [← List.append_assoc]
      exact (parts'.append_right seen).trans pool
    refine ⟨pre ++ [w],tail,parts',by rw [eq]; exact extend P update whole prev,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hit|hit
    · exact .tail (chain x hit) edge
    · obtain rfl := List.mem_singleton.mp hit
      exact .single edge
  · exact ⟨[],remaining,.refl _,by simp [run,eq,seed],by simp⟩
termination_by remaining.length
decreasing_by
  classical
  have := List.length_pos_of_mem hw
  rw [List.length_erase_of_mem hw]
  omega

/-- Every update reaches an observation of a completed phase. Holds also
    for an arbitrary successful odd-parity observation of a fresh phase. -/
theorem observed (h : G.Admitted) {r : E} (rd : G.Reads r) (ni : ¬G.IsInit r)
    (ob : G.obj r) (fp : G.fp r = P.fp) {s : MbState}
    (value : G.rv r = .mbar s) (advanced : s.phase ≠ 0) :
    s = ⟨1,1,1,0⟩ ∧ P.missing = [] ∧ ∀ w ∈ P.updates, TransGen (Edge G) w r := by
  obtain ⟨pre,tail,perm,prev,chain⟩ :=
    recover P h P.updates [] (by simp) r rd ni ob fp (by rw [value]; rfl) (by simp)
  have p := (perm.map P.act).append_right P.missing
  rw [List.map_append,List.append_assoc] at p
  have exactRun := run_prefix p P.once P.budget P.fit
  rw [prev,value] at exactRun
  have state := Val.mbar.inj (Option.some.inj exactRun)
  have done : tail.map P.act ++ P.missing = [] := by
    by_contra ne
    rw [state] at advanced
    simp [snapshot,ne] at advanced
  rw [done] at state
  obtain ⟨nil,miss⟩ := List.append_eq_nil_iff.mp done
  have := List.map_eq_nil_iff.mp nil
  subst tail
  rw [List.append_nil] at perm
  exact ⟨by simpa [snapshot] using state,miss,fun w hw => chain w (perm.mem_iff.mpr hw)⟩

end Lachesis.BytePhase

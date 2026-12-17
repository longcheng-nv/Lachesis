import Proofs.Kit.Step

/-! Recover nonfaulting exits from the usual completion judgment for a
    syntactically checked fragment. A failed warp meeting leaves the PC
    at the offending instruction, where no further step can be taken. -/
namespace Lachesis.Returned

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {R L : Type} [DecidableEq R] {e : Env R L} {s u : TState R}
  {r : StepOut L} {rs : List (StepOut L)}

def supported : Instr R → Bool
  | .ld .. | .ldNc .. | .alu .. | .mapa .. | .arrive .. | .atom .. | .vote ..
  | .redux .. | .waitLoop _ _ _ _ _ _ [] _ _ _ | .shfl .. | .stAsync .. | .st ..
  | .red .. | .mbInit .. | .bar .. | .cluArrive .. | .cluWait | .fence ..
  | .bra .. | .exit => true
  | _ => false

private theorem fold_ok (ds : List R) (cs : List (Val × Nat)) (s : TState R) :
    ((ds.zip cs).foldl (fun t (d,_,n) => t.set d n) s).fault = s.fault := by
  induction ds generalizing cs s with
  | nil => rfl
  | cons d ds ih =>
    cases cs with
    | nil => rfl
    | cons c cs => exact ih cs (s.set d c.2)

private theorem step_ok {i : Instr R} {c : Choice i}
    (hi : supported i = true) (hf : s.fault = false)
    (st : Instr.step e s i c = some (r,u)) :
    u.fault = false ∨ u.pc = s.pc := by
  unfold supported at hi
  split at hi <;> try contradiction
  all_goals
    simp only [Instr.step,loadStep,iter,runBody,meetStep,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq,Option.pure_def,Prod.mk.injEq] at st
    casesm* (∃ _, _), (_ ∧ _)
    try subst_vars
    try solve | left; exact (fold_ok _ _ _).trans hf
    try solve | simp [TState.adv,TState.set,hf]
  all_goals
    rename_i eq
    split at eq <;> simp only [Prod.mk.injEq] at eq <;> obtain ⟨_,rfl⟩ := eq
    all_goals try solve | simp [TState.adv,TState.set,hf]
  all_goals
    generalize choice : c.1 _ = z
    cases z <;> simp [TState.adv,TState.set,hf]

theorem exited (hc : ∀ z ∈ e.code, supported z.2 = true) (path : Run e s rs u)
    (hf : s.fault = false) (done : Exited e u) : u.fault = false := by
  induction rs generalizing s with
  | nil => exact (show u = s from path).symm ▸ hf
  | cons x xs ih =>
    obtain ⟨v,st,tail⟩ := path
    unfold Valid at st
    split at st
    · rename_i g i line
      rcases post_of_step st with ⟨_,_,go⟩|⟨_,_,rfl⟩
      · rcases step_ok (hc (g,i) (List.mem_iff_getElem?.mpr ⟨_,line⟩)) hf go with ok|bad
        · exact ih tail ok
        · have eq : e.code[v.pc]? = some (g,i) := by rw [bad,line]
          cases xs with
          | nil =>
            have same : u = v := tail
            simp [Exited,same,eq] at done
          | cons x xs =>
            obtain ⟨_,next,_⟩ := (show ∃ v', Valid e v x v' ∧ Run e v' xs u from tail)
            have ok : v.fault = false := by
              unfold Valid at next
              rw [eq] at next
              obtain ⟨_,step'⟩ := next
              by_contra h
              simp [step,h] at step'
            exact ih tail ok
      · exact ih tail hf
    · contradiction

variable {Th Cta Clu : Type} {P : Prog Th Cta Clu L R}
  {runs : Th → List (StepOut L)}

theorem finished [Inhabited Cta] [Inhabited Clu] [Inhabited L] (hc : ∀ t, ∀ z ∈ (P.env t).code, supported z.2 = true)
    (done : P.Complete runs) (t : Th) :
    ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ Exited (P.env t) s ∧ s.fault = false := by
  classical
  have no : ∀ t, (P.env t).NoCancel := by
    intro a g x y z h
    exact Bool.false_ne_true (hc a _ h)
  obtain ⟨s,run,exit⟩ := done.run (done.not_cancels no) t
  exact ⟨s,run,exit,exited (hc t) run rfl exit⟩

end Lachesis.Returned

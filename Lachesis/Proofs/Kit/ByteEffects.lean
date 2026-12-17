import Proofs.Kit.Returned
import Proofs.Kit.Events
import Proofs.Kit.Kit

/-! Byte-level frame rules for memory, synchronization and warp steps.
    A control event may write a meeting word without writing any data byte. -/
namespace Lachesis.ByteEffects
open Front
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def data : Loc → Prop
  | .byte .. | .heap .. => True
  | _ => False

def quiet : Ev Loc → Prop
  | .acc ⟨fp,op⟩ => op.writes = false ∨ ∀ z ∈ fp, ¬data z
  | _ => True

def Frame (r : StepOut Loc) := r.unit = [] ∧ ∀ st ∈ r.own, ∀ x ∈ st, quiet x

variable {R : Type} [DecidableEq R] {e : Env R Loc} {s u : TState R}
  {g : Guard R} {i : Instr R} {r : StepOut Loc}

def control : Instr R → Bool
  | .ld .. | .ldNc .. | .alu .. | .mapa .. | .vote .. | .redux ..
  | .waitLoop _ _ _ _ _ _ [] _ _ _ | .shfl .. | .bar .. | .cluArrive ..
  | .cluWait | .fence .. | .bra .. | .exit => true
  | _ => false

structure PrivateWords (e : Env R Loc) : Prop where
  meet : ∀ x, ¬data (e.meet x)
  bar : ∀ x, ¬data (e.bar x)
  round : ∀ x, ¬data (e.round x)

theorem kernel (cfg : KLaunch) (d : KDecoded) (c t : Nat) :
    PrivateWords (cfg.env d c t) := ⟨fun _ => id,fun _ => id,fun _ => id⟩

/-- Rendezvous and CTA barriers have their own RMWs. None of the
    instructions accepted by control can issue a numeric atomic update. -/
def plain : Ev Loc → Prop
  | .acc ⟨_,.rmw _ (.atom ..) _ _⟩ => False
  | _ => True

def Clean (r : StepOut Loc) := r.unit = [] ∧ ∀ st ∈ r.own, ∀ x ∈ st, quiet x ∧ plain x

theorem clean (pw : PrivateWords e) (line : e.code[s.pc]? = some (g,i))
    (check : control i = true) (v : Valid e s r u) : Clean r := by
  unfold Valid at v
  rw [line] at v
  rcases post_of_step v with ⟨_,c,h⟩|⟨_,rfl,_⟩
  case inr => simp [Clean]
  unfold control at check
  split at check <;> try contradiction
  all_goals
    simp only [Instr.step,loadStep,iter,runBody,meetStep,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    casesm* (∃ _, _), (_ ∧ _)
    try subst_vars
    try solve | simp [Clean,quiet,plain,Op.writes]
  all_goals try solve |
    refine ⟨rfl,?_⟩
    intro st hs x hx
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨Or.inl rfl,trivial⟩
  all_goals
    rename_i eq
    split at eq <;> simp only [Prod.mk.injEq] at eq <;> obtain ⟨rfl,_⟩ := eq
    all_goals simp [Clean,quiet,plain,syncEvs,meetEv,barEvs,pw.meet,pw.bar,pw.round,Op.writes]

theorem frame (pw : PrivateWords e) (line : e.code[s.pc]? = some (g,i))
    (check : control i = true) (v : Valid e s r u) : Frame r := by
  have h := clean pw line check v
  exact ⟨h.1,fun st hs x hx => (h.2 st hs x hx).1⟩

theorem no_write {k j : Nat} {fp : List Loc} {o : Op Empty .thread} {l : Loc}
    (fr : Frame r) (pos : r.own[k]?.bind (·[j]?) = some (.acc ⟨fp,o⟩))
    (wr : o.writes = true) (hl : l ∈ fp) (protectedByte : data l) : False := by
  obtain ⟨st,atK,atJ⟩ := Option.bind_eq_some_iff.mp pos
  have hx := fr.2 st (List.mem_iff_getElem?.mpr ⟨k,atK⟩) _ (List.mem_iff_getElem?.mpr ⟨j,atJ⟩)
  exact (Or.resolve_left hx (by simp [wr])) l hl protectedByte

omit [DecidableEq R] in
theorem locate {sp : Win} {n k m : Nat} {ls : List (List Loc)} {fp : List Loc} {l : Loc}
    (mem : e.elems sp k m n = some ls) (el : fp ∈ ls) (byte : l ∈ fp) :
    ∃ i < m, ∃ j < k, e.locate sp 1 (n + i*k + j) = some l := by
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at mem
  obtain ⟨_,_,outside⟩ := mem
  obtain ⟨i,hi,hfp⟩ := mapM_mem outside fp el
  obtain ⟨j,hj,loc⟩ := mapM_mem hfp l byte
  exact ⟨i,List.mem_range.mp hi,j,List.mem_range.mp hj,loc⟩

end Lachesis.ByteEffects

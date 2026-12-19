import Proofs.Kit.Warp.Sites

/-! Named CTA barrier accesses recovered from own and unit events,
independently of a specific scheduling plan. -/
namespace Lachesis
open Front

namespace Warp

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {c : Nat} {b : BarId}

def windowLoc (l : Loc) := l matches .byte .. | .cell .. | .heap ..

/-- A window reaches only addresses, including the host allocations. -/
theorem located {w : Win} {al n : Nat} {l : Loc}
    (hit : ((ℓ.prog d).env t).locate w al n = some l) :
    windowLoc l := by
  change ℓ.locate d t.1 t.2 w al n = _ at hit
  have variable_loc {v : Vars} {c t : Nat} {s : Space} {p : Nat} (h : v.locate c t s al p = some l) :
      windowLoc l := by
    obtain ⟨_,_,eq⟩ := List.exists_of_findSome?_eq_some h
    split at eq <;> cases eq
    rfl
  have var : (d.vars ℓ.dyn).locateIn (ℓ.clusters d) t.1 t.2 w al n = some l → windowLoc l := by
    intro h
    by_cases hg : w = .generic
    · subst w
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact variable_loc h
    unfold Vars.locateIn at h
    split at h <;> (try split_ifs at h) <;> first | exact absurd rfl hg | exact variable_loc h | (cases h; rfl)
  have alloc : ℓ.allocLoc al n = some l → windowLoc l := by
    intro h
    unfold KLaunch.allocLoc at h
    split at h
    · obtain ⟨k,_,hk⟩ := List.exists_of_findSome?_eq_some h
      cases hA : ℓ.allocs[k]? <;> simp only [hA,Option.bind_none,Option.bind_some,reduceCtorEq] at hk
      split at hk <;> cases hk
      rfl
    cases h
  unfold KLaunch.locate at hit
  split at hit <;> first
    | exact var hit
    | (split at hit
       · cases hit; exact var ‹_›
       · exact alloc hit)

private theorem redirect {e : Env Reg Loc} {s : TState Reg} {i : Instr Reg} {z : Choice i} :
    Instr.step {e with bar := fun _ => e.meet 0} s i z = Instr.step e s i z ∨
      ∃ addr n wait, i = .bar addr n wait := by
  cases i <;> try (left; rfl)
  case bar => exact .inr ⟨_,_,_,rfl⟩
  left
  have eq (body : LoopBody Reg) (s : TState Reg) :
      runBody {e with bar := fun _ => e.meet 0} s body = runBody e s body := by
    induction body generalizing s with
    | nil => rfl
    | cons a tail ih =>
      rcases a with ⟨o,d,src⟩
      simp only [runBody,ih]
      rfl
  simp only [Instr.step,iter,eq]
  rfl

/-- Invert the own and unit records even when the meeting failed.
This proof doesn't need alignment, full warps, or the thread's path. -/
theorem named_record (unpaired : d.paired = false) {s s' : TState Reg} {r : StepOut Loc}
    (hv : Valid ((ℓ.prog d).env t) s r s') :
    (∀ {k j : Nat} {a : Access Loc Empty .thread}, (r.own[k]?).bind (·[j]?) = some (.acc a) → Loc.bar c b ∈ a.fp →
      t.1.val = c ∧ a.fp = [.bar c b] ∧
      (∃ g p n wait, ((ℓ.prog d).env t).code[s.pc]? = some (g,.bar p n wait) ∧
        s.barId ((ℓ.prog d).env t) p = some b) ∧
      ((∃ m n w u, a.op = .rmw (.strong (.relaxed,.release) .cta) (.bar m n w) none u) ∨
        ∃ p v, a.op = .read (.strong .acquire .cta) (.wait (.past p)) v)) ∧
    ∀ {i j : Nat} {a : Access Loc Nat .unit}, (r.unit[i]?).bind (·[j]?) = some a → Loc.bar c b ∉ a.fp := by
  let e := (ℓ.prog d).env t
  unfold Valid at hv
  split at hv
  next g i hc =>
    rcases post_of_step hv with ⟨_,z,h⟩ | ⟨_,rfl,_⟩
    · rcases redirect (e := e) (s := s) (z := z) with eq | ⟨addr,n,wait,rfl⟩
      · have hf := instr_fp (env := {e with bar := fun _ => e.meet 0}) (env_pair unpaired t) (eq.trans h)
        have miss : ∀ wr, ¬Placed {e with bar := fun _ => e.meet 0} i wr (.bar c b) := by
          rintro wr (⟨_,_,_,hit,_⟩|⟨_,he⟩|⟨_,he⟩|he|he)
          · cases located (ℓ := ℓ) (d := d) (t := t) hit
          · simp [e,env_meet] at he
          · simp [e,env_round] at he
          · have hid : Loc.alloc t.1 = .bar c b := Option.some.inj he
            cases hid
          · have hid : Loc.wg t.1 (t.2 / 128) = .bar c b := Option.some.inj he
            cases hid
        constructor
        · intro k j a ha hl
          obtain ⟨_,_,_,_,_,_,he,_⟩ := hf.meetAt miss ha hl
          simp [e,env_meet] at he
        intro u j a ha hl
        obtain ⟨us,hs,ha⟩ := bind_getElem_mem ha
        exact miss _ (hf.1 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? ha) _ hl)
      obtain ⟨mt,u,v⟩ := z
      simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at h
      obtain ⟨id,hid,_,_,_,_,_,_,_,_,_,_,h⟩ := h
      split at h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      · refine ⟨?_,by simp⟩
        intro k j a ha hl
        obtain ⟨st,hs,ha⟩ := bind_getElem_mem ha
        have member := List.mem_of_getElem? hs
        have got := List.mem_of_getElem? ha
        cases wait <;> simp [syncEvs,barEvs,env_meet,env_bar] at member
        · rcases member with rfl|rfl|rfl
          all_goals simp [meetEv] at got
          all_goals subst a; simp at hl
          obtain ⟨h1,h2⟩ := hl; subst c b; simp [hc,hid]
        rcases member with rfl|rfl|rfl|rfl
        all_goals simp [meetEv] at got
        all_goals subst a
        all_goals simp at hl
        all_goals obtain ⟨h1,h2⟩ := hl; subst c b; simp [hc,hid]
      · refine ⟨?_, by simp⟩
        intro k j a ha
        cases k <;> cases j <;> simp [meetEv] at ha
    simp
  next => contradiction

end Warp
end Lachesis

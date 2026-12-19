import Proofs.Kit.ByteChain
import Proofs.Kit.Step
import Proofs.Kit.Events

/-! Invert asynchronous-store and parity-wait steps without a supplied
    memory trace. In a completed execution the blocking event is stage one,
    after the relaxed test at stage zero. -/
namespace Lachesis.AsyncBytes
open BytePhase

variable {L R : Type} [DecidableEq R] {env : Env R L} {s u : TState R} {r : StepOut L}

def store (ls : List (List L)) (xs : List Nat) (lm : List L) (n : Nat) (old : Val) : StepOut L :=
  ⟨[[.issue .storeMb]], [((ls.zip xs).map fun (p,x) =>
     (⟨p,.write .weak (x % 2^32)⟩ : Access L Nat .unit)) ++
     [.signal lm (.mb 0 (-(4*n : Nat) : Int)) old]]⟩

theorem store_step {a m : Src R} {args : List (Src R)}
    (pc : env.code[s.pc]? = some (none,.stAsync a args m)) (v : Valid env s r u) :
    ∃ p q k ls mb xs old,
      s.val env a = some p ∧ s.val env m = some q ∧
      env.rank p = some k ∧ env.rank q = some k ∧ k < env.cluSize ∧
      env.elems .cluster 4 args.length p = some ls ∧ env.mbar .cluster q = some mb ∧
      args.mapM (s.val env) = some xs ∧
      r = store ls xs mb args.length old ∧ u = s.adv := by
  unfold Valid at v
  rw [pc] at v
  rcases post_of_step v with ⟨_,old,h⟩|⟨off,_⟩
  · simp [Instr.step,Option.bind_eq_some_iff] at h
    obtain ⟨_,p,hp,q,hq,k,hk,⟨inside,peer⟩,ls,hl,mb,hm,xs,hx,rfl,rfl⟩ := h
    exact ⟨p,q,k,ls,mb,xs,old,hp,hq,hk,peer,inside,hl,hm,hx,rfl,rfl⟩
  · cases off

def polling (mb : List L) (a b : Val) : StepOut L :=
  ⟨[[.acc ⟨mb,.read (.strong .relaxed .cta) (.test (.parity false)) a⟩],
    [.acc ⟨mb,.read (.strong .acquire .cta) (.wait (.parity false)) b⟩]], []⟩

theorem wait_step {a : Src R} {d : R} {hint : Nat}
    (pc : env.code[s.pc]? = some (none,.waitLoop .acquire .cta d a .parity (.imm 0)
      [] d false (some (.imm hint)))) (v : Valid env s r u) :
    ∃ p mb a' b', s.val env a = some p ∧ env.mbar (.sp .shared) p = some mb ∧
      r = polling mb a' b' := by
  unfold Valid at v
  rw [pc] at v
  rcases post_of_step v with ⟨_,c,h⟩|⟨off,_⟩
  · change Val × Val at c
    obtain ⟨testVal,waitVal⟩ := c
    simp [Instr.step,Option.bind_eq_some_iff,TState.val] at h
    obtain ⟨p,hp,mb,hm,_,_,_,rfl,_⟩ := h
    exact ⟨p,mb,testVal,waitVal,by simpa [TState.val] using hp,hm,rfl⟩
  · cases off

variable {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {E : Type} {P : Prog Th Cta Clu L R}
  {runs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {t : Th} {n : Nat} {fp : List L} {a b : Val}

omit [DecidableEq R] in
/-- Derive the observed state and paths from the wait record and admission.
    This result concerns completed runs. It is not a progress theorem. -/
theorem acquired (ex : P.Executes runs G) (h : G.Admitted)
    (atWait : (runs t)[n]? = some (polling fp a b))
    (phase : ObjectPhase G) (foot : phase.fp = fp) :
    b = .mbar ⟨1,1,1,0⟩ ∧ phase.missing = [] ∧
    ∃ w, G.ev w = .own t (t,n) 1 (.acc ⟨fp,.read (.strong .acquire .cta)
      (.wait (.parity false)) b⟩) ∧ ∀ x ∈ phase.updates, Relation.TransGen (Edge G) x w := by
  have atPos : ownAt runs t n 1 0 = some (.acc ⟨fp,.read (.strong .acquire .cta)
      (.wait (.parity false)) b⟩) := by simp [ownAt,atWait,polling]
  obtain ⟨w,e⟩ := ex.own_event atPos
  have sat := h.waitsSatisfied w ⟨.thread,.read (.strong .acquire .cta)
    (.wait (.parity false)) b⟩ (by simp only [Exec.acc?,e]; rfl) rfl
  change (Cond.eval (.parity false) b == some true) = true at sat
  have value : ∃ s, b = .mbar s ∧ s.phase ≠ 0 := by
    cases b <;> simp [Cond.eval] at sat ⊢
    omega
  obtain ⟨s,rfl,advanced⟩ := value
  obtain ⟨state,done,paths⟩ := observed phase h (r := w)
    (by simp only [Exec.Reads,Exec.acc?,e]; rfl) (by simp [Exec.IsInit,e])
    (by simp only [Exec.obj,Exec.acc?,e]; rfl)
    (by simp [Exec.fp,e,Ev.fp,foot]) (by simp only [Exec.rv,Exec.acc?,e]; rfl) advanced
  exact ⟨by rw [state], done,w,e,paths⟩
end Lachesis.AsyncBytes

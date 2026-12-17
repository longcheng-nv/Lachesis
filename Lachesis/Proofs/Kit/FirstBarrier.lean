import Proofs.Kit.Warp.Named

/-! A full CTA barrier that separates two parts of a program. Other
named barriers, unit work, loops on either side and faulting prefixes
are allowed. We recover arrivals from the reader's actual wait. -/
namespace Lachesis.FirstBarrier
open Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

abbrev Thread (cfg : KLaunch) := Fin cfg.nctas × Fin cfg.nthreads
variable {cfg : KLaunch} {d : KDecoded} {t : Thread cfg} {c q i k j stop : Nat}
  {s u : TState Reg} {r : StepOut Loc} {xs : List (StepOut Loc)}
  {rs : Thread cfg → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread cfg) Nat Nat Loc) E} {a : E}

def line : Guard Reg × Instr Reg := (none,.bar (.imm 0) (.imm 0) true)
/-- A nonzero stop permits a fast path to a suffix that cannot
reenter the region. Only observations strictly before that suffix
can require a wait. Zero disables the bypass. -/
def rule (stop q p : Nat) (z : Guard Reg × Instr Reg) :=
  if p = q then decide (z = line) else
  match z.2 with
  | .bra dst => decide ((if p < q then dst ≤ q ∨ (0 < stop ∧ stop ≤ dst) else q < dst) ∧
      (0 < stop → stop ≤ p → stop ≤ dst))
  | .brx .. => false
  | .exit => decide (q < p)
  | .bar (.imm b) _ _ => decide (b % 2^32 ≠ 0)
  | .bar .. => false
  | _ => true

def check (d : KDecoded) (q : Nat) (stop : Nat := 0) :=
  decide (stop ≤ d.body.length ∧ d.paired = false ∧ d.body[q]? = some line) &&
    (List.range d.body.length).all fun p => d.body.toArray[p]?.any (rule stop q p)

structure Code (d : KDecoded) (q : Nat) (stop : Nat := 0) : Prop where
  bound : stop ≤ d.body.length
  single : d.paired = false
  sync : d.body[q]? = some line
  pass : ∀ p z, d.body[p]? = some z → rule stop q p z = true

theorem certificate (h : check d q stop = true) : Code d q stop := by
  simp only [check, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    List.getElem?_toArray] at h
  refine ⟨h.1.1,h.1.2.1,h.1.2.2,?_⟩
  intro p z hz
  have row := h.2 p (List.getElem?_eq_some_iff.mp hz).choose
  rw [hz] at row
  exact row

private theorem across (code : Code d q stop) (v : Valid ((cfg.prog d).env t) s r u)
    (nf : u.fault = false) :
    ((stop = 0 ∨ u.pc < stop) → s.pc < q → u.pc ≤ q) ∧
    (q ≤ s.pc → q < u.pc) ∧ ((stop = 0 ∨ u.pc < stop) → stop = 0 ∨ s.pc < stop) := by
  obtain ⟨_,g,ins,get,f⟩ := Warp.stepFacts v
  have nxt := f.pc nf
  have test := code.pass s.pc _ get
  by_cases eq : s.pc = q
  · have fetch := get
    change d.body[s.pc]? = _ at fetch
    rw [eq,code.sync] at fetch
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj fetch).symm
    simp [Warp.nextPc,Guard.eval] at nxt
    omega
  simp only [rule,ite_eq_right eq] at test
  unfold Warp.nextPc at nxt
  split at nxt
  · simp only [Option.some.injEq] at nxt
    have h := of_decide_eq_true test
    split at h <;> omega
  · contradiction
  · have bound := code.bound
    have len := (List.getElem?_eq_some_iff.mp code.sync).choose
    have h : q < s.pc := of_decide_eq_true test
    change some d.body.length = _ at nxt
    simp only [Option.some.injEq] at nxt
    omega
  · contradiction
  · simp only [Option.some.injEq] at nxt
    omega
  · contradiction

theorem splitAt {e : Env Reg Loc} (p : Run e s xs u) (idx : xs[i]? = some r) :
    ∃ y z, Run e s (xs.take i) y ∧ Valid e y r z := by
  induction xs generalizing s i with
  | nil => simp at idx
  | cons b tail ih =>
    obtain ⟨v,h,p⟩ := p
    cases i with
    | zero =>
      simp at idx
      subst b
      exact ⟨s,v,rfl,h⟩
    | succ j =>
      obtain ⟨y,z,pre,hv⟩ := ih p (by simpa using idx)
      exact ⟨y,z,⟨_,h,pre⟩,hv⟩

/-- A thread which has advanced past the site really issued the acquire. -/
private theorem inRegion (code : Code d q stop) (p : Run ((cfg.prog d).env t) s xs u)
    (nf : u.fault = false) (inside : stop = 0 ∨ u.pc < stop) : stop = 0 ∨ s.pc < stop := by
  induction xs generalizing s with
  | nil => change u = s at p; exact p ▸ inside
  | cons b tail ih =>
    obtain ⟨v,st,rest⟩ := p
    have ok : v.fault = false := by
      cases tail with
      | nil => change u = v at rest; exact rest ▸ nf
      | cons => obtain ⟨_,step,_⟩ := rest; exact (Warp.stepFacts step).1
    exact (across code st ok).2.2 (ih rest)

theorem waited (code : Code d q stop) (p : Run ((cfg.prog d).env t) s xs u)
    (low : s.pc ≤ q) (high : q < u.pc) (nf : u.fault = false) (inside : stop = 0 ∨ u.pc < stop) :
    ∃ j < xs.length, ∃ b phase v, xs[j]? = some b ∧
      (b.own[3]?.bind (·[0]?)) = some (.acc ⟨[.bar t.1 0],
        .read (.strong .acquire .cta) (.wait (.past phase)) v⟩) := by
  induction xs generalizing s with
  | nil => change u = s at p; subst u; omega
  | cons b tail ih =>
    obtain ⟨v,st,rest⟩ := p
    have ok : v.fault = false := by
      cases tail with
      | nil => change u = v at rest; exact rest ▸ nf
      | cons => obtain ⟨_,step,_⟩ := rest; exact (Warp.stepFacts step).1
    by_cases eq : s.pc = q
    · have fetch : ((cfg.prog d).env t).code[s.pc]? = some line := eq.symm ▸ code.sync
      rcases barSync_step fetch rfl st with ⟨_,_,_,u0,w,_,rfl,_⟩|⟨_,_,_,rfl⟩
      · exact ⟨0,by simp,_,u0.phase,w,rfl,rfl⟩
      · contradiction
    obtain ⟨j,hj,rec,phase,w,idx,acc⟩ := ih rest ((across code st ok).1 (inRegion code rest nf inside) (by omega))
    exact ⟨j+1,by simp [hj],rec,phase,w,by simpa using idx,acc⟩

/-- An access to the named word determines its instruction, even when
the program has other barriers with explicit counts. -/
theorem origin (code : Code d q stop) (st : Valid ((cfg.prog d).env t) s r u)
    {b : Access Loc Empty .thread} (pos : r.own[k]?.bind (·[j]?) = some (.acc b))
    (hit : Loc.bar c 0 ∈ b.fp) : t.1.val = c ∧ s.pc = q := by
  obtain ⟨cta,_,⟨g,p,n,w,get,id⟩,_⟩ := (Warp.named_record code.single st).1 pos hit
  refine ⟨cta,?_⟩
  by_contra ne
  have pass := code.pass _ _ get
  cases p <;> simp [rule,ne] at pass
  simp [TState.barId,TState.val] at id
  exact pass id.2


def Touch (c : Nat) (r : StepOut Loc) :=
  ∃ k j : Nat, ∃ b : Access Loc Empty .thread, r.own[k]?.bind (·[j]?) = some (Ev.acc b) ∧ Loc.bar c 0 ∈ b.fp

private theorem prior (code : Code d q stop) (p : Run ((cfg.prog d).env t) s xs u)
    (nf : u.fault = false) (le : u.pc ≤ q) : s.pc ≤ q ∧ ∀ r ∈ xs, ¬Touch c r := by
  induction xs generalizing s with
  | nil => change u = s at p; subst u; exact ⟨le,by simp⟩
  | cons b tail ih =>
    obtain ⟨v,st,rest⟩ := p
    have ok : v.fault = false := by
      cases tail with
      | nil => change u = v at rest; exact rest ▸ nf
      | cons => obtain ⟨_,step,_⟩ := rest; exact (Warp.stepFacts step).1
    obtain ⟨low,free⟩ := ih rest
    have lt : s.pc < q := Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge low ((across code st ok).2.1 h))
    refine ⟨lt.le,?_⟩
    intro r mem hit
    rcases List.mem_cons.mp mem with rfl | h
    · obtain ⟨_,_,_,pos,h⟩ := hit
      exact lt.ne (origin code st pos h).2
    exact free _ h hit

abbrev count (cfg : KLaunch) := 32 * ((cfg.nthreads+31)/32)
abbrev wt (cfg : KLaunch) (d : KDecoded) (t : Thread cfg) := weight (cfg.env d t.1 t.2)
def Before (cfg : KLaunch) (d : KDecoded) (q : Nat) (t : Thread cfg)
    (xs : List (StepOut Loc)) (i : Nat) :=
  let e := (cfg.prog d).env t
  ∃ s, Run e e.start (xs.take i) s ∧ s.fault = false ∧ s.pc = q

variable {name : E → Name (Thread cfg) Loc}

private theorem classify (code : Code d q stop) (run : (cfg.prog d).Runs rs)
    (hn : ∀ e, (cfg.prog d).evAt rs (name e) = some ((G.ev e).mapE name))
    (ni : ¬ G.IsInit a) (hl : G.In a (.bar c 0)) :
    ∃ t : Thread cfg, t.1.val = c ∧
      ((G.Arrives (.bar c 0) 0 (count cfg) (wt cfg d t) t a ∧
        ∃ i, name a = .own t i 2 0 ∧ Before cfg d q t (rs t) i ∧
          ∃ r, (rs t)[i]? = some r ∧ Touch c r) ∨ ∃ p, G.WaitsOn (.bar c 0) p t a) := by
  cases ev : G.ev a with
  | init l v => exact (ni ⟨_,_,ev⟩).elim
  | unit issuer acc =>
    obtain ⟨t,i,k,j,r,z,_,idx,hp,_,eq⟩ := Prog.unit_name hn ev
    obtain ⟨_,p⟩ := run.1 t
    obtain ⟨_,_,st⟩ := Warp.valid_at p idx
    have hit : Loc.bar c 0 ∈ acc.fp := by simpa [Exec.In,Exec.fp,ev] using hl
    exact ((Warp.named_record code.single st).2 hp ((Access.mk.inj eq).1 ▸ hit)).elim
  | own t rec k x =>
    obtain ⟨i,j,rfl,nm,pos⟩ := Prog.own_name hn ev
    obtain ⟨r,idx,acc⟩ := Option.bind_eq_some_iff.mp pos
    obtain ⟨_,p⟩ := run.1 t
    obtain ⟨s,z,pre,st⟩ := splitAt p idx
    cases x with
    | acc b =>
      have h : Loc.bar c 0 ∈ b.fp := by simpa [Exec.In,Exec.fp,ev,Ev.fp] using hl
      obtain ⟨cta,site⟩ := origin code st acc h
      have before : Before cfg d q t (rs t) i := ⟨s,pre,(Warp.stepFacts st).1,site⟩
      have touch : Touch c r := ⟨_,_,_,acc,h⟩
      have get : ((cfg.prog d).env t).code[s.pc]? = some line := site.symm ▸ code.sync
      refine ⟨t,cta,?_⟩
      rcases barSync_step get rfl st with ⟨_,_,_,u,w,_,rfl,_⟩|⟨_,_,rfl,_⟩
      · rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
          simp [barRec] at acc <;> subst b <;> simp [Warp.env_meet,Warp.env_bar] at h
        · subst c
          exact .inl ⟨⟨_,_,_,ev⟩,_,nm,before,_,idx,touch⟩
        · subst c
          exact .inr ⟨_,_,_,_,ev⟩
      · cases k <;> cases j <;> simp [badRec] at acc
    | meet m o ins =>
      obtain ⟨_,_,_,_,f⟩ := Warp.stepFacts st
      have id := (f.meet m o ins ⟨k,j,acc⟩).2.2.1
      simp [Exec.In,Exec.fp,ev,Ev.fp,id,Warp.env_meet] at hl
    | _ => simp [Exec.In,Exec.fp,ev,Ev.fp] at hl

theorem word (code : Code d q stop) (run : (cfg.prog d).Runs rs)
    (ex : (cfg.prog d).Executes rs G) (c : Fin cfg.nctas) :
    G.BarWord (.bar c 0) c 0 (count cfg) (wt cfg d) (fun _ => 0) := by
  classical
  obtain ⟨name,inj,_,hn,_,cta,_⟩ := id ex
  have ct (t : Thread cfg) : G.cta t = t.1 := by rw [cta]; rfl
  refine ⟨?_,?_,⟨1,fun _ _ _ => Nat.zero_lt_one⟩,?_,fun _ _ _ h => (Nat.lt_irrefl 0 h).elim,
    fun _ _ => weight_pos _,?_⟩
  · rintro w ⟨l,v,ev⟩ hl
    have : Loc.bar c 0 = l := by simpa [Exec.In,Exec.fp,ev] using hl
    subst l
    simp [Exec.wv,ev,ex.initial_value ev,KLaunch.prog,KLaunch.init,Loc.init,Exec.acc?]
  · intro a hl ni
    obtain ⟨t,h,access⟩ := classify code run hn ni hl
    exact ⟨t,(ct t).trans h,access.imp_left And.left⟩
  · intro t a b ha hb _
    have unique {z} (hz : G.Arrives (.bar c 0) 0 (count cfg) (wt cfg d t) t z) :
        ∃ i, name z = .own t i 2 0 ∧ (∃ r, (rs t)[i]? = some r ∧ Touch c r) ∧
          ∀ r ∈ (rs t).take i, ¬Touch c r := by
      obtain ⟨_,_,hit,ni⟩ := Exec.BarWord.arr_ev hz
      obtain ⟨v,_,⟨arr,i,nm,⟨s,p,ok,eq⟩,atI⟩|⟨_,wait⟩⟩ := classify code run hn ni hit
      · obtain rfl := Exec.BarWord.arr_th hz arr
        exact ⟨i,nm,atI,(prior code p ok eq.le).2⟩
      · exact (Exec.BarWord.arr_not_wait hz wait).elim
    obtain ⟨i,na,⟨x,px,hx⟩,fa⟩ := unique ha
    obtain ⟨j,nb,⟨y,py,hy⟩,fb⟩ := unique hb
    rcases Nat.lt_trichotomy i j with lt|rfl|gt
    · exact (fb _ (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt lt,px])) hx).elim
    · exact inj (na.trans nb.symm)
    · exact (fa _ (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt gt,py])) hy).elim
  · unfold count wt
    rw [← weight_sum (ℓ := cfg) (d := d) c]
    refine Finset.sum_nbij' (fun t => t.2) (fun v => (c,v)) (fun _ _ => Finset.mem_univ _)
      (fun v _ => Finset.mem_filter.2 ⟨Finset.mem_univ _,ct _⟩) (fun t ht => ?_)
      (fun _ _ => rfl) (fun t ht => ?_)
    · have h := (Finset.mem_filter.mp ht).2
      rw [ct] at h
      exact Prod.ext (Fin.ext h.symm) rfl
    · have h := (Finset.mem_filter.mp ht).2
      rw [ct] at h
      rw [h]


/-- Every actual ordinary access after the barrier is causally after
all ordinary accesses in the prefix of *each* peer preceding its arrival.
No peer exit, whole-grid completion or schedule is assumed. -/
theorem publish (code : Code d q stop) (run : (cfg.prog d).Runs rs)
    (ex : (cfg.prog d).Executes rs G) (adm : G.Admitted)
    (p : Run ((cfg.prog d).env t) ((cfg.prog d).env t).start xs s)
    (high : q < s.pc) (nf : s.fault = false)
    (sub : xs <+: rs t) (lim : xs.length ≤ i)
    {read : Access Loc Empty .thread} (ev : G.ev a = .own t (t,i) k (.acc read))
    (peer : Thread cfg) (same : peer.1 = t.1)
    (inside : stop = 0 ∨ s.pc < stop := by exact Or.inl rfl) :
    ∃ n, Before cfg d q peer (rs peer) n ∧
      ∀ {j k : Nat} {write : Access Loc Empty .thread} {w : E},
        j < n → G.ev w = .own peer (peer,j) k (.acc write) → G.Cause w a := by
  obtain ⟨m,lt,rec,phase,v,idx,h⟩ := waited code p (Nat.zero_le _) high nf inside
  have pos : ownAt rs t m 3 0 = some (.acc ⟨[.bar t.1 0],
      .read (.strong .acquire .cta) (.wait (.past phase)) v⟩) := by
    unfold ownAt
    obtain ⟨tail,eq⟩ := sub
    rw [← eq,List.getElem?_append_left lt,idx]
    exact h
  obtain ⟨b,eb⟩ := ex.own_event pos
  have wait : G.WaitsOn (.bar t.1 0) phase t b := ⟨_,_,_,eb⟩
  have hw := word code run ex t.1
  obtain ⟨name,_,_,hn,ro,cta,_⟩ := id ex
  have cp : G.cta peer = t.1 := by rw [cta]; exact congrArg Fin.val same
  obtain ⟨arr,ha,_⟩ := hw.arrived adm wait peer cp
  obtain ⟨_,_,hit,ni⟩ := Exec.BarWord.arr_ev ha
  obtain ⟨t',_,⟨arrived,n,nm,before,_⟩|⟨_,bad⟩⟩ := classify code run hn ni hit
  · obtain rfl := Exec.BarWord.arr_th ha arrived
    refine ⟨n,before,?_⟩
    intro j k' write w early ew
    obtain ⟨rec,k0,u,ea⟩ := ha
    obtain ⟨m',slot,rfl,enc,_⟩ := Prog.own_name hn ea
    rw [nm] at enc
    cases enc
    exact hw.publish adm arrived wait (Nat.zero_le _)
      (Exec.CausalPo.ordinary (Prog.po_own ro ew ea (.inl early))
        (by simp [Exec.tcgen05,ew]) (by simp [Exec.tcgen05,ea]))
      (Exec.CausalPo.ordinary (Prog.po_own ro eb ev (.inl (by omega)))
        (by simp [Exec.tcgen05,eb]) (by simp [Exec.tcgen05,ev]))
      (Exec.proxy_own ew) (Exec.proxy_own ev)
  · exact (Exec.BarWord.arr_not_wait ha bad).elim

/-- The named word itself cannot race in any CTA, including in an
incomplete execution with no admission assumption. -/
theorem raceFree (code : Code d q stop) (run : (cfg.prog d).Runs rs)
    (ex : (cfg.prog d).Executes rs G) (c : Fin cfg.nctas) : ¬G.RaceAt (.bar c 0) := by
  rintro ⟨a,b,_,_,_,ai,bi,ha,hb,_,_,na,_⟩
  exact na ((word code run ex c).atomic ha hb ai bi)


/-- A CTA wait actually reached in a run has an arrival in that very
record. The phase comes from the arrival's read, even on a hanging graph. -/
theorem paired (code : Code d q stop) (run : (cfg.prog d).Runs rs)
    (ex : (cfg.prog d).Executes rs G) {phase : Nat} {b : E}
    (wait : G.WaitsOn (.bar c 0) phase t b) :
    ∃ a, G.Arrives (.bar c 0) 0 (count cfg) (wt cfg d t) t a ∧
      G.WaitsOn (.bar c 0) (G.rv a).phase t b ∧ G.po a b := by
  obtain ⟨name,_,_,hn,ro,_⟩ := id ex
  obtain ⟨rec,k,val,ev⟩ := wait
  obtain ⟨i,j,rfl,nm,pos⟩ := Prog.own_name hn ev
  obtain ⟨r,idx,acc⟩ := Option.bind_eq_some_iff.mp pos
  obtain ⟨_,p⟩ := run.1 t
  obtain ⟨s,z,pre,st⟩ := splitAt p idx
  obtain ⟨cta,site⟩ := origin (c := c) code st acc (by simp)
  subst c
  have get : ((cfg.prog d).env t).code[s.pc]? = some line := site.symm ▸ code.sync
  rcases barSync_step get rfl st with ⟨_,_,_,u,w,_,rfl,_⟩|⟨_,_,rfl,_⟩
  · rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [barRec,Warp.env_meet,Warp.env_bar] at acc
    obtain ⟨rfl,rfl⟩ := acc
    have arr : ownAt rs t i 2 0 = some (.acc ⟨[.bar t.1 0],
        .rmw (.strong (.relaxed,.release) .cta) (.bar 0 (count cfg) (wt cfg d t)) none u⟩) := by
      simp [ownAt,idx,barRec,KLaunch.prog,KLaunch.env,threadEnv,wt,count]
    obtain ⟨a,ea⟩ := ex.own_event arr
    have rv : G.rv a = u := by simp [Exec.rv,ea,Op.rv?,Exec.acc?]
    exact ⟨a,⟨_,_,_,ea⟩,⟨_,_,_,by rw [rv]; exact ev⟩,
      Prog.po_own ro ea ev (.inr ⟨rfl,by decide⟩)⟩
  · cases k <;> cases j <;> simp [badRec] at acc

/-- A complete CTA blocked together at this barrier cannot be a
permanent stall. This uses only admission of the done subexecution
inside HangAt, never admission or completion of the full execution. -/
theorem noCollectiveStall (code : Code d q stop) (run : (cfg.prog d).Runs rs)
    (ex : (cfg.prog d).Executes rs G) (c : Fin cfg.nctas) {D : E → Prop}
    (occupied : 0 < cfg.nthreads)
    (waiting : ∀ t : Thread cfg, t.1 = c → ∃ b phase, G.WaitsAt D b ∧ G.WaitsOn (.bar c 0) phase t b) :
    ¬G.HangAt D := by
  classical
  intro hang
  obtain ⟨name,_,cov,hn,_,cta,_⟩ := id ex
  obtain ⟨w,ew⟩ := cov (.init (.bar c 0)) (by simp [Prog.evAt])
  have init : G.IsInit w ∧ G.In w (.bar c 0) := by
    have hw := hn w
    rw [ew] at hw
    cases e : G.ev w <;> simp [Prog.evAt,e,Event.mapE] at hw
    obtain ⟨rfl,_⟩ := hw
    exact ⟨⟨_,_,e⟩,by simp [Exec.In,Exec.fp,e]⟩
  obtain ⟨b,phase,hb,wait⟩ := waiting (c,⟨0,occupied⟩) rfl
  obtain ⟨a,arr,wb,po⟩ := paired code run ex wait
  refine Exec.no_hang_least (X := G) (D := D) (fun z => if z = b then 0 else 1) ?_ hang
  intro H restriction adm z hz least
  have eq : z = b := by
    have h := least b hb
    by_contra ne
    simp [ne] at h
  subst z
  refine Exec.BarWord.answer hang (fun _ _ _ => ex.upTo.po_trans) restriction adm
    (word code run ex c) init.1 init.2 hb arr wb po ?_
  intro t ct
  rw [cta] at ct
  obtain ⟨b',_,stuck,on⟩ := waiting t (Fin.ext ct)
  obtain ⟨a',arr',_,before⟩ := paired code run ex on
  exact ⟨_,arr',rfl,stuck.2.2.2 _ before⟩

end Lachesis.FirstBarrier

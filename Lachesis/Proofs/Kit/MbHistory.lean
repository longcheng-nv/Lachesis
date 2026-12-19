import Model.Event

/-! Conservation for a single mbarrier lifetime. There is no restriction
to adjacent transaction pairs or one phase. A failed mbStep is observable
as none, including in the interior of a longer history. -/
namespace Lachesis.MbHistory

abbrev Delta := Nat × Int

def applyAll : List Delta → Val → Option Val
  | [], v => some v
  | (a,b)::xs, v => (Upd.mbStep a b v).bind (applyAll xs)

def arrivals (xs : List Delta) := (xs.map Prod.fst).sum
def balance (xs : List Delta) := (xs.map Prod.snd).sum

structure Live (s : MbState) : Prop where
  positive : 0 < s.count
  bound : s.pending ≤ s.count
  active : 0 < s.pending ∨ s.tx ≠ 0
  fit : s.tx.natAbs < 2^20

theorem init {c : Nat} (pos : 0 < c) : Live (.fresh c) :=
  ⟨pos, Nat.le_refl _, Or.inl pos, by change (0 : Int).natAbs < 2^20; decide⟩

theorem step {s : MbState} {v : Val} {a : Nat} {b : Int}
    (live : Live s) (ok : Upd.mbStep a b (.mbar s) = some v) :
    ∃ t, v = .mbar t ∧ Live t ∧ t.count = s.count ∧
      t.tx = s.tx + b ∧ t.phase * s.count + s.pending =
      s.phase * s.count + a + t.pending ∧
      (t.phase = s.phase + 1 ↔ a = s.pending ∧ s.tx + b = 0) := by
  simp only [Upd.mbStep,MbState.txOk,decide_eq_true_eq] at ok
  split at ok
  case isFalse => contradiction
  rename_i h
  obtain ⟨ha,_,fit,_⟩ := h
  injection ok with eq
  subst v
  have pos := live.positive
  have bound := live.bound
  simp only [MbState.step,Bool.and_eq_true,beq_iff_eq]
  split
  · rename_i done
    have ea : a = s.pending := by omega
    refine ⟨_,rfl,⟨pos,le_rfl,.inl pos,by change (0 : Int).natAbs < 2^20; decide⟩,rfl,done.2.symm,?_,?_⟩ <;>
      simp [Nat.succ_mul,ea,done.2]; omega
  · rename_i ne
    exact ⟨_,rfl,⟨pos,by simp only; omega,by simp only; omega,fit⟩,rfl,rfl,
      by simp only; omega,by simp only; omega⟩

theorem conserve {s : MbState} {v : Val} {xs : List Delta}
    (live : Live s) (ok : applyAll xs (.mbar s) = some v) :
    ∃ t, v = .mbar t ∧ Live t ∧ t.count = s.count ∧ t.tx = s.tx + balance xs ∧
      t.phase * s.count + s.pending = s.phase * s.count + arrivals xs + t.pending := by
  induction xs generalizing s with
  | nil =>
    obtain rfl := Option.some.inj ok
    exact ⟨_,rfl,live,rfl,by simp [balance],by simp [arrivals]⟩
  | cons d xs ih =>
    obtain ⟨a,b⟩ := d
    rw [applyAll,Option.bind_eq_some_iff] at ok
    obtain ⟨w,one,rest⟩ := ok
    obtain ⟨m,rfl,lm,cm,tx,ph,_⟩ := step live one
    obtain ⟨t,e,lt,ct,bt,pt⟩ := ih lm rest
    rw [cm] at pt
    refine ⟨t,e,lt,ct.trans cm,?_,?_⟩
    · simp [balance] at bt ⊢
      omega
    · simp [arrivals] at pt ⊢
      omega

theorem append (xs ys : List Delta) (w : Val) :
    applyAll (xs ++ ys) w = (applyAll xs w).bind (applyAll ys) := by
  induction xs generalizing w with
  | nil => simp [applyAll]
  | cons d xs ih =>
    cases d
    simp only [List.cons_append,applyAll,Option.bind_assoc]
    exact congrArg (Option.bind _) (funext ih)

theorem cut {xs ys : List Delta} {c : Nat} {v : Val} (pos : 0 < c)
    (ok : applyAll (xs ++ ys) (.mbar (.fresh c)) = some v) :
    ∃ t, applyAll xs (.mbar (.fresh c)) = some (.mbar t) ∧
      applyAll ys (.mbar t) = some v ∧ Live t ∧ t.count = c ∧
      t.tx = balance xs ∧ t.phase * c + c = arrivals xs + t.pending := by
  rw [append,Option.bind_eq_some_iff] at ok
  obtain ⟨w,pre,post⟩ := ok
  obtain ⟨t,rfl,lt,ct,tx,ph⟩ := conserve (init pos) pre
  exact ⟨t,pre,post,lt,ct,by simpa [MbState.fresh] using tx,by simpa [MbState.fresh] using ph⟩

theorem closed {xs : List Delta} {v : Val} {n c : Nat} (pos : 0 < c)
    (ok : applyAll xs (.mbar (.fresh c)) = some v)
    (zero : balance xs = 0) (count : arrivals xs = n * c) :
    v = .mbar ⟨c,n,c,0⟩ := by
  obtain ⟨t,rfl,lt,ct,tx,ph⟩ := conserve (init pos) ok
  simp only [MbState.fresh,zero,count,Int.zero_add,Nat.zero_mul,Nat.zero_add] at ct tx ph
  have h := lt.bound
  have p := lt.active
  have eq : t.phase = n := by
    rcases Nat.lt_trichotomy t.phase n with l|e|g
    · have := Nat.mul_le_mul_right c l
      rw [Nat.succ_mul] at this
      omega
    · exact e
    · have := Nat.mul_le_mul_right c g
      rw [Nat.succ_mul] at this
      omega
  rw [eq] at ph
  have pend : t.pending = c := by omega
  cases t
  simp_all

/-- A count-one barrier can process interleaved completions. All orders
accepted by the operational semantics have the same final phase. -/
def dispatch (ns : List Nat) : List Delta :=
  ns.flatMap fun (n : Nat) => [(1,(n : Int)),(0,-(n : Int))]

theorem totals {ns : List Nat} {xs : List Delta} (perm : xs.Perm (dispatch ns)) :
    arrivals xs = ns.length ∧ balance xs = 0 := by
  have ord {u v : List Delta} (h : u.Perm v) : arrivals u = arrivals v ∧ balance u = balance v := by
    induction h with
    | nil => exact ⟨rfl,rfl⟩
    | cons _ _ ih => simp [arrivals,balance] at *; omega
    | swap => simp [arrivals,balance]; omega
    | trans _ _ i j => exact ⟨i.1.trans j.1,i.2.trans j.2⟩
  rw [(ord perm).1,(ord perm).2]
  clear perm
  unfold arrivals balance
  induction ns with
  | nil => simp [dispatch]
  | cons x xs ih =>
    simp [dispatch] at ih ⊢
    omega

theorem unique {ns : List Nat} {xs : List Delta} {v : Val}
    (perm : xs.Perm (dispatch ns)) (ok : applyAll xs (.mbar (.fresh 1)) = some v) :
    v = .mbar ⟨1,ns.length,1,0⟩ := by
  obtain ⟨a,b⟩ := totals perm
  exact closed (by decide) ok b (by simpa using a)

theorem realize (ns : List Nat) (fit : ∀ n ∈ ns, n < 2^20) (k : Nat) :
    applyAll (dispatch ns) (.mbar ⟨1,k,1,0⟩) = some (.mbar ⟨1,k + ns.length,1,0⟩) := by
  induction ns generalizing k with
  | nil => simp [dispatch,applyAll]
  | cons x xs ih =>
    have lt := fit x List.mem_cons_self
    have next := ih (fun n h => fit n (List.mem_cons_of_mem _ h)) (k+1)
    rw [dispatch,List.flatMap_cons,List.cons_append,List.cons_append,List.nil_append]
    rw [← dispatch]
    simp only [applyAll]
    have h : x < 1048576 := lt
    have eq : k + (x::xs).length = k+1+xs.length := by simp; omega
    rw [eq,← next]
    by_cases hz : x = 0
    · subst x
      simp [Upd.mbStep,MbState.step,MbState.txOk]
    · simp [Upd.mbStep,MbState.step,MbState.txOk,h,hz]

/-- A complete round of unit arrivals without byte credits. -/
theorem unitRound (c k : Nat) (pos : 0 < c) :
    applyAll (List.replicate c (1,0)) (.mbar ⟨c,k,c,0⟩) = some (.mbar ⟨c,k+1,c,0⟩) := by
  suffices aux : ∀ n : Nat, 0 < n →
      applyAll (List.replicate n (1,0)) (.mbar ⟨c,k,n,0⟩) = some (.mbar ⟨c,k+1,c,0⟩) from
    aux c pos
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ,applyAll]
      simpa [Upd.mbStep,MbState.txOk,MbState.step] using ih (by omega)

theorem unitRounds (c k n : Nat) (pos : 0 < c) :
    applyAll (List.replicate (n*c) (1,0)) (.mbar ⟨c,k,c,0⟩) =
      some (.mbar ⟨c,k+n,c,0⟩) := by
  induction n generalizing k with
  | zero => simp [applyAll]
  | succ n ih =>
    rw [Nat.succ_mul,List.replicate_add,append,ih,Option.bind_some,unitRound _ _ pos]
    rfl

/-- Two expectations in a row are illegal even when the net byte sum is zero. -/
theorem rejected : balance [(1,32),(1,32),(0,-32),(0,-32)] = 0 ∧
    applyAll [(1,32),(1,32),(0,-32),(0,-32)] (.mbar (.fresh 1)) = none := by decide

end Lachesis.MbHistory

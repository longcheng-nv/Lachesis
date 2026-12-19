import Proofs.Kit.MbHistory

/-! Executable witness for a pair of full and empty mbarriers.
A producer waits for the previous release, publishes one transfer, and
consumers wait before releasing the slot. This models an individual slot
and evaluates waits with Cond.eval, including its fresh-parity convention.
No fairness or execution-graph ordering rule is implicit in the witness. -/
namespace Lachesis.MbCycle
open MbHistory

def reset (count phase : Nat) : Val := .mbar ⟨count,phase,count,0⟩

def ready (phase : Nat) (v : Val) :=
  (Cond.parity (Phase.parity.odd phase)).eval v

theorem waitAt (c p k : Nat) :
    ready p (reset c k) = some (decide (k%2 ≠ p%2)) := by
  have a : k%2 = 0 ∨ k%2 = 1 := by omega
  have b : p%2 = 0 ∨ p%2 = 1 := by omega
  rcases a with a|a <;> rcases b with b|b <;> simp [ready,reset,Cond.eval,Phase.odd,a,b]

theorem before (c p : Nat) : ready p (reset c p) = some false := by
  simp [waitAt]

theorem after (c p : Nat) : ready p (reset c (p+1)) = some true := by
  rw [waitAt]
  simp; omega

theorem previous (c p : Nat) : ready (p+1) (reset c p) = some true := by
  rw [waitAt]
  simp; omega

/-- A full wrap can lose a successful observation. -/
theorem missed (c p : Nat) : ready p (reset c (p+2)) = some false := by
  simp [waitAt]

/-- Releasing fewer than all consumers cannot authorize reuse. -/
theorem partialRelease (c p n : Nat) (lt : n < c) :
    applyAll (List.replicate n (1,0)) (reset c p) = some (.mbar ⟨c,p,c-n,0⟩) ∧
    ready p (.mbar ⟨c,p,c-n,0⟩) = some false := by
  refine ⟨?_,by simpa [ready,reset,Cond.eval] using before c p⟩
  induction n with
  | zero => simp [applyAll,reset]
  | succ n ih =>
    have pos : 1 ≤ c-n := by omega
    rw [List.replicate_succ',append,ih (by omega)]
    simp [applyAll,Upd.mbStep,MbState.txOk,MbState.step,pos,Nat.sub_sub]
    omega

theorem pending (p n : Nat) (pos : 0 < n) (fit : n < 2^20) :
    Upd.mbStep 1 n (reset 1 p) = some (.mbar ⟨1,p,0,n⟩) ∧
    ready p (.mbar ⟨1,p,0,n⟩) = some false := by
  have lim : n < 1048576 := fit
  refine ⟨?_,by simpa [ready,reset,Cond.eval] using before 1 p⟩
  simp [reset,Upd.mbStep,MbState.txOk,MbState.step,lim,Nat.ne_of_gt pos]

abbrev Pair := Val × Val
def fresh (c p : Nat) : Pair := (reset 1 p,reset c p)

/-- Evaluate both waits and actual updates. A blocked wait or undefined
update interrupts this particular schedule. -/
def cycle (c p n : Nat) (s : Pair) : Option Pair := do
  guard (ready (p+1) s.2 == some true)
  let full ← applyAll (dispatch [n]) s.1
  guard (ready p full == some true)
  let empty ← applyAll (List.replicate c (1,0)) s.2
  return (full,empty)

theorem next (c p n : Nat) (pos : 0 < c) (fit : n < 2^20) :
    cycle c p n (fresh c p) = some (fresh c (p+1)) := by
  have h : applyAll (dispatch [n]) (reset 1 p) = some (reset 1 (p+1)) :=
    realize [n] (by simpa) p
  have a : applyAll (List.replicate c (1,0)) (reset c p) = some (reset c (p+1)) :=
    unitRound c p pos
  simp [cycle,fresh,h,a,previous,after]

def run (c : Nat) : Nat → List Nat → Pair → Option Pair
  | _, [], s => some s
  | p, n::ns, s => (cycle c p n s).bind (run c (p+1) ns)

theorem finish (c p : Nat) (ns : List Nat) (pos : 0 < c)
    (fit : ∀ n ∈ ns, n < 2^20) :
    run c p ns (fresh c p) = some (fresh c (p + ns.length)) := by
  induction ns generalizing p with
  | nil => simp [run]
  | cons n ns ih =>
    rw [run,next _ _ _ pos (fit n List.mem_cons_self),Option.bind_some,
      ih _ (fun i hi => fit i (List.mem_cons_of_mem _ hi)),List.length_cons]
    rw [show p+1+ns.length = p+(ns.length+1) by omega]

/-- Both objects have reset at each handoff, with the right parity for
the next reuse, across any number of rounds. -/
theorem cut (c p : Nat) (xs ys : List Nat) (pos : 0 < c)
    (fit : ∀ n ∈ xs ++ ys, n < 2^20) :
    let k := p + xs.length
    run c p xs (fresh c p) = some (fresh c k) ∧
    ready (k+1) (fresh c k).2 = some true ∧ ready k (fresh c k).1 = some false ∧
    run c k ys (fresh c k) = some (fresh c (k + ys.length)) :=
  ⟨finish _ _ _ pos (fun i hi => fit i (List.mem_append_left _ hi)),previous _ _,before _ _,
   finish _ _ _ pos (fun i hi => fit i (List.mem_append_right _ hi))⟩

end Lachesis.MbCycle

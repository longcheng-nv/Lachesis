import Model.Event

/-!
One count-one mbarrier phase, with one arrive.expect_tx and positive byte completions.
The theorem is about the serialization of updates to one object. Establishing that
an execution supplies exactly these updates and observes them is a separate obligation.
-/
namespace Lachesis.BytePhase

inductive Action where
  | expect
  | complete (additional : Nat) -- additional + 1 bytes
  deriving DecidableEq, Repr

def Action.arr : Action → Nat
  | .expect => 1
  | .complete _ => 0

def Action.size : Action → Nat
  | .expect => 0
  | .complete n => n + 1

def Action.delta (total : Nat) : Action → Int
  | .expect => total
  | .complete n => -((n : Int) + 1)

def arrivals (xs : List Action) := (xs.map Action.arr).sum
def bytes (xs : List Action) := (xs.map Action.size).sum

def run (total : Nat) (v : Val) : List Action → Option Val
  | [] => some v
  | a :: xs => (Upd.mbStep a.arr (a.delta total) v).bind fun w => run total w xs

def balance (total : Nat) (xs : List Action) : Int :=
  (bytes xs : Int) - (if arrivals xs = 0 then 0 else (total : Int))

def snapshot (total : Nat) (xs : List Action) : MbState :=
  if xs = [] then ⟨1, 1, 1, 0⟩ else ⟨1, 0, arrivals xs, balance total xs⟩

private theorem positive {xs : List Action} (ne : xs ≠ []) :
    0 < arrivals xs ∨ 0 < bytes xs := by
  cases xs with
  | nil => contradiction
  | cons a xs => cases a <;> simp [arrivals, bytes, Action.arr, Action.size] <;> omega

private theorem change {total : Nat} {a : Action} {xs : List Action}
    (ha : arrivals (a :: xs) ≤ 1) (hb : bytes (a :: xs) ≤ total) (fit : total < 2^20) :
    balance total (a :: xs) + a.delta total = balance total xs ∧
    (a.delta total).natAbs < 2^20 ∧ (balance total xs).natAbs < 2^20 ∧
    (balance total (a :: xs) ≤ 0 ∨ 0 ≤ balance total xs) := by
  cases a <;> simp [balance, arrivals, bytes, Action.arr, Action.size, Action.delta] at * <;>
    split_ifs <;> omega

theorem transition {total : Nat} {a : Action} {xs : List Action}
    (ha : arrivals (a :: xs) ≤ 1) (hb : bytes (a :: xs) ≤ total) (fit : total < 2^20) :
    Upd.mbStep a.arr (a.delta total) (.mbar (snapshot total (a :: xs))) =
      some (.mbar (snapshot total xs)) := by
  obtain ⟨eqn, h₁, h₂, h₃⟩ := change ha hb fit
  have anc : arrivals (a :: xs) = a.arr + arrivals xs := by simp [arrivals]
  have le : a.arr ≤ arrivals (a :: xs) := by omega
  have sub : arrivals (a :: xs) - a.arr = arrivals xs := by omega
  have src : snapshot total (a :: xs) =
      ⟨1, 0, arrivals (a :: xs), balance total (a :: xs)⟩ := by simp [snapshot]
  rw [src]
  simp only [Upd.mbStep, MbState.txOk, eqn, decide_eq_true_eq, le, h₁, h₂, h₃,
    and_self, ite_true, MbState.step, sub]
  by_cases h : xs = []
  · subst xs
    simp [arrivals, bytes, balance, snapshot]
  · have stop : ¬(arrivals xs = 0 ∧ balance total xs = 0) := by
      intro ⟨az, bz⟩
      simp [balance, az] at bz
      have := positive h
      omega
    simp [snapshot, h, stop]

private theorem partialRun {total : Nat} (fit : total < 2^20)
    (front tail : List Action) (ha : arrivals (front ++ tail) ≤ 1)
    (hb : bytes (front ++ tail) ≤ total) :
    run total (.mbar (snapshot total (front ++ tail))) front =
      some (.mbar (snapshot total tail)) := by
  induction front with
  | nil => simp [run]
  | cons a xs ih =>
    rw [List.cons_append] at ha hb ⊢
    rw [run, transition ha hb fit, Option.bind_some]
    apply ih <;> simp [arrivals, bytes] at * <;> omega

private theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem run_prefix {total : Nat} {front tail plan : List Action}
    (order : (front ++ tail).Perm plan) (one : arrivals plan = 1)
    (budget : bytes plan = total) (fit : total < 2^20) :
    run total (.mbar (.fresh 1)) front = some (.mbar (snapshot total tail)) := by
  have ha : arrivals (front ++ tail) = 1 := (sum_perm (order.map Action.arr)).trans one
  have hb : bytes (front ++ tail) = total := (sum_perm (order.map Action.size)).trans budget
  have ne : front ++ tail ≠ [] := by
    intro h
    rw [h] at ha
    contradiction
  have init : snapshot total (front ++ tail) = MbState.fresh 1 := by
    simp [snapshot, balance, ha, hb, ne, MbState.fresh]
  rw [← init]
  exact partialRun fit front tail ha.le hb.le

theorem phase_iff (total : Nat) (tail : List Action) :
    (snapshot total tail).phase = 1 ↔ tail = [] := by
  simp [snapshot]
  split <;> simp_all

end Lachesis.BytePhase

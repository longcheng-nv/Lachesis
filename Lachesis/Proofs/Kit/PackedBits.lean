import Model.Syntax

/-! The 0xca truth table selects a bit from its second or third argument.
A uniform mask within a field therefore selects an entire field. -/
namespace Lachesis.PackedBits

theorem tabulate (f : Nat → Bool) (w : Nat) :
    ofBits w f < 2^w ∧ ∀ i < w, (ofBits w f).testBit i = f i := by
  induction w with
  | zero => exact ⟨by change 0 < 1; decide,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ w ih =>
    have next : ofBits (w+1) f = if f w then ofBits w f + 2^w else ofBits w f := by
      simp [ofBits,List.range_succ]
    rw [next,Nat.pow_succ]
    obtain ⟨bound,prev⟩ := ih
    split
    · rename_i on
      refine ⟨by omega,?_⟩
      intro i lt
      rw [← Nat.or_two_pow_eq_add_of_lt bound,Nat.testBit_or,Nat.testBit_two_pow]
      by_cases eq : w = i
      · subst i; simp [on]
      · simp [eq,prev i (by omega)]
    · rename_i off
      refine ⟨by omega,?_⟩
      intro i lt
      by_cases eq : w = i
      · subst i; simpa [off] using Nat.testBit_lt_two_pow bound
      · exact prev _ (by omega)

theorem bfe (x k w : Nat) (fit : k + w ≤ 32) :
    (AluOp.bfe 32 false).apply [x,k,w] = bits x k w := by
  rw [AluOp.apply]
  apply Nat.eq_of_testBit_eq
  intro i
  unfold bits
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases small : i < 32
  · rw [(tabulate _ _).2 _ small]
    simp only [Nat.mod_eq_of_lt (show k < 256 by omega),Nat.mod_eq_of_lt (show w < 256 by omega)]
    by_cases lo : i < w
    · simp [lo,show i+k < 32 by omega,Nat.add_comm k i]
    · simp [lo]
  · have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt small)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (tabulate _ _).1 le)]
    simp [show ¬i < w by omega]

theorem mux_bit (m x y i : Nat) (lt : i < 32) :
    (AluOp.lop3.apply [m,x,y,0xca]).testBit i =
      if m.testBit i then x.testBit i else y.testBit i := by
  rw [AluOp.apply,(tabulate _ _).2 _ lt]
  cases m.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide

theorem mux_field (m x y k w : Nat) (fit : k + w ≤ 32)
    (a : Bool) (mask : ∀ i < w, m.testBit (i+k) = a) :
    bits (AluOp.lop3.apply [m,x,y,0xca]) k w = bits (if a then x else y) k w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [bits,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases lo : i < w
  · rw [mux_bit _ _ _ _ (by omega),mask i lo]
    cases a <;> rfl
  · simp [lo]

theorem mux_half {m : Nat} (x y : Nat) {k : Nat} (pos : k = 0 ∨ k = 16)
    (full : bits m k 16 = 0 ∨ bits m k 16 = 65535) :
    bits (AluOp.lop3.apply [m,x,y,0xca]) k 16 = bits x k 16 ∨
    bits (AluOp.lop3.apply [m,x,y,0xca]) k 16 = bits y k 16 := by
  have read (i : Nat) (lt : i < 16) : m.testBit (i+k) = (bits m k 16).testBit i := by
    simp only [bits,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,lt,decide_true,Bool.true_and]
  rcases full with zero|ones
  · right
    exact mux_field m x y k 16 (by omega) false (fun i lt => by rw [read i lt,zero]; simp)
  · left
    apply mux_field m x y k 16 (by omega) true
    intro i lt
    rw [read i lt,ones]
    exact (show ∀ j : Fin 16, (65535 : Nat).testBit j.val = true by decide) ⟨i,lt⟩

end Lachesis.PackedBits

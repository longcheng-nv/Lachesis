import Model.Step

/-!
PTX cvt.rzi.{s32,u32}.f32 without modifiers, on 32-bit destination registers.
The integer conversion truncates the absolute value, clamps to the destination
range and maps NaNs to zero. Infinity uses a magnitude above either endpoint.
See the PTX ISA, Data Movement and Conversion Instructions, cvt, Integer Notes.
This optional rule refines the default open result at a checked instruction.
-/

namespace Lachesis.Rzi

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def exponent (x : Nat) := x / 2^23 % 256
def fraction (x : Nat) := x % 2^23
def neg (x : Nat) := x / 2^31 % 2 == 1

def magnitude (x : Nat) : Nat :=
  let e := exponent x
  let f := fraction x
  if e = 255 then if f = 0 then 2^32 else 0
  else if e < 127 then 0
  else if 150 ≤ e then (2^23+f) * 2^(e-150)
  else (2^23+f) / 2^(150-e)

/-- Absolute value of a finite binary32 word as a ratio of natural numbers.
Subnormals have no implicit leading bit and use the exponent of the first
normal binade. The bias is 127 and the fraction has 23 explicit bits. -/
def numerator (x : Nat) :=
  ((if exponent x = 0 then 0 else 2^23) + fraction x) * 2^(exponent x - 150)

def denominator (x : Nat) := 2^(150 - max 1 (exponent x))

theorem truncates {x : Nat} (finite : exponent x < 255) :
    magnitude x = numerator x / denominator x := by
  unfold magnitude numerator denominator
  simp only [ite_eq_right (Nat.ne_of_lt finite)]
  by_cases tiny : exponent x < 127
  · have gap : 24 ≤ 150 - max 1 (exponent x) := by omega
    have large := Nat.pow_le_pow_right (n:=2) (by decide) gap
    have frac : fraction x < 2^23 := Nat.mod_lt _ (by decide)
    rw [ite_eq_left tiny,Nat.sub_eq_zero_of_le (show exponent x ≤ 150 by omega),pow_zero,Nat.mul_one]
    symm
    apply Nat.div_eq_of_lt
    split <;> omega
  have h : max 1 (exponent x) = exponent x := max_eq_right (by omega)
  rw [ite_eq_right tiny,h,ite_eq_right (show exponent x ≠ 0 by omega)]
  split
  · rename_i big
    rw [Nat.sub_eq_zero_of_le big,pow_zero,Nat.div_one]
  · rw [Nat.sub_eq_zero_of_le (by omega : exponent x ≤ 150),pow_zero,Nat.mul_one]

theorem floor {x : Nat} (finite : exponent x < 255) :
    magnitude x * denominator x ≤ numerator x ∧
      numerator x < (magnitude x + 1) * denominator x := by
  rw [truncates finite]
  have pos : 0 < denominator x := Nat.pow_pos (by decide)
  exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩

def encode (sg negative : Bool) (m : Nat) : Nat :=
  if negative then
    if sg then (2^32 - min m (2^31)) % 2^32 else 0
  else min m (if sg then 2^31-1 else 2^32-1)

def word (sg : Bool) (x : Nat) := encode sg (neg x) (magnitude x)

theorem width (sg : Bool) (x : Nat) : word sg x < 2^32 := by
  unfold word encode
  split_ifs <;> omega

theorem signed (x : Nat) :
    toInt 32 (word true x) =
      if neg x then -((min (magnitude x) (2^31) : Nat) : Int) else (min (magnitude x) (2^31-1) : Nat) := by
  simp only [toInt,Nat.mod_eq_of_lt (width true x)]
  change (if word true x < 2147483648 then (word true x : Int)
           else (word true x : Int) - 4294967296) = _
  simp only [word,encode,ite_true]
  split_ifs <;> omega

theorem unsigned (x : Nat) :
    word false x = if neg x then 0 else min (magnitude x) (2^32-1) := by
  simp [word,encode]

theorem nan {x : Nat} (e : exponent x = 255) (nz : fraction x ≠ 0) (sg : Bool) :
    word sg x = 0 := by
  simp [word,magnitude,e,nz,encode]

theorem small {x : Nat} (e : exponent x < 127) (sg : Bool) : word sg x = 0 := by
  simp [word,magnitude,e,show exponent x ≠ 255 by omega,encode]

theorem bucket (x : Nat) :
    min 255 (word false x) = min 255 (toInt 32 (word true x)).toNat := by
  rw [unsigned,signed]
  split <;> omega

structure Site where
  signed : Bool
  dst : Nat
  src : Nat
  deriving DecidableEq, Repr

def Site.line (a : Site) : Guard Nat × Instr Nat :=
  (none, .havoc 32 a.dst [.reg a.src])

variable {L : Type} {env : Env Nat L} {s u : TState Nat} {r : StepOut L} {a : Site}

theorem havoc {w dst src x n : Nat}
    (line : env.code[s.pc]? = some (none,.havoc w dst [.reg src]))
    (ok : s.fault = false) (reg : s.regs src = some x) (bound : n < 2^w) :
    Valid env s ⟨[],[]⟩ (s.set dst n).adv := by
  rw [Valid,line]
  refine ⟨n,?_⟩
  simp [step,ok,Guard.eval,Instr.step,TState.val,reg,bound]

theorem admits (line : env.code[s.pc]? = some a.line) (ok : s.fault = false)
    {x n : Nat} (reg : s.regs a.src = some x) (bound : n < 2^32) :
    Valid env s ⟨[],[]⟩ (s.set a.dst n).adv := by
  exact havoc (w:=32) line ok reg bound

def Step (tags : Nat → Option Site) (env : Env Nat L) (s : TState Nat)
    (r : StepOut L) (u : TState Nat) : Prop :=
  match tags s.pc with
  | none => Valid env s r u
  | some a => env.code[s.pc]? = some a.line ∧ s.fault = false ∧
    ∃ x, s.regs a.src = some x ∧ r = ⟨[],[]⟩ ∧ u = (s.set a.dst (word a.signed x)).adv

variable {tags : Nat → Option Site}

theorem refines (st : Step tags env s r u) : Valid env s r u := by
  unfold Step at st
  split at st
  · exact st
  · obtain ⟨line,ok,x,reg,rfl,rfl⟩ := st
    exact admits line ok reg (width _ _)

theorem enabled (tag : tags s.pc = some a) (line : env.code[s.pc]? = some a.line)
    (ok : s.fault = false) {x : Nat} (reg : s.regs a.src = some x) :
    Step tags env s ⟨[],[]⟩ (s.set a.dst (word a.signed x)).adv := by
  rw [Step,tag]
  exact ⟨line,ok,x,reg,rfl,rfl⟩

theorem result (tag : tags s.pc = some a) (st : Step tags env s r u) :
    ∃ x, s.regs a.src = some x ∧ u.regs a.dst = some (word a.signed x) ∧
      u.pc = s.pc+1 ∧ r = ⟨[],[]⟩ ∧ ∀ i ≠ a.dst, u.regs i = s.regs i := by
  rw [Step,tag] at st
  obtain ⟨_,_,x,reg,rfl,rfl⟩ := st
  exact ⟨x,reg,by simp [TState.adv,TState.set],rfl,rfl,fun i ne => by simp [TState.adv,TState.set,ne]⟩

def Trace (tags : Nat → Option Site) (env : Env Nat L) :
    TState Nat → List (StepOut L) → TState Nat → Prop
  | s, [], u => u = s
  | s, r::tail, u => ∃ t, Step tags env s r t ∧ Trace tags env t tail u

theorem run {xs} (h : Trace tags env s xs u) : Run env s xs u := by
  induction xs generalizing s with
  | nil => exact h
  | cons r xs ih =>
    obtain ⟨t,p,q⟩ := h
    exact ⟨t,refines p,ih q⟩

end Lachesis.Rzi

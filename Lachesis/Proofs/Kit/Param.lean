import Front.Prog
import Proofs.Kit.Events

/-!
# Kernel proofs: a read of initial bytes

A launch initializes each parameter's bytes with its argument's, least significant first (`KLaunch.init`, `Var.locs`),
and an execution's initial values are the launch's (`init_val`). A number below `256^k` is fixed by its `k` low bytes
(`mod_of_bytes`), so a read returning each byte of a footprint from an initial value of numbers returns their number
(`rv_of_inits`), and conversely (`returns_inits`). A read of part of a wider store returns the bytes it covers at its
own significance, and nothing above them (`part_of_store_iff`); a read of exactly a write's footprint returns the
write's number modulo the footprint's width (`whole_of_wide_iff`). The number bytes hold, least significant first, is
`bytesNum`.
-/

namespace Lachesis

open Lachesis.Front

set_option linter.unusedSectionVars false

/-- A number below `256^k` is fixed by its `k` low bytes. -/
theorem mod_of_bytes (x y : Nat) : ∀ k, (∀ i < k, x / 256 ^ i % 256 = y / 256 ^ i % 256) → x % 256 ^ k = y % 256 ^ k
  | 0, _ => by simp [Nat.mod_one]
  | k + 1, h => by
    have ih := mod_of_bytes (x / 256) (y / 256) k fun i hi => by
      have := h (i + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul, h0, ih]

theorem part_eight (n i : Nat) : (Val.num n).part 8 i = some (n / 256 ^ i % 256) := by
  simp only [Val.part, bits, pow_mul]; rfl

@[simp] theorem spaceOf_byte_bits (V : Vars) (v : String) (p : Option (Nat × Option Nat)) (b : Nat) :
    (V.spaceOf (.byte v p b)).bits = 8 := by
  cases p with
  | none => by_cases h : (V.vars.any fun x => x.name == v && x.space == .param) <;>
      simp [Vars.spaceOf, Space.bits, h]
  | some x => rcases x with ⟨_, _ | _⟩ <;> rfl

theorem init_num_bits (ℓ : KLaunch) (d : KDecoded) {l : Loc} {n : Nat} (h : ℓ.init d l = .num n) :
    (d.V.spaceOf l).bits = 8 := by
  cases l with
  | byte v p b =>
    cases p with
    | none => exact spaceOf_byte_bits d.V v none b
    | some _ => simp [KLaunch.init, Loc.init] at h
  | heap _ _ | hand _ => rfl
  | _ => simp [KLaunch.init, Loc.init] at h

section Values

variable {I : Ids} {E : Type} {G : Exec I E} {r : E}

/-- The local reads-from and return-value constraints used by initial
byte reconstruction. They impose no conditions on coherence or progress. -/
structure Exec.ReadRules (G : Exec I E) : Prop where
  rf_wf : ∀ w l r, G.rf w l r → G.Writes w ∧ G.Reads r ∧ G.In w l ∧ G.In r l
  rf_total : ∀ r l, G.Reads r → ¬G.IsInit r → G.In r l → ∃ w, G.rf w l r
  rv_wf : ∀ r, G.Reads r → ¬G.IsInit r → G.Returns (fun w l => G.rf w l r) (G.fp r) (G.rv r)

theorem Exec.WF.readRules (h : G.WF) : G.ReadRules := ⟨h.rf_wf, h.rf_total, h.rv_wf⟩

/-- A read of a footprint of `k > 0` bytes that returns each byte from an initial value, the one of byte `i` the number
`y`'s byte of significance `i`, returns a number equal to `y` below `256^k`. -/
theorem Exec.ReadRules.rv_of_inits (h : G.ReadRules) (hr : G.Reads r) (hi : ¬G.IsInit r) {fp : List I.Loc} (hfp : G.fp r = fp)
    (hpos : 0 < fp.length) (y : Nat) (hsrc : ∀ w l, G.rf w l r → G.IsInit w)
    (hinit : ∀ i l v w, fp[i]? = some l → G.ev w = .init l v → v = .num (y / 256 ^ i % 256))
    (hsp : ∀ l ∈ fp, (G.space l).bits = 8 := by intro l _; rfl) :
    ∃ x, G.rv r = .num x ∧ x % 256 ^ fp.length = y % 256 ^ fp.length ∧
      x < 2 ^ ((G.fp r).map fun l => (G.space l).bits).sum := by
  have hret := h.rv_wf r hr hi
  -- each source is the initial value of the byte it gives
  have hsrcv : ∀ w l, G.rf w l r → ∃ i, fp[i]? = some l ∧ G.ev w = .init l (.num (y / 256 ^ i % 256)) := by
    intro w l hrf
    obtain ⟨l', v', hw⟩ := hsrc w l hrf
    obtain ⟨-, -, hwl, hrl⟩ := h.rf_wf w l r hrf
    simp only [Exec.In, Exec.fp, hw, List.mem_singleton] at hwl
    subst hwl
    simp only [Exec.In, hfp] at hrl
    obtain ⟨i, hi', hl⟩ := List.getElem_of_mem hrl
    have hl' : fp[i]? = some l := by rw [List.getElem?_eq_getElem hi', hl]
    exact ⟨i, hl', by rw [hw, hinit i l v' w hl' hw]⟩
  have hnobj : ∀ w l, G.rf w l r → (G.wv w).obj = false := fun w l hrf => by
    obtain ⟨i, -, hw⟩ := hsrcv w l hrf
    simp [Exec.wv, hw, Val.obj, Exec.acc?]
  have hbytes := (hret.2 hnobj).2
  have hb : ∀ i < fp.length, (G.rv r).part 8 i = some (y / 256 ^ i % 256) := fun i hi' => by
    have hl : fp[i]? = some fp[i] := List.getElem?_eq_getElem hi'
    have hsp' : (G.space fp[i]).bits = 8 := hsp fp[i] (List.getElem_mem hi')
    obtain ⟨w, hrf⟩ := h.rf_total r fp[i] hr hi (by simp [Exec.In, hfp])
    obtain ⟨i', hl', hw⟩ := hsrcv w _ hrf
    have := hbytes w fp[i] i 0 (y / 256 ^ i' % 256) hrf (by rw [hfp]; exact hl) (by simp [Exec.fp, hw])
      (by rw [hsp']; simp [Exec.wv, hw, part_eight, Exec.acc?])
    rw [hsp'] at this
    have hy : y / 256 ^ i' % 256 = y / 256 ^ i % 256 := by
      have hv := hinit i fp[i] _ w hl hw
      injection hv
    rw [hy] at this; exact this
  obtain ⟨x, hx⟩ : ∃ x, G.rv r = .num x := by
    have := hb 0 hpos
    cases hrv : G.rv r <;> simp_all [Val.part]
  obtain ⟨v, hv, bound⟩ := (hret.2 hnobj).1
  have same := Val.num.inj (hv.symm.trans hx)
  subst v
  refine ⟨x, hx, mod_of_bytes x y _ fun i hi' => ?_, bound⟩
  have := hb i hi'
  rw [hx, part_eight] at this; exact Option.some.inj this

/-- A read of a footprint of `k > 0` bytes that returns each byte from an initial value, the one of byte `i` the number
`y`'s byte of significance `i`, returns a number equal to `y` below `256^k`. -/
theorem rv_of_inits (h : G.Admitted) (hr : G.Reads r) (hi : ¬G.IsInit r) {fp : List I.Loc} (hfp : G.fp r = fp)
    (hpos : 0 < fp.length) (y : Nat) (hsrc : ∀ w l, G.rf w l r → G.IsInit w)
    (hinit : ∀ i l v w, fp[i]? = some l → G.ev w = .init l v → v = .num (y / 256 ^ i % 256))
    (hsp : ∀ l ∈ fp, (G.space l).bits = 8 := by intro l _; rfl) :
    ∃ x, G.rv r = .num x ∧ x % 256 ^ fp.length = y % 256 ^ fp.length := by
  obtain ⟨x, val, eq, _⟩ := h.wf.readRules.rv_of_inits hr hi hfp hpos y hsrc hinit hsp
  exact ⟨x, val, eq⟩

/-- **A read returning each byte from an initial value returns their number, a leftover byte giving any byte**
(leftover contents: `Exec.Returns` takes no byte from them): where each source is the initial
value of the byte it gives, of significance `i` the number `y`'s byte `i` or leftover contents, a byte's significance is
its one index in the footprint, and `y` is below its footprint's width (`Exec.Returns`'s number bound). -/
theorem returns_init_bytes {src : E → I.Loc → Prop} {fp : List I.Loc} {y : Nat}
    (hsrc : ∀ w l, src w l → ∃ i v, fp[i]? = some l ∧ G.ev w = .init l v ∧
      (v = .num (y / 256 ^ i % 256) ∨ v = .leftover))
    (hinj : ∀ (i i' : Nat) (l : I.Loc), fp[i]? = some l → fp[i']? = some l → i = i')
    (hyb : y < 2 ^ (8 * fp.length))
    (hsp : ∀ l ∈ fp, (G.space l).bits = 8 := by intro l _; rfl) : G.Returns src fp (.num y) := by
  refine ⟨fun ⟨w, l, hs, ho⟩ => ?_,
    fun _ => ⟨⟨y, rfl, by rw [width_sum hsp]; exact hyb⟩, fun w l i j x hs hl hj hx => ?_⟩⟩
  · obtain ⟨i, v, -, hw, rfl | rfl⟩ := hsrc w l hs <;> simp [Exec.wv, hw, Val.obj, Exec.acc?] at ho
  · obtain ⟨i', v, hl', hw, hv⟩ := hsrc w l hs
    obtain rfl := hinj i i' l hl hl'
    have hsp' : (G.space l).bits = 8 := hsp l (List.mem_of_getElem? hl)
    have hj0 : j = 0 := by
      simp only [Exec.fp, hw] at hj
      rcases j with _ | j
      · rfl
      · simp at hj
    subst hj0
    rw [hsp'] at hx ⊢
    rcases hv with rfl | rfl
    · simp only [Exec.wv, hw, part_eight, pow_zero, Nat.div_one, Nat.mod_mod, Option.mem_def, Option.some.injEq, Exec.acc?, Op.mapR] at hx
      simp [part_eight, ← hx]
    · simp [Exec.wv, hw, Val.part, Exec.acc?] at hx

/-- **A read returning each byte from an initial value of numbers returns their number** (the converse of
`rv_of_inits`): where each source is the initial value of the byte it gives, of significance `i` the number `y`'s byte
`i`, a byte's significance is its one index in the footprint, and `y` is below its footprint's width (`Exec.Returns`'s
number bound: `two_bytes_high_bits`, `one_byte_forces_whole_value`, below). -/
theorem returns_inits {src : E → I.Loc → Prop} {fp : List I.Loc} {y : Nat}
    (hsrc : ∀ w l, src w l → ∃ i, fp[i]? = some l ∧ G.ev w = .init l (.num (y / 256 ^ i % 256)))
    (hinj : ∀ (i i' : Nat) (l : I.Loc), fp[i]? = some l → fp[i']? = some l → i = i')
    (hyb : y < 2 ^ (8 * fp.length))
    (hsp : ∀ l ∈ fp, (G.space l).bits = 8 := by intro l _; rfl) : G.Returns src fp (.num y) :=
  returns_init_bytes (fun w l hs => let ⟨i, hi, he⟩ := hsrc w l hs; ⟨i, _, hi, he, .inl rfl⟩) hinj hyb hsp

end Values

/-- One initial zero byte at each of the locations `0`, `1`, `2`, …: no thread, no order. -/
private def initial : Exec (ids Unit Nat Nat Nat) Nat :=
  { ev := fun l => .init l (.num 0), ro := fun _ _ => False, rf := fun _ _ _ => False, co := fun _ _ => False,
    sc := fun _ _ => False, cta := fun _ => 0, clu := id, space := fun _ => .global, home := fun _ => 0,
    answer := fun _ => none }

/-- **A two-byte read's number is below `2^16`** (`Exec.Returns`'s number bound): from two zero bytes, `65536`
(`= 256^2`) is not returnable. -/
theorem two_bytes_high_bits :
    ¬initial.Returns (fun w l => w = l ∧ l ∈ [0, 1]) [0, 1] (.num 65536) := fun h => by
  obtain ⟨⟨n, hn, hlt⟩, -⟩ := h.2 fun w l ⟨hw, _⟩ => by subst hw; rfl
  simp only [Val.num.injEq] at hn; subst hn
  exact absurd hlt (by decide)

/-- **A one-byte read's number is below `2^8`** (`Exec.Returns`'s number bound): from one zero byte, `256` is not
returnable. -/
theorem one_byte_forces_whole_value : ¬initial.Returns (fun w l => w = l ∧ l = 0) [0] (.num 256) := fun h => by
  obtain ⟨⟨n, hn, hlt⟩, -⟩ := h.2 fun w l ⟨hw, _⟩ => by subst hw; rfl
  simp only [Val.num.injEq] at hn; subst hn
  exact absurd hlt (by decide)

/-- A two-byte word holding the low and high bytes of `4660` (`0x1234`): location `l` holds `4660`'s byte `l`. -/
private def word16 : Exec (ids Unit Nat Nat Nat) Nat :=
  { initial with ev := fun l => .init l (.num (4660 / 256 ^ l % 256)) }

/-- **A two-byte read returns exactly its low 16 bits**: on a word holding `4660`'s (`0x1234`) two bytes, the read
returns the number `4660`, below `2^16` — the whole value is its footprint's two bytes, nothing wider (`returns_inits`). -/
theorem two_bytes_low_bits : word16.Returns (fun w l => w = l ∧ l ∈ [0, 1]) [0, 1] (.num 4660) :=
  returns_inits (fun w l ⟨h, hl⟩ => by
      subst h
      rcases (by simpa using hl : w = 0 ∨ w = 1) with rfl | rfl
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩)
    (fun i j l hi hj => by
      have hnd : ([0, 1] : List Nat).Nodup := by decide
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hi
      obtain ⟨hj, h⟩ := List.getElem?_eq_some_iff.1 hj
      exact (List.Nodup.getElem_inj_iff hnd).1 h.symm)
    (by decide) (by intro l _; rfl)

/-- One thread's store of `0x12345678` to the four bytes `0`–`3`, least significant first (event `0`), beside
`initial`'s zero bytes. -/
private def store32 : Exec (ids Unit Nat Nat Nat) Nat :=
  { initial with
    ev := fun e => if e = 0 then .own () ((), 0) 0 (.acc ⟨[0, 1, 2, 3], .write .weak 0x12345678⟩) else initial.ev e }

/-- **A two-byte read of part of a wider stored word returns exactly the two bytes it covers, at its own
significance** (`Exec.Returns`): reading bytes `1` and `2` from one store of `0x12345678` to bytes `0`–`3`, it returns
`0x3456` and nothing else. -/
theorem part_of_store_iff (n : Nat) :
    store32.Returns (fun w l => w = 0 ∧ l ∈ [1, 2]) [1, 2] (.num n) ↔ n = 0x3456 := by
  have hnobj : ∀ w l, w = 0 ∧ l ∈ [1, 2] → (store32.wv w).obj = false := by
    rintro w l ⟨rfl, -⟩; rfl
  constructor
  · intro h
    obtain ⟨⟨m, hm, hlt⟩, hs⟩ := h.2 hnobj
    obtain rfl := Val.num.inj hm
    have h1 := hs 0 1 0 1 0x56 ⟨rfl, by simp⟩ rfl (by decide) (by decide)
    have h2 := hs 0 2 1 2 0x34 ⟨rfl, by simp⟩ rfl (by decide) (by decide)
    simp [store32, initial, Space.bits, Val.part, bits] at h1 h2 hlt
    omega
  · rintro rfl
    refine ⟨fun ⟨w, l, hs, ho⟩ => absurd ho (by rw [hnobj w l hs]; decide),
      fun _ => ⟨⟨_, rfl, by decide⟩, ?_⟩⟩
    rintro w l i j x ⟨rfl, -⟩ hi hj hx
    rcases i with _ | _ | i <;> simp at hi <;> subst hi <;>
      rcases j with _ | _ | _ | _ | j <;> simp [store32, initial, Exec.fp, Ev.fp] at hj <;>
      simp [store32, initial, Exec.wv, Exec.acc?, Op.mapR, Val.part, bits, Space.bits] at hx ⊢ <;> omega

/-- **A two-byte read of part of a stored word returns its bytes at the read's significance**: `0x3456` from bytes `1`
and `2` of `0x12345678` (a reading placing each byte at its significance in the store returns nothing here). -/
theorem part_of_store : store32.Returns (fun w l => w = 0 ∧ l ∈ [1, 2]) [1, 2] (.num 0x3456) :=
  (part_of_store_iff _).2 rfl

/-- **A two-byte read of part of a stored word does not return its bytes swapped**: `0x5634`, below `2^16`, is not
returnable (a reading checking only the number bound, or each byte at any significance, admits it). -/
theorem part_of_store_not_swapped : ¬store32.Returns (fun w l => w = 0 ∧ l ∈ [1, 2]) [1, 2] (.num 0x5634) :=
  fun h => absurd ((part_of_store_iff _).1 h) (by decide)

/-- **A two-byte read of part of a stored word returns nothing above its two bytes**: `0x3456 + 2^16`, whose two low
bytes are the right ones, is not returnable (a reading checking only each byte's slice, without the number bound,
admits it). -/
theorem part_of_store_not_high_bit :
    ¬store32.Returns (fun w l => w = 0 ∧ l ∈ [1, 2]) [1, 2] (.num (0x3456 + 65536)) :=
  fun h => absurd ((part_of_store_iff _).1 h) (by decide)

/-- One thread's write of `0x123456`, wider than its footprint, to the two bytes `0` and `1` (event `0`), beside
`initial`'s zero bytes: a write's number need not fit its footprint (a copy writes what its read returned, the
allocation's address store writes `unitCols * b` unreduced, `Step.lean`'s `tcgen05.alloc`). -/
private def wide16 : Exec (ids Unit Nat Nat Nat) Nat :=
  { initial with
    ev := fun e => if e = 0 then .own () ((), 0) 0 (.acc ⟨[0, 1], .write .weak 0x123456⟩) else initial.ev e }

/-- **A read of exactly a write's footprint returns that write's number modulo the footprint's width** (`Exec.Returns`):
reading bytes `0` and `1` from one write of `0x123456` to them returns `0x3456` and nothing else. -/
theorem whole_of_wide_iff (n : Nat) :
    wide16.Returns (fun w l => w = 0 ∧ l ∈ [0, 1]) [0, 1] (.num n) ↔ n = 0x3456 := by
  have hnobj : ∀ w l, w = 0 ∧ l ∈ [0, 1] → (wide16.wv w).obj = false := by
    rintro w l ⟨rfl, -⟩; rfl
  constructor
  · intro h
    obtain ⟨⟨m, hm, hlt⟩, hs⟩ := h.2 hnobj
    obtain rfl := Val.num.inj hm
    have h0 := hs 0 0 0 0 0x56 ⟨rfl, by simp⟩ rfl (by decide) (by decide)
    have h1 := hs 0 1 1 1 0x34 ⟨rfl, by simp⟩ rfl (by decide) (by decide)
    simp [wide16, initial, Space.bits, Val.part, bits] at h0 h1 hlt
    omega
  · rintro rfl
    refine ⟨fun ⟨w, l, hs, ho⟩ => absurd ho (by rw [hnobj w l hs]; decide),
      fun _ => ⟨⟨_, rfl, by decide⟩, ?_⟩⟩
    rintro w l i j x ⟨rfl, -⟩ hi hj hx
    rcases i with _ | _ | i <;> simp at hi <;> subst hi <;>
      rcases j with _ | _ | j <;> simp [wide16, initial, Exec.fp, Ev.fp] at hj <;>
      simp [wide16, initial, Exec.wv, Exec.acc?, Op.mapR, Val.part, bits, Space.bits] at hx ⊢ <;> omega

/-- **A read of exactly a wider write's footprint returns its number reduced**: `0x3456` from one write of `0x123456`
to the read's two bytes. -/
theorem whole_of_wide : wide16.Returns (fun w l => w = 0 ∧ l ∈ [0, 1]) [0, 1] (.num 0x3456) :=
  (whole_of_wide_iff _).2 rfl

/-- **A read of exactly a wider write's footprint does not return its number unreduced**: `0x123456`, the write's whole
number, is not returnable (a reading giving a read from one write of its footprint that write's number admits it). -/
theorem whole_of_wide_not_unreduced :
    ¬wide16.Returns (fun w l => w = 0 ∧ l ∈ [0, 1]) [0, 1] (.num 0x123456) :=
  fun h => absurd ((whole_of_wide_iff _).1 h) (by decide)

/-- The number bytes hold, least significant first. -/
def bytesNum : List Val → Nat
  | [] => 0
  | v :: vs => v.toNat + 256 * bytesNum vs

/-- **Bytes of numbers below `256` or leftover contents** (`bytesNum` reading leftover contents as 0, `Val.toNat`):
each number byte is their number's byte of its significance, and the number is below `256^k`. -/
theorem bytesNum_byte_or : ∀ {vs : List Val}, (∀ v ∈ vs, (∃ x < 256, v = .num x) ∨ v = .leftover) →
    bytesNum vs < 256 ^ vs.length ∧
      ∀ j (v : Val), vs[j]? = some v → v = .num (bytesNum vs / 256 ^ j % 256) ∨ v = .leftover
  | [], _ => ⟨by simp [bytesNum], fun j v h => by simp at h⟩
  | w :: vs, hb => by
    obtain ⟨ih1, ih2⟩ := bytesNum_byte_or (vs := vs) fun v hv => hb v (by simp [hv])
    have hw : w.toNat < 256 ∧ (w = .num w.toNat ∨ w = .leftover) := by
      rcases hb w (by simp) with ⟨x, hx, rfl⟩ | rfl
      · exact ⟨hx, .inl rfl⟩
      · exact ⟨by simp [Val.toNat], .inr rfl⟩
    have hd : (w.toNat + 256 * bytesNum vs) / 256 = bytesNum vs := by omega
    refine ⟨by simp only [bytesNum, List.length_cons, pow_succ']; have := hw.1; omega, fun j v h => ?_⟩
    rcases j with _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      rcases hw.2 with h | h
      · left; have := hw.1; simp only [bytesNum, pow_zero, Nat.div_one]
        rw [show (w.toNat + 256 * bytesNum vs) % 256 = w.toNat by omega]; exact h
      · exact .inr h
    · simp only [List.getElem?_cons_succ] at h
      rcases ih2 j v h with h' | h'
      · left; rw [h']; simp only [bytesNum, pow_succ', ← Nat.div_div_eq_div_mul, hd]
      · exact .inr h'

/-- Bytes of numbers below `256` are their number's bytes, of significance their index. -/
theorem bytesNum_byte {vs : List Val} (hb : ∀ v ∈ vs, ∃ x < 256, v = .num x) :
    ∀ j (v : Val), vs[j]? = some v → v = .num (bytesNum vs / 256 ^ j % 256) := fun j v h =>
  ((bytesNum_byte_or fun v hv => .inl (hb v hv)).2 j v h).resolve_right fun hl => by
    obtain ⟨x, -, hx⟩ := hb v (List.mem_of_getElem? h); rw [hx] at hl; cases hl

/-- Bytes of numbers below `256` hold a number below `256^k`. -/
theorem bytesNum_lt {vs : List Val} (hb : ∀ v ∈ vs, ∃ x < 256, v = .num x) : bytesNum vs < 256 ^ vs.length :=
  (bytesNum_byte_or fun v hv => .inl (hb v hv)).1

/-- The `k` bytes of a number below `256^k` hold it. -/
theorem bytesNum_eq : ∀ {vs : List Val} {y : Nat}, (∀ j (v : Val), vs[j]? = some v → v = .num (y / 256 ^ j % 256)) →
    y < 256 ^ vs.length → bytesNum vs = y
  | [], y, _, hy => by simp [bytesNum] at hy ⊢; omega
  | v :: vs, y, h, hy => by
    have ih := bytesNum_eq (vs := vs) (y := y / 256) (fun j w hw => by
      rw [h (j + 1) w (by simpa using hw), pow_succ', ← Nat.div_div_eq_div_mul])
      (by simp only [List.length_cons, pow_succ'] at hy; omega)
    obtain rfl := h 0 v rfl
    simp only [bytesNum, Val.toNat, ih, pow_zero, Nat.div_one]; omega


/-- A parameter's first `k` bytes, least significant first. -/
def Front.Var.locs (q : Var) (k : Nat) : List Loc := (List.range k).map (.byte q.name none)

theorem Front.Var.locs_get {q : Var} {k i : Nat} {l : Loc} :
    (q.locs k)[i]? = some l ↔ i < k ∧ l = .byte q.name none i := by
  simp only [Var.locs, List.getElem?_map]
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
    by_cases hi : i < k
    · rw [List.getElem?_range hi] at hj; cases hj; exact ⟨hi, rfl⟩
    · rw [List.getElem?_eq_none (by simpa using hi)] at hj; cases hj
  · rintro ⟨hi, rfl⟩; rw [List.getElem?_range hi]; rfl

variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- An initial value in an execution of a launch's runs is the launch's. -/
theorem init_val (hx : (ℓ.prog d).Executes runs X)
    (hu : ∀ (t : Fin ℓ.nctas × Fin ℓ.nthreads) (i : Nat) (r : StepOut Loc), (runs t)[i]? = some r → r.unit = [])
    {w : E} {l : Loc} {v : Val} (hw : X.ev w = .init l v) : v = ℓ.init d l := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  rcases Prog.name_cases hn hu w with ⟨l', -, hw'⟩ | ⟨_, _, _, _, _, -, -, hw'⟩
  · rw [hw] at hw'; obtain ⟨rfl, h⟩ := Event.init.inj hw'; exact h
  · rw [hw] at hw'; cases hw'

/-- **A load reading every byte from its initial value returns their number**: where every byte it reads is from an
initial value (`honly`) and the launch's initial values of its bytes are `a`'s (a parameter's argument,
`KLaunch.init_locs`, or an input's), the number it reads agrees with `a` on its width (`rv_of_inits`). -/
theorem load_of_inits (hx : (ℓ.prog d).ExecutesUpTo runs X) (h : X.Admitted) {r : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
    {i k : Nat} {fp : List Loc} {s : Strength Rd} {v : Val} {a : Nat}
    (hr : X.ev r = .own t (t, i) k (.acc ⟨fp, .read s .ret v⟩)) (hn : 0 < fp.length)
    (hinit : ∀ j l, fp[j]? = some l → ℓ.init d l = .num (a / 256 ^ j % 256)) (honly : ∀ w l, X.rf w l r → X.IsInit w) :
    ∃ y, v = .num y ∧ y % 256 ^ fp.length = a % 256 ^ fp.length := by
  obtain ⟨y, hy1, hy2⟩ := rv_of_inits h (by simp [Exec.Reads, Exec.acc?, hr, Op.reads])
    (Exec.not_init_own hr) (by simp [Exec.fp, hr, Ev.fp]) hn a honly
    (fun j l v w hl hw => by rw [hx.initial_value hw]; exact hinit j l hl)
    (fun l hl => by obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl; rw [hx.space]; exact init_num_bits ℓ d (hinit j l hj))
  exact ⟨y, by simpa [Exec.rv, hr, Op.rv?, Exec.acc?] using hy1, hy2⟩

end Lachesis

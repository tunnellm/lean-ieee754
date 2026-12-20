import FP.IEEE.Software.Sign
import Mathlib.Data.Prod.Lex

/-! Quiet total ordering for canonical binary words, including signed zeros and NaNs. -/
namespace FP.IEEE.Software
open Interchange

/-- The signless binary encoding ordered by exponent and trailing significand. -/
def magnitudeKey {I : Interchange} (f : Fields I) : ℕ ×ₗ ℕ :=
  toLex (f.exponent.toNat, f.fraction.toNat)

/-- Negative encodings precede positive encodings. Within the negative
half reverse the entire order, including the payload tie breaker. -/
def totalOrder (I : Interchange) (x y : I.Word) : Bool :=
  let a := Fields.unpack I x
  let b := Fields.unpack I y
  if a.negative = b.negative then
    if a.negative then decide (magnitudeKey b ≤ magnitudeKey a)
    else decide (magnitudeKey a ≤ magnitudeKey b)
  else a.negative

def totalOrderMag (I : Interchange) (x y : I.Word) : Bool :=
  decide (magnitudeKey (Fields.unpack I x) ≤ magnitudeKey (Fields.unpack I y))

theorem totalOrderMag_abs (I : Interchange) (x y : I.Word) :
    totalOrderMag I x y = totalOrder I (abs I x).value (abs I y).value := by
  simp [totalOrder, totalOrderMag, magnitudeKey, Fields.withSign]

theorem totalOrder_refl (I : Interchange) (x : I.Word) : totalOrder I x x = true := by
  simp [totalOrder]

theorem totalOrder_total (I : Interchange) (x y : I.Word) :
    totalOrder I x y = true ∨ totalOrder I y x = true := by
  unfold totalOrder
  cases hx : I.negative x <;> cases hy : I.negative y <;>
    simp [hx, hy, le_total]

theorem totalOrder_trans (I : Interchange) (x y z : I.Word) :
    totalOrder I x y = true → totalOrder I y z = true → totalOrder I x z = true := by
  unfold totalOrder
  cases hx : I.negative x <;> cases hy : I.negative y <;>
    cases hz : I.negative z <;> simp [hx, hy, hz]
  · exact le_trans
  · exact fun h g => le_trans g h

theorem totalOrder_antisymm (I : Interchange) (x y : I.Word)
    (h : totalOrder I x y = true) (g : totalOrder I y x = true) : x = y := by
  suffices ∀ a b : Fields I, totalOrder I a.pack b.pack = true →
      totalOrder I b.pack a.pack = true → a = b by
    simpa using congrArg Fields.pack (this (Fields.unpack I x) (Fields.unpack I y)
      (by simpa) (by simpa))
  rintro ⟨s,e,f⟩ ⟨t,d,m⟩
  cases s <;> cases t <;> simp [totalOrder, magnitudeKey, Prod.Lex.toLex_le_toLex,
    ← BitVec.toNat_inj] <;> omega

theorem totalOrderMag_tie (I : Interchange) (x y : I.Word) :
    totalOrderMag I x y = true ∧ totalOrderMag I y x = true ↔
      (abs I x).value = (abs I y).value := by
  rw [totalOrderMag_abs, totalOrderMag_abs]
  exact ⟨fun h => totalOrder_antisymm I _ _ h.1 h.2, fun h => by simp [h, totalOrder_refl]⟩

theorem totalOrder_zeros (I : Interchange) (s t : Bool) :
    totalOrder I (Datum.zero s).encode (Datum.zero t).encode = (s || !t) := by
  cases s <;> cases t <;> simp [totalOrder, Datum.encode, Datum.fields]

theorem totalOrderMag_total (I : Interchange) (x y : I.Word) :
    totalOrderMag I x y = true ∨ totalOrderMag I y x = true := by
  simp [totalOrderMag, le_total]

theorem totalOrderMag_trans (I : Interchange) (x y z : I.Word) :
    totalOrderMag I x y = true → totalOrderMag I y z = true → totalOrderMag I x z = true := by
  simp only [totalOrderMag, decide_eq_true_eq]
  exact le_trans

private theorem fraction_parts (I : Interchange) [I.Valid]
    (f : BitVec I.format.fractionBits) :
    f.toNat = (if I.quietBit f then 2 ^ (I.format.fractionBits - 1) else 0) +
      (I.payload f).toNat := by
  let n := I.format.fractionBits - 1
  have hn : I.format.fractionBits = n + 1 := by
    have := Valid.fraction_pos (I := I)
    unfold n
    omega
  have hb := f.isLt
  conv at hb => rhs; rw [hn, pow_succ, Nat.mul_comm]
  have hd : f.toNat / 2 ^ n < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hb
  have hs := Nat.mod_add_div f.toNat (2 ^ n)
  have hq : I.quietBit f = decide (f.toNat / 2 ^ n % 2 = 1) := by
    exact Nat.testBit_eq_decide_div_mod_eq
  have hm : (I.payload f).toNat = f.toNat % 2 ^ n := by simp [Interchange.payload, n]
  rw [hq, hm, Nat.mod_eq_of_lt hd]
  generalize f.toNat / 2 ^ n = k at hd hs ⊢
  interval_cases k <;> simp [n] at hs ⊢ <;> omega

section
variable {I : Interchange} [I.Valid]

private theorem compare_fraction (f g : BitVec I.format.fractionBits) :
    f.toNat ≤ g.toNat ↔
      (I.quietBit f = false ∧ I.quietBit g = true) ∨
      (I.quietBit f = I.quietBit g ∧ (I.payload f).toNat ≤ (I.payload g).toNat) := by
  rw [fraction_parts I f, fraction_parts I g]
  have hf := (I.payload f).isLt
  have hg := (I.payload g).isLt
  cases I.quietBit f <;> cases I.quietBit g <;> simp <;> omega

/-- The same-sign NaN policy orders signaling before quiet, then by increasing
payload, with both choices reversed for a negative sign. -/
theorem totalOrder_nan (a b : Datum I) (ha : a.isNaN = true) (hb : b.isNaN = true)
    (hs : a.fields.negative = b.fields.negative) :
    totalOrder I a.encode b.encode = true ↔
      let x := if a.fields.negative then b else a
      let y := if a.fields.negative then a else b
      (x.isSignaling = true ∧ y.isSignaling = false) ∨
      (x.isSignaling = y.isSignaling ∧
        (I.payload x.fields.fraction).toNat ≤ (I.payload y.fields.fraction).toNat) := by
  have parts : ∀ d : Datum I, d.isNaN = true →
      d.fields.exponent = BitVec.allOnes I.exponentBits ∧
      I.quietBit d.fields.fraction = !d.isSignaling := by
    intro d h
    cases d <;> simp_all [Datum.fields, Datum.isNaN, Datum.isSignaling]
  obtain ⟨ea, qa⟩ := parts a ha
  obtain ⟨eb, qb⟩ := parts b hb
  simp only [totalOrder, Datum.encode, Fields.unpack_pack, ← hs, if_true]
  cases a.fields.negative <;>
    simp [magnitudeKey, Prod.Lex.toLex_le_toLex, ea, eb, compare_fraction (I := I), qa, qb]
end

private def magnitude (I : Interchange) (e f : ℕ) : ℚ :=
  ((if e = 0 then 0 else (2 : ℚ) ^ I.format.fractionBits) + f) *
    2 ^ ((max 1 (e : ℤ)) - I.bias - I.format.fractionBits)

private theorem magnitude_nonneg (I : Interchange) (e f : ℕ) :
    0 ≤ magnitude I e f := by
  unfold magnitude
  split <;> positivity

private theorem magnitude_lt (I : Interchange) {e d f g : ℕ}
    (hf : f < 2 ^ I.format.fractionBits)
    (h : e < d ∨ e = d ∧ f < g) :
    magnitude I e f < magnitude I d g := by
  unfold magnitude
  rcases h with hed | ⟨rfl,hfg⟩
  · rw [if_neg (show d ≠ 0 by omega)]
    have hf' : (f : ℚ) < 2 ^ I.format.fractionBits := by exact_mod_cast hf
    have hd : (0 : ℚ) ≤ g := by positivity
    by_cases he : e = 0
    · rw [if_pos he, zero_add]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        (by linarith) (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    rw [if_neg he]
    let k := max 1 (e : ℤ) - I.bias - I.format.fractionBits
    calc
      _ < (2 ^ I.format.fractionBits + (g : ℚ)) * 2 * 2 ^ k :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = (2 ^ I.format.fractionBits + (g : ℚ)) * 2 ^ (k + 1) := by
        rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (by norm_num) (by unfold k; omega)) (by positivity)
  · exact mul_lt_mul_of_pos_right (by gcongr) (by positivity)

private theorem rational_eq {I : Interchange} (a : Fields I) :
    a.rationalValue = (if a.negative then -1 else 1) *
      magnitude I a.exponent.toNat a.fraction.toNat := by
  have he : a.exponent.toNat = 0 ↔ a.exponent = 0 := by rw [← BitVec.toNat_inj]; rfl
  by_cases hz : a.exponent = 0
  · simp [Fields.rationalValue, magnitude, hz, I.emin_eq]
  · have hn := mt he.mp hz
    have hm : (1 : ℤ) ≤ a.exponent.toNat := by omega
    simp only [Fields.rationalValue, magnitude, if_neg hz, if_neg hn, max_eq_right hm,
      Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

private theorem magnitude_le {I : Interchange} (a b : Fields I) :
    magnitudeKey a ≤ magnitudeKey b ↔
      magnitude I a.exponent.toNat a.fraction.toNat ≤
      magnitude I b.exponent.toNat b.fraction.toNat := by
  have strict : ∀ x y : Fields I, magnitudeKey x < magnitudeKey y →
      magnitude I x.exponent.toNat x.fraction.toNat <
      magnitude I y.exponent.toNat y.fraction.toNat :=
    fun x _ h => magnitude_lt I x.fraction.isLt (Prod.Lex.toLex_lt_toLex.mp h)
  constructor
  · intro h
    rcases h.eq_or_lt with e | l
    · simp [magnitudeKey] at e
      rw [e.1,e.2]
    · exact (strict a b l).le
  · exact fun h => le_of_not_gt fun h' => (strict b a h').not_ge h

/-- Numeric agreement with the zero tie broken by sign. -/
theorem totalOrder_finite (I : Interchange) (x y : I.Word) (a b : ℚ)
    (ha : (Datum.decode I x).toRat? = some a) (hb : (Datum.decode I y).toRat? = some b) :
    totalOrder I x y = true ↔ a < b ∨ a = b ∧ (I.negative x = true ∨ I.negative y = false) := by
  have proj : ∀ w : I.Word, ∀ q : ℚ, (Datum.decode I w).toRat? = some q →
      (Fields.unpack I w).rationalValue = q := by
    intro w q h
    unfold Datum.toRat? at h
    split at h
    · simpa [Datum.decode] using Option.some.inj h
    · contradiction
  rw [← proj x a ha, ← proj y b hb, rational_eq, rational_eq]
  have h₁ := magnitude_nonneg I (I.exponent x) (I.fraction x)
  have h₂ := magnitude_nonneg I (I.exponent y) (I.fraction y)
  cases hx : I.negative x <;> cases hy : I.negative y <;>
    simp [totalOrder, hx, hy, magnitude_le]
  · exact le_iff_lt_or_eq
  · linarith
  · exact le_iff_lt_or_eq.mp (by linarith)
  · rw [eq_comm]; exact le_iff_lt_or_eq

private theorem number_lt_nan {I : Interchange} [I.Valid] (a b : Datum I)
    (ha : a.isNaN = false) (hb : b.isNaN = true) : magnitudeKey a.fields < magnitudeKey b.fields := by
  have hn : b.fields.exponent = BitVec.allOnes I.exponentBits ∧
      0 < b.fields.fraction.toNat := by
    cases b <;> simp [Datum.isNaN, Datum.fields] at hb ⊢
    all_goals
      rename_i hf _
      exact Nat.pos_of_ne_zero fun h => hf (BitVec.eq_of_toNat_eq (by simpa using h))
  have he := a.fields.exponent.isLt
  by_cases h : a.fields.exponent = BitVec.allOnes I.exponentBits
  · have hf : a.fields.fraction.toNat = 0 := by
      have hp := Valid.exponent_pos (I := I)
      cases a <;> simp [Datum.fields, Datum.isNaN] at ha h ⊢ <;> grind
    simp [magnitudeKey, Prod.Lex.toLex_lt_toLex, h, hn.1, hf, hn.2]
  · rw [← BitVec.toNat_inj, BitVec.toNat_allOnes] at h
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    simp only [hn.1, BitVec.toNat_allOnes]
    omega

theorem totalOrder_nan_number {I : Interchange} [I.Valid] (a b : Datum I)
    (ha : a.isNaN = true) (hb : b.isNaN = false) :
    totalOrder I a.encode b.encode = a.fields.negative ∧
    totalOrder I b.encode a.encode = !a.fields.negative := by
  have h := number_lt_nan b a hb ha
  cases hs : a.fields.negative <;> cases ht : b.fields.negative <;>
    simp [totalOrder, Datum.encode, hs, ht, h.le, h.not_ge]

theorem totalOrder_opposite_signs (I : Interchange) (x y : I.Word)
    (h : I.negative x ≠ I.negative y) : totalOrder I x y = I.negative x := by
  simp [totalOrder, h]

theorem totalOrder_infinity_finite {I : Interchange} [I.Valid] (s : Bool) (a : Datum I)
    (ha : a.isFinite = true) :
    totalOrder I (Datum.infinity s).encode a.encode = s ∧
    totalOrder I a.encode (Datum.infinity s).encode = !s := by
  have he : a.fields.exponent ≠ BitVec.allOnes I.exponentBits := by
    have hp := Valid.exponent_pos (I := I)
    cases a <;> simp [Datum.fields, Datum.isFinite] at ha ⊢ <;> grind
  have h : magnitudeKey a.fields < magnitudeKey (Datum.infinity (I := I) s).fields := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    rw [Ne, ← BitVec.toNat_inj, BitVec.toNat_allOnes] at he
    have := a.fields.exponent.isLt
    change a.fields.exponent.toNat < (BitVec.allOnes I.exponentBits).toNat
    rw [BitVec.toNat_allOnes]
    omega
  have hs : (Datum.infinity (I := I) s).fields.negative = s := rfl
  cases s <;> cases ht : a.fields.negative <;>
    simp [totalOrder, Datum.encode, hs, ht, h.le, h.not_ge]

end FP.IEEE.Software

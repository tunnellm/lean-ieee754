import FP.IEEE.Software.HexParsing
import FP.IEEE.Software.IntegralRounding

/-! Precision selection for a normalized hexadecimal significand. A requested
precision counts hex digits after the point. A carry writes a leading 2.
The exponent is unbounded, even when the rounded text exceeds maxFinite. -/
namespace FP.IEEE.Software.Hex
open Interchange

def places (I : Interchange) (requested : Option ℕ) : ℕ :=
  requested.getD ((I.format.fractionBits + 3) / 4)

def leading (I : Interchange) (w : I.Word) : ℤ :=
  I.scaleExponent w + (Nat.log 2 (I.mantissa w) : ℤ)

def shift (I : Interchange) (w : I.Word) (n : ℕ) : ℤ :=
  4 * (n : ℤ) - (Nat.log 2 (I.mantissa w) : ℤ)

def scaled (I : Interchange) (w : I.Word) (n : ℕ) : ℚ :=
  hexRational (I.negative w) (I.mantissa w) (shift I w n)

def select (I : Interchange) (w : I.Word) (n : ℕ) (mode : RoundingMode) :=
  roundIntWithInexact mode (scaled I w n)

variable (I : Interchange) (w : I.Word) (n : ℕ) (mode : RoundingMode)

/-- The chosen exponent is the actual binade of every nonzero finite
source. The same field calculation applies to subnormal words. -/
theorem leading_bounds (hm : I.mantissa w ≠ 0) :
    (2 : ℝ) ^ leading I w ≤ |I.value w| ∧ |I.value w| < (2 : ℝ) ^ (leading I w + 1) := by
  have h := hexOrder_bounds (I.negative w) (I.scaleExponent w) hm
  have he : hexOrder (I.mantissa w) (I.scaleExponent w) = leading I w := add_comm _ _
  rw [he] at h
  have hv : I.value w = (hexRational (I.negative w) (I.mantissa w) (I.scaleExponent w) : ℝ) := by
    cases hs : I.negative w <;> simp [Interchange.value, hexRational, hs]
  rw [hv]
  constructor
  · simpa using (Rat.cast_le (K := ℝ)).mpr h.1
  · simpa using (Rat.cast_lt (K := ℝ)).mpr h.2

theorem scaled_value :
    (scaled I w n : ℝ) = I.value w / (2 : ℝ) ^ (leading I w - 4 * n) := by
  have h : shift I w n = I.scaleExponent w - (leading I w - 4 * n) := by
    unfold leading shift
    omega
  unfold scaled hexRational
  rw [h, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
  cases hs : I.negative w <;> simp [Interchange.value, hs, mul_div_assoc, neg_div]

theorem selection :
    let a := select I w n mode
    let step := (2 : ℝ) ^ (leading I w - 4 * n)
    a.1 = Spec.roundInteger mode (I.value w / step) ∧
    (a.2 = true ↔ (a.1 : ℝ) * step ≠ I.value w) := by
  have h := roundIntWithInexact_spec mode (scaled I w n)
  dsimp only at h ⊢
  rw [scaled_value, ne_eq, eq_div_iff (by positivity)] at h
  exact h

theorem digits_bounds (hm : I.mantissa w ≠ 0) :
    16 ^ n ≤ (select I w n mode).1.natAbs ∧
    (select I w n mode).1.natAbs ≤ 2 * 16 ^ n := by
  have h := hexOrder_bounds (I.negative w) (shift I w n) hm
  have he : hexOrder (I.mantissa w) (shift I w n) = ((4*n : ℕ) : ℤ) := by
    simp [hexOrder, shift]
  rw [he, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, zpow_natCast, pow_mul] at h
  norm_num at h
  have hl := roundInt_abs_ge mode (scaled I w n) (16 ^ n) (by
    simpa [scaled] using h.1)
  have hu := roundInt_abs_le mode (scaled I w n) (2 * 16 ^ n) (by
    simpa [scaled, mul_comm] using h.2)
  change 16 ^ n ≤ (roundInt mode (scaled I w n)).natAbs ∧
    (roundInt mode (scaled I w n)).natAbs ≤ 2 * 16 ^ n
  rw [← Int.natCast_natAbs] at hl hu
  omega

theorem digits_fit : (select I w n mode).1.natAbs < 16 ^ (n + 1) := by
  by_cases hm : I.mantissa w = 0
  · simp [select, roundIntWithInexact, scaled, hm]
  · have h := (digits_bounds I w n mode hm).2
    rw [pow_succ]
    have : 0 < 16 ^ n := by positivity
    omega

theorem signed_digits :
    let k := (select I w n mode).1
    (if I.negative w then -(k.natAbs : ℤ) else (k.natAbs : ℤ)) = k := by
  let q := scaled I w n
  have h := abs_lt.mp (roundInt_error_lt_one mode q)
  change (if I.negative w then -((roundInt mode q).natAbs : ℤ)
    else ((roundInt mode q).natAbs : ℤ)) = _
  cases hs : I.negative w
  · have hq : 0 ≤ q := by simp [q, scaled, hexRational, hs]; positivity
    have hi : -1 < roundInt mode q := by
      have : -1 < (roundInt mode q : ℚ) := by linarith
      exact_mod_cast this
    change ((roundInt mode q).natAbs : ℤ) = roundInt mode q
    omega
  · have hq : q ≤ 0 := by simp [q, scaled, hexRational, hs]; positivity
    have hi : roundInt mode q < 1 := by
      have : (roundInt mode q : ℚ) < 1 := by linarith
      exact_mod_cast this
    change -((roundInt mode q).natAbs : ℤ) = roundInt mode q
    omega

theorem sufficient (h : I.format.fractionBits ≤ 4 * n) :
    ((select I w n mode).1 : ℚ) = scaled I w n ∧ (select I w n mode).2 = false := by
  have hf : I.fraction w < 2 ^ I.format.fractionBits := Nat.mod_lt _ (by positivity)
  have hm : I.mantissa w < 2 ^ (I.format.fractionBits + 1) := by
    rw [pow_succ]
    unfold Interchange.mantissa
    split <;> omega
  have hl : Nat.log 2 (I.mantissa w) < I.format.fractionBits + 1 := by
    by_cases hz : I.mantissa w = 0
    · simp [hz]
    exact Nat.log_lt_of_lt_pow hz hm
  have hn : 0 ≤ shift I w n := by unfold shift; omega
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le hn
  have hi : ∃ z : ℤ, scaled I w n = (z : ℚ) := by
    refine ⟨(if I.negative w then -1 else 1) * ((I.mantissa w : ℤ) * 2 ^ k), ?_⟩
    cases hs : I.negative w <;> simp [scaled, hexRational, hs, hk]
  obtain ⟨z,hz⟩ := hi
  simp [select, roundIntWithInexact, hz]

end FP.IEEE.Software.Hex

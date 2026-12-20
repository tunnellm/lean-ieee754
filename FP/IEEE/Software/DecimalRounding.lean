import FP.IEEE.Software.DecimalParsing

/-! Exact rational rounding to a prescribed number of significant decimal digits. -/
namespace FP.IEEE.Software

/-- The lattice exponent for a nonzero input. `places` counts the digits
after the leading digit. -/
def decimalRoundingScale (places : Nat) (q : ℚ) : Int := Int.log 10 |q| - places

/-- Magnitude and scale of a normalized decimal significand. -/
structure RoundedDecimal where
  coefficient : Nat
  scale : Int
  deriving DecidableEq, Repr

/-- Select the signed rounded integer at the input decade's spacing, then
carry into the next decade if the magnitude reaches the upper endpoint. -/
def roundSignificantDecimal (mode : RoundingMode) (places : Nat) (q : ℚ) : RoundedDecimal :=
  if q = 0 then ⟨0, 0⟩
  else
    let scale := decimalRoundingScale places q
    let n := (roundInt mode (q / (10 : ℚ) ^ scale)).natAbs
    if n = 10 ^ (places + 1) then ⟨10 ^ places, scale + 1⟩ else ⟨n, scale⟩

theorem roundSignificantDecimal_carry (mode : RoundingMode) (places : Nat) {q : ℚ}
    (hq : q ≠ 0)
    (hcarry : (roundInt mode (q / (10 : ℚ) ^ decimalRoundingScale places q)).natAbs =
      10 ^ (places + 1)) :
    roundSignificantDecimal mode places q = ⟨10 ^ places, decimalRoundingScale places q + 1⟩ := by
  simp [roundSignificantDecimal, hq, hcarry]

private theorem decimal_scaled_bounds (places : Nat) {q : ℚ} (hq : q ≠ 0) :
    (10 : ℚ) ^ places ≤ |q / (10 : ℚ) ^ decimalRoundingScale places q| ∧
    |q / (10 : ℚ) ^ decimalRoundingScale places q| < (10 : ℚ) ^ (places + 1) := by
  let h := (10 : ℚ) ^ decimalRoundingScale places q
  have hh : 0 < h := by dsimp [h]; positivity
  change _ ≤ |q / h| ∧ |q / h| < _
  rw [abs_div, abs_of_pos hh, le_div_iff₀ hh, div_lt_iff₀ hh]
  have hl : (10 : ℚ) ^ places * h = (10 : ℚ) ^ Int.log 10 |q| := by
    rw [← zpow_natCast]
    rw [← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
    congr 1
    simp [decimalRoundingScale]
  have hu : (10 : ℚ) ^ (places + 1) * h = (10 : ℚ) ^ (Int.log 10 |q| + 1) := by
    rw [pow_succ, mul_right_comm, hl, zpow_add_one₀ (by norm_num : (10 : ℚ) ≠ 0)]
  rw [hl, hu]
  exact ⟨Int.zpow_log_le_self (by decide : 1 < 10) (abs_pos.mpr hq),
    Int.lt_zpow_succ_log_self (by decide : 1 < 10) _⟩

private theorem decimal_integer_bounds (mode : RoundingMode) (places : Nat)
    {q : ℚ} (hq : q ≠ 0) :
    let n := (roundInt mode (q / (10 : ℚ) ^ decimalRoundingScale places q)).natAbs
    10 ^ places ≤ n ∧ n ≤ 10 ^ (places + 1) := by
  have ⟨hl, hu⟩ := decimal_scaled_bounds places hq
  have h₁ := roundInt_abs_ge mode _ (10 ^ places) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hl)
  have h₂ := roundInt_abs_le mode _ (10 ^ (places + 1))
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hu)
  rw [← Int.natCast_natAbs] at h₁ h₂
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem roundSignificantDecimal_coefficient (mode : RoundingMode) (places : Nat)
    {q : ℚ} (hq : q ≠ 0) :
    let r := roundSignificantDecimal mode places q
    10 ^ places ≤ r.coefficient ∧ r.coefficient < 10 ^ (places + 1) := by
  have h := decimal_integer_bounds mode places hq
  simp only [roundSignificantDecimal, hq, if_false]
  split
  · exact ⟨le_rfl, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)⟩
  · exact ⟨h.1, lt_of_le_of_ne h.2 (by assumption)⟩

private theorem signed_natAbs_roundInt (mode : RoundingMode) {x : ℚ} (hx : 1 ≤ |x|) :
    Text.signedInt (decide (x < 0)) (roundInt mode x).natAbs = roundInt mode x := by
  have he := abs_lt.mp (roundInt_error_lt_one mode x)
  by_cases hn : x < 0
  · have h : (roundInt mode x : ℚ) < 0 := by
      rw [abs_of_neg hn] at hx
      linarith [he.2]
    have hi : roundInt mode x < 0 := by exact_mod_cast h
    simp [Text.signedInt, hn, abs_of_neg hi]
  · have h : 0 < (roundInt mode x : ℚ) := by
      rw [abs_of_nonneg (le_of_not_gt hn)] at hx
      linarith [he.1]
    have hi : 0 ≤ roundInt mode x := by exact_mod_cast h.le
    simp [Text.signedInt, hn, Int.natAbs_of_nonneg hi]

/-- The carried coefficient has exactly the value obtained by rounding the
scaled rational once on the integer lattice in the selected mode. -/
theorem roundSignificantDecimal_value (mode : RoundingMode) (places : Nat) (q : ℚ) :
    let scale := decimalRoundingScale places q
    let r := roundSignificantDecimal mode places q
    decimalRational (decide (q < 0)) r.coefficient r.scale =
      (roundInt mode (q / (10 : ℚ) ^ scale) : ℚ) * (10 : ℚ) ^ scale := by
  by_cases hq : q = 0
  · simp [hq, roundSignificantDecimal]
  let scale := decimalRoundingScale places q
  let h := (10 : ℚ) ^ scale
  let k := roundInt mode (q / h)
  have hh : 0 < h := by dsimp [h]; positivity
  have hs : (q / h < 0) ↔ q < 0 := by rw [div_lt_iff₀ hh, zero_mul]
  have hk := signed_natAbs_roundInt mode
    ((one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 10)).trans (decimal_scaled_bounds places hq).1)
  change Text.signedInt (decide (q / h < 0)) k.natAbs = k at hk
  simp only [hs] at hk
  have hr (n : Nat) (e : Int) : decimalRational (decide (q < 0)) n e =
      (Text.signedInt (decide (q < 0)) n : ℚ) * (10 : ℚ) ^ e := by
    by_cases hn : q < 0 <;> simp [decimalRational, Text.signedInt, hn]
  change decimalRational (decide (q < 0)) (roundSignificantDecimal mode places q).coefficient
    (roundSignificantDecimal mode places q).scale = (k : ℚ) * h
  unfold roundSignificantDecimal
  rw [if_neg hq]
  change decimalRational (decide (q < 0))
    (if k.natAbs = 10 ^ (places + 1) then RoundedDecimal.mk (10 ^ places) (scale + 1)
      else ⟨k.natAbs, scale⟩).coefficient
    (if k.natAbs = 10 ^ (places + 1) then RoundedDecimal.mk (10 ^ places) (scale + 1)
      else ⟨k.natAbs, scale⟩).scale = (k : ℚ) * h
  split_ifs with hc
  · rw [← hk, hc, hr, zpow_add_one₀ (by norm_num : (10 : ℚ) ≠ 0)]
    by_cases hn : q < 0 <;> simp [Text.signedInt, hn, pow_succ, h] <;> ring
  · exact (hr _ _).trans (by rw [hk])

/-- A nearest decimal conversion has absolute error at most half its input
decade's spacing, which is bounded in terms of the magnitude and precision. -/
theorem roundSignificantDecimal_nearest_error (mode : RoundingMode)
    (hm : mode = .nearestEven ∨ mode = .nearestAway) (places : Nat) (q : ℚ) :
    let r := roundSignificantDecimal mode places q
    |decimalRational (decide (q < 0)) r.coefficient r.scale - q| ≤
      |q| / (2 * (10 : ℚ) ^ places) := by
  by_cases hq : q = 0
  · simp [hq, roundSignificantDecimal]
  let h := (10 : ℚ) ^ decimalRoundingScale places q
  have hh : 0 < h := by dsimp [h]; positivity
  dsimp only
  rw [roundSignificantDecimal_value]
  change |(roundInt mode (q / h) : ℚ) * h - q| ≤ _
  have hf : (roundInt mode (q / h) : ℚ) * h - q =
      ((roundInt mode (q / h) : ℚ) - q / h) * h := by field_simp
  rw [hf, abs_mul, abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_right (roundInt_nearest_error mode hm _) hh.le).trans ?_
  have hlo := (decimal_scaled_bounds places hq).1
  change (10 : ℚ) ^ places ≤ |q / h| at hlo
  rw [abs_div, abs_of_pos hh, le_div_iff₀ hh] at hlo
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hlo]

/-- Decimal values with at most `places + 1` significant digits and an
unbounded exponent. Shorter significands may be padded with trailing zeros. -/
def DecimalRepresentable (places : Nat) (z : ℚ) : Prop :=
  ∃ (n e : Int), |(n : ℚ)| < (10 : ℚ) ^ (places + 1) ∧ z = (n : ℚ) * (10 : ℚ) ^ e

theorem roundSignificantDecimal_representable (mode : RoundingMode) (places : Nat) (q : ℚ) :
    let r := roundSignificantDecimal mode places q
    DecimalRepresentable places (decimalRational (decide (q < 0)) r.coefficient r.scale) := by
  dsimp only
  by_cases hq : q = 0
  · subst q
    exact ⟨0, 0, by simp,
      by simp [roundSignificantDecimal]⟩
  let r := roundSignificantDecimal mode places q
  have hr : (r.coefficient : ℚ) < (10 : ℚ) ^ (places + 1) := by
    exact_mod_cast (roundSignificantDecimal_coefficient mode places hq).2
  by_cases hn : q < 0
  · exact ⟨-(r.coefficient : Int), r.scale, by simpa using hr,
      by simp [decimalRational, hn, r]⟩
  · exact ⟨r.coefficient, r.scale, by simpa using hr,
      by simp [decimalRational, hn, r]⟩

private theorem decimal_lattice_of_magnitude (places : Nat) (scale : Int) {z : ℚ}
    (hz : DecimalRepresentable places z) (hlo : (10 : ℚ)^places * (10 : ℚ)^scale ≤ |z|) :
    ∃ k : Int, z = (k : ℚ) * (10 : ℚ)^scale := by
  obtain ⟨n, e, hn, rfl⟩ := hz
  by_cases he : scale ≤ e
  · refine ⟨n * (10 : Int) ^ (e - scale).toNat, ?_⟩
    push_cast
    rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he),
      ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), sub_add_cancel]
  · have hq : 0 < (10 : ℚ)^e := by positivity
    rw [abs_mul, abs_of_pos hq] at hlo
    have h₁ := mul_lt_mul_of_pos_right hn hq
    rw [pow_succ, mul_assoc, mul_comm 10, ← zpow_add_one₀ (by norm_num : (10 : ℚ) ≠ 0)] at h₁
    have h₂ : (10 : ℚ) ^ (e + 1) ≤ (10 : ℚ)^scale :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact ((not_lt_of_ge hlo) (h₁.trans_le (mul_le_mul_of_nonneg_left h₂ (by positivity)))).elim

/-- Clipping any candidate to the signed decade preserves the side of the
input. The clipped candidate lies on the rounding lattice. -/
private theorem decimal_lattice_between (places : Nat) {q z : ℚ}
    (hq : q ≠ 0) (hz : DecimalRepresentable places z) :
    let h := (10 : ℚ)^decimalRoundingScale places q
    ∃ k : Int, (z ≤ q → z ≤ (k : ℚ) * h ∧ (k : ℚ) * h ≤ q) ∧
      (q ≤ z → q ≤ (k : ℚ) * h ∧ (k : ℚ) * h ≤ z) := by
  let scale := decimalRoundingScale places q
  let h : ℚ := (10 : ℚ)^scale
  let A : Int := 10 ^ places
  let B : Int := 10 ^ (places + 1)
  let lo := if q < 0 then -B else A
  let hi := if q < 0 then -A else B
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨ha, hb⟩ := decimal_scaled_bounds places hq
  change (10 : ℚ)^places ≤ |q / h| at ha
  change |q / h| < (10 : ℚ) ^ (places + 1) at hb
  rw [abs_div, abs_of_pos hh, le_div_iff₀ hh] at ha
  rw [abs_div, abs_of_pos hh, div_lt_iff₀ hh] at hb
  have hl : (lo : ℚ) * h ≤ q := by
    by_cases hn : q < 0
    · rw [abs_of_neg hn] at hb
      simp only [lo, hn, if_true, B, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, neg_mul]
      linarith
    · simpa [lo, hn, A, abs_of_nonneg (le_of_not_gt hn)] using ha
  have hu : q ≤ (hi : ℚ) * h := by
    by_cases hn : q < 0
    · rw [abs_of_neg hn] at ha
      simp only [hi, hn, if_true, A, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, neg_mul]
      linarith
    · simpa [hi, hn, B, abs_of_nonneg (le_of_not_gt hn)] using hb.le
  rcases lt_or_ge z ((lo : ℚ) * h) with hzl | hzl
  · exact ⟨lo, fun _ => ⟨hzl.le, hl⟩, fun hqz => (not_lt_of_ge (hl.trans hqz) hzl).elim⟩
  rcases lt_or_ge ((hi : ℚ) * h) z with hzu | hzu
  · exact ⟨hi, fun hzq => (not_lt_of_ge (hzq.trans hu) hzu).elim, fun _ => ⟨hu, hzu.le⟩⟩
  have hA : (10 : ℚ)^places * h ≤ |z| := by
    by_cases hn : q < 0
    · simp only [hi, hn, if_true, A, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, neg_mul] at hzu
      linarith [neg_abs_le z]
    · have h₁ : (10 : ℚ) ^ places * h ≤ z := by simpa [lo, A, hn] using hzl
      exact h₁.trans (le_abs_self z)
  obtain ⟨k, hk⟩ := decimal_lattice_of_magnitude places scale hz hA
  exact ⟨k, fun h => ⟨hk.le, hk.symm.le.trans h⟩, fun h => ⟨h.trans hk.le, hk.symm.le⟩⟩

/-- Whole-set nearest or directed optimality on the unbounded decimal format. -/
theorem roundSignificantDecimal_optimal (mode : RoundingMode) (places : Nat) (q : ℚ) :
    let r := roundSignificantDecimal mode places q
    let v := decimalRational (decide (q < 0)) r.coefficient r.scale
    match mode with
    | .nearestEven | .nearestAway =>
        ∀ z, DecimalRepresentable places z → |v - q| ≤ |z - q|
    | .towardNegative => v ≤ q ∧ ∀ z, DecimalRepresentable places z → z ≤ q → z ≤ v
    | .towardPositive => q ≤ v ∧ ∀ z, DecimalRepresentable places z → q ≤ z → v ≤ z
    | .towardZero =>
        if q < 0 then q ≤ v ∧ ∀ z, DecimalRepresentable places z → q ≤ z → v ≤ z
        else v ≤ q ∧ ∀ z, DecimalRepresentable places z → z ≤ q → z ≤ v := by
  dsimp only
  rw [roundSignificantDecimal_value]
  by_cases hq : q = 0
  · subst q
    cases mode <;> simp [abs_nonneg]
  let h := (10 : ℚ)^decimalRoundingScale places q
  have hh : 0 < h := by dsimp [h]; positivity
  have down : (roundInt .towardNegative (q / h) : ℚ) * h ≤ q ∧
      ∀ z, DecimalRepresentable places z → z ≤ q → z ≤ (roundInt .towardNegative (q / h) : ℚ) * h := by
    refine ⟨(le_div_iff₀ hh).mp (roundInt_down _).1, ?_⟩
    intro z hz hzq
    obtain ⟨k, hk, _⟩ := decimal_lattice_between places hq hz
    have hk' := (roundInt_down _).2 k ((le_div_iff₀ hh).mpr (hk hzq).2)
    exact (hk hzq).1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hh.le)
  have up : q ≤ (roundInt .towardPositive (q / h) : ℚ) * h ∧
      ∀ z, DecimalRepresentable places z → q ≤ z → (roundInt .towardPositive (q / h) : ℚ) * h ≤ z := by
    refine ⟨(div_le_iff₀ hh).mp (roundInt_up _).1, ?_⟩
    intro z hz hqz
    obtain ⟨k, _, hk⟩ := decimal_lattice_between places hq hz
    have hk' := (roundInt_up _).2 k ((div_le_iff₀ hh).mpr (hk hqz).1)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hh.le).trans (hk hqz).2
  have near (m : RoundingMode) (hm : m = .nearestEven ∨ m = .nearestAway)
      (z : ℚ) (hz : DecimalRepresentable places z) :
      |(roundInt m (q / h) : ℚ) * h - q| ≤ |z - q| := by
    obtain ⟨k, hd, hu⟩ := decimal_lattice_between places hq hz
    have hd' (n : Int) : |(n : ℚ) - q / h| * h = |(n : ℚ) * h - q| := by
      rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh]
      congr 1
      field_simp
    have hk := mul_le_mul_of_nonneg_right (roundInt_nearest m hm (q / h) k) hh.le
    rw [hd', hd'] at hk
    apply hk.trans
    rcases le_total z q with hzq | hqz
    · rw [abs_of_nonpos (sub_nonpos.mpr (hd hzq).2), abs_of_nonpos (sub_nonpos.mpr hzq)]
      linarith [(hd hzq).1]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hu hqz).1), abs_of_nonneg (sub_nonneg.mpr hqz)]
      linarith [(hu hqz).2]
  cases mode with
  | nearestEven => exact near _ (Or.inl rfl)
  | nearestAway => exact near _ (Or.inr rfl)
  | towardNegative => exact down
  | towardPositive => exact up
  | towardZero =>
    change if q < 0 then
      q ≤ (roundInt .towardZero (q / h) : ℚ) * h ∧ _
      else (roundInt .towardZero (q / h) : ℚ) * h ≤ q ∧ _
    split_ifs with hn
    · rw [(roundInt_zero_direction _).1 (div_neg_of_neg_of_pos hn hh)]
      exact up
    · rw [(roundInt_zero_direction _).2 (div_nonneg (le_of_not_gt hn) hh.le)]
      exact down

/-- The two tie rules in units of the exact midpoint gap. Even rounding
selects the even lattice integer, including a carry into the next decade.
For one digit that carry prints coefficient 1, selecting the larger
magnitude when both written coefficients are odd. -/
theorem roundSignificantDecimal_midpoint (places : Nat) (q : ℚ) (k : Int)
    (hmid : q / (10 : ℚ)^decimalRoundingScale places q = (k : ℚ) + 1 / 2) :
    let h := (10 : ℚ)^decimalRoundingScale places q
    let re := roundSignificantDecimal .nearestEven places q
    let ra := roundSignificantDecimal .nearestAway places q
    decimalRational (decide (q < 0)) re.coefficient re.scale = ((k + k % 2 : Int) : ℚ) * h ∧
    decimalRational (decide (q < 0)) ra.coefficient ra.scale =
      ((if k < 0 then k else k + 1 : Int) : ℚ) * h := by
  dsimp only
  rw [roundSignificantDecimal_value, roundSignificantDecimal_value, hmid,
    roundInt_even_midpoint, roundInt_away_midpoint]
  exact ⟨rfl, rfl⟩

end FP.IEEE.Software

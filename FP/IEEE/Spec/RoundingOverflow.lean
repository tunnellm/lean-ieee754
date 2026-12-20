import FP.IEEE.Spec.IntegerRoundingCharacterization

/-! Exact overflow boundaries for all five modes on arbitrary real inputs. -/
namespace FP.IEEE.Spec
noncomputable section

private theorem nearest_boundary (mode : RoundingMode)
    (hm : mode = .nearestEven ∨ mode = .nearestAway) (n : ℕ)
    (hn : (n : ℤ) % 2 = 0) (hp : 0 < n) :
    roundInteger mode ((n : ℝ) - 1 / 2) = n ∧
    roundInteger mode (-((n : ℝ) - 1 / 2)) = -(n : ℤ) := by
  have hpos : (n : ℝ) - 1 / 2 = ((n : ℤ) - 1 : ℤ) + 1 / 2 := by push_cast; ring
  have hneg : -((n : ℝ) - 1 / 2) = (-(n : ℤ) : ℤ) + 1 / 2 := by push_cast; ring
  constructor
  · rw [hpos]
    rcases hm with rfl | rfl
    · exact (roundEven_midpoint _).trans (by omega)
    · rw [roundInteger_away_midpoint]
      split_ifs <;> omega
  · rw [hneg]
    rcases hm with rfl | rfl
    · exact (roundEven_midpoint _).trans (by omega)
    · rw [roundInteger_away_midpoint]
      split_ifs <;> omega

/-- At either signed half-step into a positive even magnitude, both nearest
modes reach that magnitude. The interior of the interval rounds below it. -/
theorem roundInteger_nearest_abs_lt (mode : RoundingMode)
    (hm : mode = .nearestEven ∨ mode = .nearestAway) (n : ℕ)
    (hn : (n : ℤ) % 2 = 0) (hp : 0 < n) (x : ℝ) :
    |(roundInteger mode x : ℝ)| < n ↔ |x| < (n : ℝ) - 1 / 2 := by
  have he := roundInteger_nearest_error mode hm x
  have ht := abs_add_le ((roundInteger mode x : ℝ) - x) x
  rw [sub_add_cancel] at ht
  constructor
  · intro h
    have hi : |roundInteger mode x| < (n : ℤ) := by exact_mod_cast h
    have hb : |(roundInteger mode x : ℝ)| ≤ (n : ℝ) - 1 := by
      exact_mod_cast (show |roundInteger mode x| ≤ (n : ℤ) - 1 by omega)
    have ht' := abs_add_le (x - (roundInteger mode x : ℝ)) (roundInteger mode x : ℝ)
    rw [sub_add_cancel, abs_sub_comm] at ht'
    have hx : |x| ≤ (n : ℝ) - 1 / 2 := by linarith
    rcases hx.lt_or_eq with hlt | heq
    · exact hlt
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hp
    obtain ⟨hbpos, hbneg⟩ := nearest_boundary mode hm n hn hp
    rcases (abs_eq (by linarith : (0 : ℝ) ≤ n - 1 / 2)).mp heq with hpos | hneg
    · rw [hpos, hbpos] at h
      simp at h
    · rw [hneg, hbneg] at h
      simp at h
  · intro h
    linarith

private theorem floor_in_range (n : ℤ) (u : ℝ) :
    |⌊u⌋| ≤ n - 1 ↔ ((-(n - 1) : ℤ) : ℝ) ≤ u ∧ u < (n : ℝ) := by
  rw [abs_le, show ⌊u⌋ ≤ n - 1 ↔ ⌊u⌋ < n by omega, Int.le_floor, Int.floor_lt]

private theorem ceil_in_range (n : ℤ) (u : ℝ) :
    |⌈u⌉| ≤ n - 1 ↔ ((-n : ℤ) : ℝ) < u ∧ u ≤ ((n - 1 : ℤ) : ℝ) := by
  rw [abs_le, show -(n - 1) ≤ ⌈u⌉ ↔ -n < ⌈u⌉ by omega, Int.lt_ceil, Int.ceil_le]

private theorem roundInteger_in_range (mode : RoundingMode) (n : ℕ)
    (hn : (n : ℤ) % 2 = 0) (hp : 0 < n) (u : ℝ) :
    |(roundInteger mode u : ℝ)| ≤ (n : ℝ) - 1 ↔ match mode with
    | .nearestEven | .nearestAway => |u| < (n : ℝ) - 1 / 2
    | .towardZero => |u| < n
    | .towardNegative => -((n : ℝ) - 1) ≤ u ∧ u < n
    | .towardPositive => -(n : ℝ) < u ∧ u ≤ (n : ℝ) - 1 := by
  have hi : ∀ k : ℤ, |(k : ℝ)| ≤ (n : ℝ) - 1 ↔ |k| ≤ (n : ℤ) - 1 := by
    intro k
    exact_mod_cast Iff.rfl
  have hj : ∀ k : ℤ, |(k : ℝ)| ≤ (n : ℝ) - 1 ↔ |(k : ℝ)| < n := by
    intro k
    rw [hi]
    exact_mod_cast (show |k| ≤ (n : ℤ) - 1 ↔ |k| < (n : ℤ) by omega)
  have hf : |(⌊u⌋ : ℝ)| ≤ (n : ℝ) - 1 ↔ -((n : ℝ) - 1) ≤ u ∧ u < n := by
    rw [hi]
    simpa only [Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_one] using floor_in_range n u
  have hc : |(⌈u⌉ : ℝ)| ≤ (n : ℝ) - 1 ↔ -(n : ℝ) < u ∧ u ≤ (n : ℝ) - 1 := by
    rw [hi]
    simpa only [Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_one] using ceil_in_range n u
  cases mode with
  | nearestEven => exact (hj _).trans (roundInteger_nearest_abs_lt _ (Or.inl rfl) n hn hp u)
  | nearestAway => exact (hj _).trans (roundInteger_nearest_abs_lt _ (Or.inr rfl) n hn hp u)
  | towardNegative => exact hf
  | towardPositive => exact hc
  | towardZero =>
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hp
    simp only [roundInteger]
    split_ifs with hu
    · rw [hc, abs_of_neg hu]
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩
    · rw [hf, abs_of_nonneg (le_of_not_gt hu)]
      exact ⟨And.right, fun h => ⟨by linarith [le_of_not_gt hu], h⟩⟩

private theorem binade_scale (f : ℕ) (e : ℤ) :
    (2 : ℝ)^f * (2 : ℝ)^(e - f) = (2 : ℝ)^e := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

private theorem binade_next (f : ℕ) (e : ℤ) :
    (2 : ℝ)^(f + 1) * (2 : ℝ)^(e - f) = (2 : ℝ)^(e + 1) := by
  rw [pow_succ, mul_assoc, mul_comm 2, ← mul_assoc, binade_scale,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

theorem precisionRoundWithMode_abs_upper (F : Format) (mode : RoundingMode) (x : ℝ) :
    |precisionRoundWithMode F mode x| ≤ (2 : ℝ)^(Int.log 2 |x| + 1) := by
  let h := (2 : ℝ)^(Int.log 2 |x| - F.fractionBits)
  have hp : 0 < h := by dsimp [h]; positivity
  have hs := binade_next F.fractionBits (Int.log 2 |x|)
  have hi : |x / h| < (2 : ℝ)^(F.fractionBits + 1) := by
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    exact hs ▸ Int.lt_zpow_succ_log_self (by norm_num) |x|
  have hm := roundInteger_abs_le mode (x / h) (2^(F.fractionBits + 1)) (by exact_mod_cast hi)
  have hr : |(roundInteger mode (x / h) : ℝ)| ≤ (2 : ℝ)^(F.fractionBits + 1) := by
    exact_mod_cast hm
  change |(roundInteger mode (x / h) : ℝ) * h| ≤ _
  rw [abs_mul, abs_of_pos hp, ← hs]
  exact mul_le_mul_of_nonneg_right hr hp.le

private theorem upper_boundaries (F : Format) :
    (2 : ℝ)^F.emax ≤ F.maxFinite ∧
    F.maxFinite < F.overflowThreshold ∧ F.overflowThreshold < (2 : ℝ)^(F.emax + 1) := by
  have hp : (1 : ℝ) ≤ 2^F.fractionBits := one_le_pow₀ (by norm_num)
  have hq : (0 : ℝ) < 2^(F.emax - F.fractionBits) := by positivity
  unfold Format.maxFinite Format.overflowThreshold
  rw [← binade_scale F.fractionBits F.emax, ← binade_next F.fractionBits F.emax, pow_succ]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The exact nonoverflowing interval for each IEEE rounding mode. Rounding
toward zero reaches the next binade before signaling overflow, while either
directed mode has a closed endpoint on the side rounded away from zero. -/
theorem noOverflowWithMode_iff (F : Format) (mode : RoundingMode) (x : ℝ) :
    ¬ OverflowWithMode F mode x ↔ match mode with
    | .nearestEven | .nearestAway => |x| < F.overflowThreshold
    | .towardZero => |x| < (2 : ℝ)^(F.emax + 1)
    | .towardNegative => -F.maxFinite ≤ x ∧ x < (2 : ℝ)^(F.emax + 1)
    | .towardPositive => -(2 : ℝ)^(F.emax + 1) < x ∧ x ≤ F.maxFinite := by
  obtain ⟨hmax, hmid, hnext⟩ := upper_boundaries F
  have hmax0 : 0 < F.maxFinite := lt_of_lt_of_le (by positivity) hmax
  simp only [OverflowWithMode, not_lt]
  by_cases hx : x = 0
  · subst x
    have hnext0 := hmax0.trans (hmid.trans hnext)
    cases mode <;> simp [precisionRoundWithMode, hmax0.le, hmax0.trans hmid, hnext0]
  let e := Int.log 2 |x|
  have hlo : (2 : ℝ)^e ≤ |x| := Int.zpow_log_le_self (by norm_num) (abs_pos.mpr hx)
  have hhi : |x| < (2 : ℝ)^(e + 1) := Int.lt_zpow_succ_log_self (by norm_num) |x|
  rcases lt_trichotomy e F.emax with hl | he | hg
  · have hs : (2 : ℝ)^(e + 1) ≤ (2 : ℝ)^F.emax :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hr : |precisionRoundWithMode F mode x| ≤ (2 : ℝ)^(e + 1) :=
      precisionRoundWithMode_abs_upper F mode x
    have hb := hhi.trans_le (hs.trans hmax)
    have hneg := neg_abs_le x
    have hpos := le_abs_self x
    refine iff_of_true (hr.trans (hs.trans hmax)) ?_
    cases mode <;> dsimp only
    all_goals first | linarith | exact ⟨by linarith, by linarith⟩
  · let q := (2 : ℝ)^(F.emax - F.fractionBits)
    let n : ℕ := 2^(F.fractionBits + 1)
    have hp : 0 < q := by dsimp [q]; positivity
    have hn : (n : ℤ) % 2 = 0 := by
      dsimp [n]
      rw [pow_succ]
      omega
    have he' : Int.log 2 |x| = F.emax := he
    have hr := roundInteger_in_range mode n hn (by dsimp [n]; positivity) (x / q)
    have hN : (n : ℝ) * q = (2 : ℝ)^(F.emax + 1) := by
      simpa [n, q] using binade_next F.fractionBits F.emax
    have hM : ((n : ℝ) - 1) * q = F.maxFinite := by simp [n, q, Format.maxFinite]
    have hT : ((n : ℝ) - 1 / 2) * q = F.overflowThreshold := by
      simp [n, q, Format.overflowThreshold]
    unfold precisionRoundWithMode
    rw [he']
    change |(roundInteger mode (x / q) : ℝ) * q| ≤ F.maxFinite ↔ _
    rw [abs_mul, abs_of_pos hp, ← hM, mul_le_mul_iff_left₀ hp, hr]
    cases mode <;> simp only [abs_div, abs_of_pos hp, div_lt_iff₀ hp, div_le_iff₀ hp,
      le_div_iff₀ hp, lt_div_iff₀ hp, neg_mul, hN, hM, hT]
  · have hs : (2 : ℝ)^(F.emax + 1) ≤ (2 : ℝ)^e :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hr : (2 : ℝ)^e ≤ |precisionRoundWithMode F mode x| :=
      precisionRound_abs_lower F mode x hx
    have hmax' := hmid.trans hnext
    have h' := hs.trans hlo
    refine iff_of_false (not_le.mpr (hmax'.trans_le (hs.trans hr))) ?_
    cases mode with
    | nearestEven | nearestAway => exact not_lt.mpr (hnext.le.trans h')
    | towardZero => exact not_lt.mpr h'
    | towardNegative =>
      intro h
      have := abs_lt.mpr ⟨by linarith [h.1], h.2⟩
      linarith
    | towardPositive =>
      intro h
      have := abs_lt.mpr ⟨h.1, by linarith [h.2]⟩
      linarith

/-- The legacy nearest-even midpoint test agrees with precision overflow on
every real input, including irrational exact operation results. -/
theorem overflowWithMode_nearestEven_iff (F : Format) (x : ℝ) :
    OverflowWithMode F .nearestEven x ↔ ¬ |x| < F.overflowThreshold := by
  simpa using not_congr (noOverflowWithMode_iff F .nearestEven x)

/-- The two real nearest-even contracts specify the same finite projection,
signed infinities and zeros, and all five default flags. -/
theorem nearestRounding_iff_rounding (I : Interchange) [I.Valid] (x : ℝ) (zeroSign : Bool)
    (r : Result I.Word) : NearestRounding I x zeroSign r ↔ Rounding I .nearestEven x zeroSign r := by
  classical
  have ho := overflowWithMode_nearestEven_iff I.format x
  have ht : TinyWithMode I.format .nearestEven x = TinyAfter I.format x := rfl
  have hi : OverflowToInfinity .nearestEven (realSign x zeroSign) := Or.inl rfl
  constructor
  · intro h
    refine ⟨?_, fun hx _ => h.overflow_result (ho.mp hx), fun _ hnf => (hnf hi).elim, ?_, ?_⟩
    · intro hx
      have hh := not_not.mp fun hn => hx (ho.mpr hn)
      simpa [Format.round?, hh] using h.value
    · by_cases hx : |x| < I.format.overflowThreshold <;> simpa [ho, hx] using h.sign
    · exact ⟨h.invalid, h.divideByZero, h.overflow.trans ho.symm,
        by simpa only [ho, roundWithMode_even] using h.inexact,
        by simpa only [ho, not_not, roundWithMode_even, ht] using h.underflow⟩
  · intro h
    refine ⟨?_, ?_, fun hx => h.overflow_infinite (ho.mpr hx) hi,
      h.flags.invalid, h.flags.divideByZero, h.flags.overflow.trans ho, ?_, ?_⟩
    · by_cases hx : |x| < I.format.overflowThreshold
      · simpa [Format.round?, hx] using h.finite (fun hh => ho.mp hh hx)
      · have hd := Interchange.Datum.toRat?_decode I r.value
        rw [h.overflow_infinite (ho.mpr hx) hi] at hd
        simpa [Format.round?, hx] using hd.symm
    · by_cases hx : |x| < I.format.overflowThreshold <;> simpa [ho, hx] using h.sign
    · simpa only [ho, roundWithMode_even] using h.flags.inexact
    · simpa only [ho, not_not, roundWithMode_even, ht] using h.flags.underflow

end
end FP.IEEE.Spec

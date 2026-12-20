import FP.Adapters.IEEEModes
namespace FP.Adapters.IEEEModesTests
open FP.IEEE NumericalAdapters FP.Adapters.IEEEModes

theorem mixed32 (m : FourMode) (q : ℚ)
    (hq : |q| ≤ Software.maxFinite binary32) :
    ∃ y, fp32.decode?
      (Software.roundWithMode fp32 (toIEEE m) q false).value = some y ∧
      |y - (q : ℝ)| ≤ (m.multiplier * binary32.unitRoundoff) * |(q : ℝ)| +
        m.multiplier * (binary32.minSubnormal / 2) :=
  execution_mixed fp32 false m q hq

theorem mixed64 (m : FourMode) (q : ℚ)
    (hq : |q| ≤ Software.maxFinite binary64) :
    ∃ y, fp64.decode?
      (Software.roundWithMode fp64 (toIEEE m) q false).value = some y ∧
      |y - (q : ℝ)| ≤ (m.multiplier * binary64.unitRoundoff) * |(q : ℝ)| +
        m.multiplier * (binary64.minSubnormal / 2) :=
  execution_mixed fp64 false m q hq

theorem relative32 (m : FourMode) (q : ℚ)
    (hq : |q| ≤ Software.maxFinite binary32)
    (hn : (q : ℝ) = 0 ∨ binary32.minNormal ≤ |(q : ℝ)|) :
    ∃ y, fp32.decode?
      (Software.roundWithMode fp32 (toIEEE m) q false).value = some y ∧
      |y - (q : ℝ)| ≤ (m.multiplier * binary32.unitRoundoff) * |(q : ℝ)| :=
  execution_relative fp32 false m q hq hn

theorem relative64 (m : FourMode) (q : ℚ)
    (hq : |q| ≤ Software.maxFinite binary64)
    (hn : (q : ℝ) = 0 ∨ binary64.minNormal ≤ |(q : ℝ)|) :
    ∃ y, fp64.decode?
      (Software.roundWithMode fp64 (toIEEE m) q false).value = some y ∧
      |y - (q : ℝ)| ≤ (m.multiplier * binary64.unitRoundoff) * |(q : ℝ)| :=
  execution_relative fp64 false m q hq hn

/-- Actual word rounding distinguishes nearest and directed budgets. -/
theorem half_subnormal32 :
    (Interchange.Datum.decode fp32
      (Software.roundWithMode fp32 .nearestEven (1 / 2^150) false).value).toRat? = some 0 ∧
    (Interchange.Datum.decode fp32
      (Software.roundWithMode fp32 .towardPositive (1 / 2^150) false).value).toRat? =
        some (1 / 2^149) ∧
    (Interchange.Datum.decode fp32
      (Software.roundWithMode fp32 .towardZero (1 / 2^150) false).value).toRat? = some 0 ∧
    (Interchange.Datum.decode fp32
      (Software.roundWithMode fp32 .towardNegative (1 / 2^150) false).value).toRat? = some 0 := by
  decide +kernel

theorem half_subnormal64 :
    (Interchange.Datum.decode fp64
      (Software.roundWithMode fp64 .nearestEven (1 / 2^1075) false).value).toRat? = some 0 ∧
    (Interchange.Datum.decode fp64
      (Software.roundWithMode fp64 .towardPositive (1 / 2^1075) false).value).toRat? =
        some (1 / 2^1074) ∧
    (Interchange.Datum.decode fp64
      (Software.roundWithMode fp64 .towardZero (1 / 2^1075) false).value).toRat? = some 0 ∧
    (Interchange.Datum.decode fp64
      (Software.roundWithMode fp64 .towardNegative (1 / 2^1075) false).value).toRat? = some 0 := by
  decide +kernel

theorem subnormal_not_relative32 :
    ¬ |(1 / 2^149 : ℚ) - 1 / 2^150| ≤ (2 / 2^24) * |(1 / 2^150 : ℚ)| := by
  decide +kernel

theorem subnormal_not_relative64 :
    ¬ |(1 / 2^1074 : ℚ) - 1 / 2^1075| ≤ (2 / 2^53) * |(1 / 2^1075 : ℚ)| := by
  decide +kernel

theorem signed_zero_all_modes (m : FourMode) :
    fp32.negative (Software.roundWithMode fp32 (toIEEE m) 0 true).value = true ∧
    fp64.negative (Software.roundWithMode fp64 (toIEEE m) 0 true).value = true := by
  cases m <;> decide +kernel

end FP.Adapters.IEEEModesTests

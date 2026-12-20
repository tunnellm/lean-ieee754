import FP.IEEE.Software.NearestEquivalence
import FP.IEEE.Software.SqrtRound
import FP.IEEE.Spec.RoundingCharacterization

/-! Whole-set characterization of the actual interchange rounding result. -/
namespace FP.IEEE.Software

/-- The finite decode of the executable rounder is the unique whole-set
selection whenever the exact input does not overflow in the selected mode. -/
theorem roundWithMode_finite_iff (I : Interchange) [I.Valid] (mode : RoundingMode)
    (x : ℚ) (zeroSign : Bool) (h : overflowWithMode I.format mode x = false) (y : ℝ) :
    I.decode? (roundWithMode I mode x zeroSign).value = some y ↔
      Spec.IsFiniteRound I.format mode (x : ℝ) y :=
  (roundWithMode_spec I mode x zeroSign).finite_iff_of_noOverflow
    (by simpa [← overflowWithMode_spec] using h) y

/-- Square-root rounding selects from the same finite set, including when
the exact root is irrational. -/
theorem roundSqrt_finite_iff (I : Interchange) [I.Valid] (mode : RoundingMode)
    (q : ℚ) (hq : 0 ≤ q) (h : sqrtOverflow I.format mode q = false) (y : ℝ) :
    I.decode? (roundSqrt I mode q hq).value = some y ↔
      Spec.IsFiniteRound I.format mode (Real.sqrt (q : ℝ)) y :=
  (roundSqrt_spec I mode q hq).finite_iff_of_noOverflow
    (by simpa [← sqrtOverflow_spec I.format mode q hq] using h) y

/-- The executable nearest-even square-root overflow test agrees with the
legacy real midpoint threshold. -/
theorem sqrtOverflow_even_iff (F : Format) (q : ℚ) (hq : 0 ≤ q) :
    sqrtOverflow F .nearestEven q = true ↔ F.overflowThreshold ≤ Real.sqrt (q : ℝ) := by
  rw [sqrtOverflow_spec F .nearestEven q hq, Spec.overflowWithMode_nearestEven_iff,
    abs_of_nonneg (Real.sqrt_nonneg _), not_lt]

end FP.IEEE.Software

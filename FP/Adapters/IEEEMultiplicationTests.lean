import FP.Adapters.IEEEMultiplication
noncomputable section
namespace FP.Adapters.IEEEMultiplicationTests
open FP.IEEE FP.Adapters.IEEEMultiplication

theorem relative32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (h : IEEECompletion.Strong binary32 (x*y)) :
    ∃ z, fp32.decode? (Software.binary fp32 .mul .nearestEven a b).value = some z ∧
      FP.RelativeError binary32.unitRoundoff (x*y) z := execution_relative fp32 ha hb h

theorem normal32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (h : binary32.Safe (x*y)) :
    ∃ z, fp32.decode? (Software.binary fp32 .mul .nearestEven a b).value = some z ∧
      FP.RelativeError binary32.unitRoundoff (x*y) z :=
  execution_relative fp32 ha hb (Or.inl h)

theorem mixed32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (h : |x*y| < binary32.overflowThreshold) :
    ∃ z, fp32.decode? (Software.binary fp32 .mul .nearestEven a b).value = some z ∧
      FP.MixedError binary32.unitRoundoff (binary32.minSubnormal/2) (x*y) z :=
  execution_mixed fp32 ha hb h

theorem exact32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (h : binary32.Representable (x*y)) :
    fp32.decode? (Software.binary fp32 .mul .nearestEven a b).value = some (x*y) :=
  execution_exact fp32 ha hb h

/-- Both inputs are normal, but their nonzero product rounds to zero. -/
theorem normal_inputs_underflow32 :
    (Interchange.Datum.decode fp32 (53*2^23)).isNormal = true ∧
    (Interchange.Datum.decode fp32 (51*2^23)).isNormal = true ∧
    (Interchange.Datum.decode fp32
      (Software.binary fp32 .mul .nearestEven (53*2^23) (51*2^23)).value).toRat? =
      some 0 := by decide +kernel

theorem underflow_not_relative32 :
    ¬ |(0:ℚ)-1/2^150| ≤ (1/2^24)*|(1/2^150:ℚ)| := by decide +kernel

theorem relative64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (h : IEEECompletion.Strong binary64 (x*y)) :
    ∃ z, fp64.decode? (Software.binary fp64 .mul .nearestEven a b).value = some z ∧
      FP.RelativeError binary64.unitRoundoff (x*y) z := execution_relative fp64 ha hb h

theorem normal64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (h : binary64.Safe (x*y)) :
    ∃ z, fp64.decode? (Software.binary fp64 .mul .nearestEven a b).value = some z ∧
      FP.RelativeError binary64.unitRoundoff (x*y) z :=
  execution_relative fp64 ha hb (Or.inl h)

theorem mixed64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (h : |x*y| < binary64.overflowThreshold) :
    ∃ z, fp64.decode? (Software.binary fp64 .mul .nearestEven a b).value = some z ∧
      FP.MixedError binary64.unitRoundoff (binary64.minSubnormal/2) (x*y) z :=
  execution_mixed fp64 ha hb h

theorem exact64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (h : binary64.Representable (x*y)) :
    fp64.decode? (Software.binary fp64 .mul .nearestEven a b).value = some (x*y) :=
  execution_exact fp64 ha hb h

/-- Both inputs are normal, but their nonzero product rounds to zero. -/
theorem normal_inputs_underflow64 :
    (Interchange.Datum.decode fp64 (486*2^52)).isNormal = true ∧
    (Interchange.Datum.decode fp64 (485*2^52)).isNormal = true ∧
    (Interchange.Datum.decode fp64
      (Software.binary fp64 .mul .nearestEven (486*2^52) (485*2^52)).value).toRat? =
      some 0 := by decide +kernel

theorem underflow_not_relative64 :
    ¬ |(0:ℚ)-1/2^1075| ≤ (1/2^53)*|(1/2^1075:ℚ)| := by decide +kernel

end FP.Adapters.IEEEMultiplicationTests

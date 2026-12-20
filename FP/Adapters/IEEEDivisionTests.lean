import FP.Adapters.IEEEDivision
noncomputable section
namespace FP.Adapters.IEEEDivisionTests
open FP.IEEE IEEEDivision

theorem relative32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (hy : y ≠ 0) (hg : IEEECompletion.Strong binary32 (x/y)) :
    ∃ z, fp32.decode? (Software.div fp32 .nearestEven a b).value = some z ∧
      FP.RelativeError binary32.unitRoundoff (x/y) z := execution_relative fp32 ha hb hy hg

theorem mixed32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (hy : y ≠ 0) (hu : |x/y| < binary32.overflowThreshold) :
    ∃ z, fp32.decode? (Software.div fp32 .nearestEven a b).value = some z ∧
      FP.MixedError binary32.unitRoundoff (binary32.minSubnormal/2) (x/y) z :=
  execution_mixed fp32 ha hb hy hu

theorem exact32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (hy : y ≠ 0) (hg : binary32.Representable (x/y)) :
    fp32.decode? (Software.div fp32 .nearestEven a b).value = some (x/y) :=
  execution_exact fp32 ha hb hy hg

theorem zero32 {a b : fp32.Word} {y : ℝ}
    (ha : fp32.decode? a = some 0) (hb : fp32.decode? b = some y) (hy : y ≠ 0) :
    fp32.decode? (Software.div fp32 .nearestEven a b).value = some 0 :=
  execution_zero fp32 ha hb hy

/-- Normal inputs do not certify the lower range of a quotient. -/
theorem normal_inputs_underflow32 :
    (Interchange.Datum.decode fp32 (1*2^23)).isNormal = true ∧
    (Interchange.Datum.decode fp32 (151*2^23)).isNormal = true ∧
    (Interchange.Datum.decode fp32
      (Software.div fp32 .nearestEven (1*2^23) (151*2^23)).value).toRat? = some 0 :=
  by decide +kernel

theorem relative64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (hy : y ≠ 0) (hg : IEEECompletion.Strong binary64 (x/y)) :
    ∃ z, fp64.decode? (Software.div fp64 .nearestEven a b).value = some z ∧
      FP.RelativeError binary64.unitRoundoff (x/y) z := execution_relative fp64 ha hb hy hg

theorem mixed64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (hy : y ≠ 0) (hu : |x/y| < binary64.overflowThreshold) :
    ∃ z, fp64.decode? (Software.div fp64 .nearestEven a b).value = some z ∧
      FP.MixedError binary64.unitRoundoff (binary64.minSubnormal/2) (x/y) z :=
  execution_mixed fp64 ha hb hy hu

theorem exact64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (hy : y ≠ 0) (hg : binary64.Representable (x/y)) :
    fp64.decode? (Software.div fp64 .nearestEven a b).value = some (x/y) :=
  execution_exact fp64 ha hb hy hg

theorem zero64 {a b : fp64.Word} {y : ℝ}
    (ha : fp64.decode? a = some 0) (hb : fp64.decode? b = some y) (hy : y ≠ 0) :
    fp64.decode? (Software.div fp64 .nearestEven a b).value = some 0 :=
  execution_zero fp64 ha hb hy

/-- Normal inputs do not certify the lower range of a quotient. -/
theorem normal_inputs_underflow64 :
    (Interchange.Datum.decode fp64 (1*2^52)).isNormal = true ∧
    (Interchange.Datum.decode fp64 (1076*2^52)).isNormal = true ∧
    (Interchange.Datum.decode fp64
      (Software.div fp64 .nearestEven (1*2^52) (1076*2^52)).value).toRat? = some 0 :=
  by decide +kernel

theorem two_sided (F : Format) {i : ℝ × ℝ}
    (hg : Division.guard (IEEECompletion.Strong F) i) :
    (1-F.unitRoundoff)*|i.1/i.2| ≤ |IEEEDivision.model F i| ∧
    |IEEEDivision.model F i| ≤ (1+F.unitRoundoff)*|i.1/i.2| :=
  relative_two_sided ((strong_profile F).bound i hg)

end FP.Adapters.IEEEDivisionTests

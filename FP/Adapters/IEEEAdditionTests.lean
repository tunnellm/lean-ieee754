import FP.Adapters.IEEEAddition
noncomputable section
namespace FP.Adapters.IEEEAdditionTests
open FP.IEEE NumericalAdapters FP.Adapters.IEEEAddition

theorem relative32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (ho : |x+y| < binary32.overflowThreshold) :
    ∃ z, fp32.decode? (Software.binary fp32 .add .nearestEven a b).value = some z ∧
      FP.RelativeError binary32.unitRoundoff (x+y) z := execution_relative fp32 ha hb ho

theorem relative64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (ho : |x+y| < binary64.overflowThreshold) :
    ∃ z, fp64.decode? (Software.binary fp64 .add .nearestEven a b).value = some z ∧
      FP.RelativeError binary64.unitRoundoff (x+y) z := execution_relative fp64 ha hb ho

theorem mixed32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (ho : |x+y| < binary32.overflowThreshold) :
    ∃ z, fp32.decode? (Software.binary fp32 .add .nearestEven a b).value = some z ∧
      FP.MixedError binary32.unitRoundoff (binary32.minSubnormal/2) (x+y) z :=
  execution_mixed fp32 ha hb ho

theorem mixed64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (ho : |x+y| < binary64.overflowThreshold) :
    ∃ z, fp64.decode? (Software.binary fp64 .add .nearestEven a b).value = some z ∧
      FP.MixedError binary64.unitRoundoff (binary64.minSubnormal/2) (x+y) z :=
  execution_mixed fp64 ha hb ho

theorem tiny32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (ho : |x+y| < binary32.overflowThreshold) (ht : |x+y| < 2*binary32.minNormal) :
    fp32.decode? (Software.binary fp32 .add .nearestEven a b).value = some (x+y) :=
  execution_tiny_exact fp32 ha hb ho ht

theorem tiny64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (ho : |x+y| < binary64.overflowThreshold) (ht : |x+y| < 2*binary64.minNormal) :
    fp64.decode? (Software.binary fp64 .add .nearestEven a b).value = some (x+y) :=
  execution_tiny_exact fp64 ha hb ho ht

theorem stored_zero32 {a b : fp32.Word} {x : ℝ}
    (ha : fp32.decode? a = some 0) (hb : fp32.decode? b = some x) :
    fp32.decode? (Software.binary fp32 .add .nearestEven a b).value = some x :=
  execution_zero_left fp32 ha hb

theorem stored_zero64 {a b : fp64.Word} {x : ℝ}
    (ha : fp64.decode? a = some 0) (hb : fp64.decode? b = some x) :
    fp64.decode? (Software.binary fp64 .add .nearestEven a b).value = some x :=
  execution_zero_left fp64 ha hb

/-- Stored least subnormals add exactly. -/
theorem subnormal_words32 :
    (Interchange.Datum.decode fp32 (Software.binary fp32 .add .nearestEven 1 1).value).toRat? =
      some (2/2^149) := by decide +kernel

theorem subnormal_words64 :
    (Interchange.Datum.decode fp64 (Software.binary fp64 .add .nearestEven 1 1).value).toRat? =
      some (2/2^1074) := by decide +kernel

/-- Normal operands can cancel into a subnormal: input normality is insufficient. -/
theorem cancellation32 :
    (Interchange.Datum.decode fp32
      (Software.binary fp32 .add .nearestEven (2^23+1) (2^31+2^23)).value).toRat? =
      some (1/2^149) := by decide +kernel

theorem cancellation64 :
    (Interchange.Datum.decode fp64
      (Software.binary fp64 .add .nearestEven (2^52+1) (2^63+2^52)).value).toRat? =
      some (1/2^1074) := by decide +kernel

theorem two_sided {I : Interchange} [I.Valid] {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (ho : |x+y| < I.format.overflowThreshold) :
    ∃ z, I.decode? (Software.binary I .add .nearestEven a b).value = some z ∧
      (1-I.format.unitRoundoff)*|x+y| ≤ |z| ∧ |z| ≤ (1+I.format.unitRoundoff)*|x+y| := by
  obtain ⟨z,hz,hr⟩ := execution_relative I ha hb ho
  exact ⟨z,hz,relative_two_sided hr⟩

end FP.Adapters.IEEEAdditionTests

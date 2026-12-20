import FP.Adapters.IEEESubtraction
noncomputable section
namespace FP.Adapters.IEEESubtractionTests
open FP.IEEE FP.Adapters.IEEESubtraction

theorem relative32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (ho : |x-y| < binary32.overflowThreshold) :
    ∃ z, fp32.decode? (Software.binary fp32 .sub .nearestEven a b).value = some z ∧
      FP.RelativeError binary32.unitRoundoff (x-y) z := execution_relative fp32 ha hb ho

theorem mixed32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (ho : |x-y| < binary32.overflowThreshold) :
    ∃ z, fp32.decode? (Software.binary fp32 .sub .nearestEven a b).value = some z ∧
      FP.MixedError binary32.unitRoundoff (binary32.minSubnormal/2) (x-y) z :=
  execution_mixed fp32 ha hb ho

theorem tiny32 {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (ho : |x-y| < binary32.overflowThreshold) (ht : |x-y| < 2*binary32.minNormal) :
    fp32.decode? (Software.binary fp32 .sub .nearestEven a b).value = some (x-y) :=
  execution_tiny_exact fp32 ha hb ho ht

theorem zero32 {a b : fp32.Word} {x : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some x) :
    fp32.decode? (Software.binary fp32 .sub .nearestEven a b).value = some 0 :=
  cancellation_zero fp32 ha hb

theorem word_subnormal32 :
    (Interchange.Datum.decode fp32 (Software.binary fp32 .sub .nearestEven 2 1).value).toRat? =
      some (1/2^149) := by decide +kernel

theorem normal_cancellation32 :
    (Interchange.Datum.decode fp32
      (Software.binary fp32 .sub .nearestEven (2^23+1) (2^23)).value).toRat? =
      some (1/2^149) := by decide +kernel

theorem relative64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (ho : |x-y| < binary64.overflowThreshold) :
    ∃ z, fp64.decode? (Software.binary fp64 .sub .nearestEven a b).value = some z ∧
      FP.RelativeError binary64.unitRoundoff (x-y) z := execution_relative fp64 ha hb ho

theorem mixed64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (ho : |x-y| < binary64.overflowThreshold) :
    ∃ z, fp64.decode? (Software.binary fp64 .sub .nearestEven a b).value = some z ∧
      FP.MixedError binary64.unitRoundoff (binary64.minSubnormal/2) (x-y) z :=
  execution_mixed fp64 ha hb ho

theorem tiny64 {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (ho : |x-y| < binary64.overflowThreshold) (ht : |x-y| < 2*binary64.minNormal) :
    fp64.decode? (Software.binary fp64 .sub .nearestEven a b).value = some (x-y) :=
  execution_tiny_exact fp64 ha hb ho ht

theorem zero64 {a b : fp64.Word} {x : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some x) :
    fp64.decode? (Software.binary fp64 .sub .nearestEven a b).value = some 0 :=
  cancellation_zero fp64 ha hb

theorem word_subnormal64 :
    (Interchange.Datum.decode fp64 (Software.binary fp64 .sub .nearestEven 2 1).value).toRat? =
      some (1/2^1074) := by decide +kernel

theorem normal_cancellation64 :
    (Interchange.Datum.decode fp64
      (Software.binary fp64 .sub .nearestEven (2^52+1) (2^52)).value).toRat? =
      some (1/2^1074) := by decide +kernel

theorem two_sided (F : Format) {i : ℝ × ℝ} (hg : storedGuard F i) :
    (1-F.unitRoundoff)*|i.1-i.2| ≤ |model F i| ∧
      |model F i| ≤ (1+F.unitRoundoff)*|i.1-i.2| :=
  relative_two_sided ((relative_profile F).bound i hg)

end FP.Adapters.IEEESubtractionTests

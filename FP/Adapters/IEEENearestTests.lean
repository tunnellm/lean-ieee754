import FP.Adapters.IEEENearest
import Mathlib.Tactic

noncomputable section
namespace FP.Adapters.IEEENearestTests
open FP.IEEE NumericalAdapters

theorem normal_tie32 :
    (Interchange.Datum.decode fp32
      (Software.roundWithMode fp32 .nearestEven (1+1/(2:ℚ)^24) false).value).toRat? = some 1 := by
  decide +kernel

theorem normal_tie64 :
    (Interchange.Datum.decode fp64
      (Software.roundWithMode fp64 .nearestEven (1+1/(2:ℚ)^53) false).value).toRat? = some 1 := by
  decide +kernel

theorem signed_half_subnormal32 :
    (Interchange.Datum.decode fp32
      (Software.roundWithMode fp32 .nearestEven ((2:ℚ)^(-150:ℤ)) false).value).toRat? = some 0 ∧
    (Interchange.Datum.decode fp32
      (Software.roundWithMode fp32 .nearestEven (-((2:ℚ)^(-150:ℤ))) false).value).toRat? = some 0 := by
  constructor <;> decide +kernel

theorem signed_half_subnormal64 :
    (Interchange.Datum.decode fp64
      (Software.roundWithMode fp64 .nearestEven ((2:ℚ)^(-1075:ℤ)) false).value).toRat? = some 0 ∧
    (Interchange.Datum.decode fp64
      (Software.roundWithMode fp64 .nearestEven (-((2:ℚ)^(-1075:ℤ))) false).value).toRat? = some 0 := by
  constructor <;> decide +kernel

theorem midpoint_overflow32 :
    (Interchange.Datum.decode fp32
      (Software.roundWithMode fp32 .nearestEven (((2:ℚ)^24-1/2)*(2:ℚ)^104) false).value).toRat? = none := by
  decide +kernel

theorem consumer32 (q : ℚ) (sign : Bool) (hq : |(q:ℝ)| < fp32.format.overflowThreshold) :
    ∃ value, fp32.decode? (Software.roundWithMode fp32 .nearestEven q sign).value = some value ∧
      Nearest fp32.format.Representable (q:ℝ) value :=
  (IEEENearest.adapter fp32 sign).source_nearest hq

theorem consumer64 (q : ℚ) (sign : Bool) (hq : |(q:ℝ)| < fp64.format.overflowThreshold) :
    ∃ value, fp64.decode? (Software.roundWithMode fp64 .nearestEven q sign).value = some value ∧
      Nearest fp64.format.Representable (q:ℝ) value :=
  (IEEENearest.adapter fp64 sign).source_nearest hq

end FP.Adapters.IEEENearestTests

import FP.Adapters.IEEESquareRoot
noncomputable section
namespace FP.Adapters.IEEESquareRootTests
open FP.IEEE IEEESquareRoot

theorem relative32 {a : fp32.Word} {x : ℝ}
    (ha : fp32.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode binary32 .nearestEven (Real.sqrt x))
    (hg : IEEECompletion.Strong binary32 (Real.sqrt x)) :
    ∃ z, fp32.decode? (Software.sqrt fp32 .nearestEven a).value = some z ∧
      FP.RelativeError binary32.unitRoundoff (Real.sqrt x) z :=
  execution_relative fp32 ha hx ho hg

theorem mixed32 {a : fp32.Word} {x : ℝ}
    (ha : fp32.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode binary32 .nearestEven (Real.sqrt x)) :
    ∃ z, fp32.decode? (Software.sqrt fp32 .nearestEven a).value = some z ∧
      FP.MixedError binary32.unitRoundoff (binary32.minSubnormal/2) (Real.sqrt x) z :=
  execution_mixed fp32 ha hx ho

theorem exact32 {a : fp32.Word} {x : ℝ}
    (ha : fp32.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode binary32 .nearestEven (Real.sqrt x))
    (hg : binary32.Representable (Real.sqrt x)) :
    fp32.decode? (Software.sqrt fp32 .nearestEven a).value = some (Real.sqrt x) :=
  execution_exact fp32 ha hx ho hg

theorem zero32 {a : fp32.Word} (ha : fp32.decode? a = some 0) :
    fp32.decode? (Software.sqrt fp32 .nearestEven a).value = some 0 := execution_zero fp32 ha

/-- A subnormal input has an exact normal square root in this boundary case. -/
theorem subnormal_input_normal32 :
    (Interchange.Datum.decode fp32 2).isSubnormal = true ∧
    (Software.sqrt fp32 .nearestEven 2).value = 53*2^23 ∧
    (Interchange.Datum.decode fp32 (Software.sqrt fp32 .nearestEven 2).value).isNormal = true :=
  by decide +kernel

theorem signed_zero32 :
    (Software.sqrt fp32 .nearestEven (2^31)).value = (2^31) ∧
    (Software.sqrt fp32 .nearestEven (2^31)).flags = Flags.empty := by
  constructor
  · decide +kernel
  · funext e
    cases e <;> decide +kernel

theorem relative64 {a : fp64.Word} {x : ℝ}
    (ha : fp64.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode binary64 .nearestEven (Real.sqrt x))
    (hg : IEEECompletion.Strong binary64 (Real.sqrt x)) :
    ∃ z, fp64.decode? (Software.sqrt fp64 .nearestEven a).value = some z ∧
      FP.RelativeError binary64.unitRoundoff (Real.sqrt x) z :=
  execution_relative fp64 ha hx ho hg

theorem mixed64 {a : fp64.Word} {x : ℝ}
    (ha : fp64.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode binary64 .nearestEven (Real.sqrt x)) :
    ∃ z, fp64.decode? (Software.sqrt fp64 .nearestEven a).value = some z ∧
      FP.MixedError binary64.unitRoundoff (binary64.minSubnormal/2) (Real.sqrt x) z :=
  execution_mixed fp64 ha hx ho

theorem exact64 {a : fp64.Word} {x : ℝ}
    (ha : fp64.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode binary64 .nearestEven (Real.sqrt x))
    (hg : binary64.Representable (Real.sqrt x)) :
    fp64.decode? (Software.sqrt fp64 .nearestEven a).value = some (Real.sqrt x) :=
  execution_exact fp64 ha hx ho hg

theorem zero64 {a : fp64.Word} (ha : fp64.decode? a = some 0) :
    fp64.decode? (Software.sqrt fp64 .nearestEven a).value = some 0 := execution_zero fp64 ha

/-- A subnormal input has an exact normal square root in this boundary case. -/
theorem subnormal_input_normal64 :
    (Interchange.Datum.decode fp64 1).isSubnormal = true ∧
    (Software.sqrt fp64 .nearestEven 1).value = 486*2^52 ∧
    (Interchange.Datum.decode fp64 (Software.sqrt fp64 .nearestEven 1).value).isNormal = true :=
  by decide +kernel

theorem signed_zero64 :
    (Software.sqrt fp64 .nearestEven (2^63)).value = (2^63) ∧
    (Software.sqrt fp64 .nearestEven (2^63)).flags = Flags.empty := by
  constructor
  · decide +kernel
  · funext e
    cases e <;> decide +kernel

theorem normalization (I : Interchange) [I.Valid] {a : I.Word} {x mu : ℝ}
    (ha : I.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode I.format .nearestEven (Real.sqrt x))
    (hg : IEEECompletion.Strong I.format (Real.sqrt x))
    (hu : I.format.unitRoundoff < 1) (hmu : 0 < mu) (hl : mu^2 ≤ x)
    (hn : I.format.minNormal ≤ (1-I.format.unitRoundoff)*mu) :
    ∃ z, I.decode? (Software.sqrt I .nearestEven a).value = some z ∧
      I.format.minNormal ≤ z ∧ 0 < z := execution_normalization I ha hx ho hg hu hmu hl hn

end FP.Adapters.IEEESquareRootTests

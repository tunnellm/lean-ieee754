import FP.IEEE.Software.BoundedScaling

/-! Kernel regressions for associated-integer scaling and both logB results. -/
namespace FP.IEEE.Software

private def observedFlags (r : Result α) : List Bool :=
  [.invalid, .divideByZero, .overflow, .underflow, .inexact].map r.flags

private def observedInt (r : Result Int32) : Int32 × List Bool := (r.value, observedFlags r)

private def observedWord (r : Result (BitVec w)) : ℕ × List Bool :=
  (r.value.toNat, observedFlags r)

example :
    observedWord (scaleBInt32 fp32 .nearestEven 1 Int32.maxValue) =
      (0x7f800000, [false, false, true, false, true]) ∧
    observedWord (scaleBInt32 fp32 .towardZero 0x80000001 Int32.maxValue) =
      (0xff7fffff, [false, false, true, false, true]) ∧
    observedWord (scaleBInt32 fp64 .nearestAway 0x8000000000000001 Int32.maxValue) =
      (0xfff0000000000000, [false, false, true, false, true]) ∧
    observedWord (scaleBInt32 fp64 .towardNegative 1 Int32.maxValue) =
      (0x7fefffffffffffff, [false, false, true, false, true]) := by decide +kernel

example :
    observedWord (scaleBInt32 fp32 .nearestEven 0xff7fffff Int32.minValue) =
      (0x80000000, [false, false, false, true, true]) ∧
    observedWord (scaleBInt32 fp32 .towardPositive 0x7f7fffff Int32.minValue) =
      (1, [false, false, false, true, true]) ∧
    observedWord (scaleBInt32 fp64 .towardNegative 0xffefffffffffffff Int32.minValue) =
      (0x8000000000000001, [false, false, false, true, true]) ∧
    observedWord (scaleBInt32 fp64 .towardPositive 0xffefffffffffffff Int32.minValue) =
      (0x8000000000000000, [false, false, false, true, true]) := by decide +kernel

example :
    observedWord (scaleBInt32 fp32 .towardNegative 0x80000000 Int32.maxValue) =
      (0x80000000, [false, false, false, false, false]) ∧
    observedWord (scaleBInt32 fp64 .nearestEven 0xfff0000000000000 Int32.minValue) =
      (0xfff0000000000000, [false, false, false, false, false]) ∧
    observedWord (scaleBInt32 fp32 .nearestEven 0x7f800003 0) =
      (0x7fc00003, [true, false, false, false, false]) ∧
    observedWord (scaleBInt32 fp32 .nearestEven 0xffc01234 0) =
      (0xffc01234, [false, false, false, false, false]) := by decide +kernel

example :
    observedWord (scaleBInt32 fp32 .towardPositive 0x80000001 0) =
      (0x80000001, [false, false, false, false, false]) ∧
    observedWord (scaleBInt32 fp32 .nearestEven 0x00800000 (-1)) =
      (0x00400000, [false, false, false, false, false]) ∧
    observedWord (scaleBInt32 fp32 .nearestAway 1 (-1)) =
      (1, [false, false, false, true, true]) ∧
    observedWord (scaleBInt32 fp32 .nearestEven 1 (-1)) =
      (0, [false, false, false, true, true]) := by decide +kernel

example :
    observedInt (logBInt fp32 0x80000001) = (-149, [false, false, false, false, false]) ∧
    observedInt (logBInt fp64 1) = (-1074, [false, false, false, false, false]) ∧
    observedInt (logBInt fp32 0x7f7fffff) = (127, [false, false, false, false, false]) ∧
    observedInt (logBInt fp64 0x7fefffffffffffff) = (1023, [false, false, false, false, false]) := by
  decide +kernel

example :
    observedInt (logBInt fp32 0x80000000) = (Int32.minValue, [true, false, false, false, false]) ∧
    observedInt (logBInt fp64 0x7ff0000000000000) = (Int32.minValue, [true, false, false, false, false]) ∧
    observedInt (logBInt fp32 0x7fc00003) = (Int32.minValue, [true, false, false, false, false]) ∧
    observedInt (logBInt fp64 0x7ff0000000000003) = (Int32.minValue, [true, false, false, false, false]) := by
  decide +kernel

example :
    observedWord (logBFloat fp32 0x3f800000) = (0, [false, false, false, false, false]) ∧
    observedWord (logBFloat fp32 0x80000001) = (0xc3150000, [false, false, false, false, false]) ∧
    observedWord (logBFloat fp64 1) = (0xc090c80000000000, [false, false, false, false, false]) := by
  decide +kernel

example :
    observedWord (logBFloat fp32 0x80000000) = (0xff800000, [false, true, false, false, false]) ∧
    observedWord (logBFloat fp64 0) = (0xfff0000000000000, [false, true, false, false, false]) ∧
    observedWord (logBFloat fp64 0xfff0000000000000) =
      (0x7ff0000000000000, [false, false, false, false, false]) ∧
    observedWord (logBFloat fp32 0xff800003) = (0xffc00003, [true, false, false, false, false]) ∧
    observedWord (logBFloat fp64 0x7ff8000000000003) =
      (0x7ff8000000000003, [false, false, false, false, false]) := by decide +kernel

end FP.IEEE.Software

/-- info: 'FP.IEEE.Spec.IsBinaryExponent.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.IsBinaryExponent.unique
/-- info: 'FP.IEEE.Software.logBFormat_int32_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.logBFormat_int32_range
/-- info: 'FP.IEEE.Software.logBInt_sentinel_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.logBInt_sentinel_outside
/-- info: 'FP.IEEE.Software.finiteExponent?_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.finiteExponent?_range
/-- info: 'FP.IEEE.Software.logBInt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.logBInt_spec
/-- info: 'FP.IEEE.Software.logBFloat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.logBFloat_spec
/-- info: 'FP.IEEE.Software.logBFloat_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.logBFloat_one
/-- info: 'FP.IEEE.Software.scaleB_large_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.scaleB_large_positive
/-- info: 'FP.IEEE.Software.scaleB_large_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.scaleB_large_negative
/-- info: 'FP.IEEE.Software.scaleBBounded_eq_scaleB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.scaleBBounded_eq_scaleB
/-- info: 'FP.IEEE.Software.scaleBInt32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.scaleBInt32_spec
/-- info: 'FP.IEEE.Software.scaleBInt32_extremes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.scaleBInt32_extremes
/-- info: 'FP.IEEE.Software.scaleBInt32_zero_factor_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.scaleBInt32_zero_factor_finite
/-- info: 'FP.IEEE.Software.scaleBInt32_quietNaN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.scaleBInt32_quietNaN

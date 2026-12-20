import FP.IEEE.Software.IntegralRounding

/-! Kernel regressions for the integral rounding operations and their flags. -/
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace FP.IEEE.Software.Tests

private def flags (r : Result α) : List Bool :=
  [.invalid, .divideByZero, .overflow, .underflow, .inexact].map r.flags

private def named (I : Interchange) [I.Valid] [I.IntegralRange] (a : I.Word) :
    List (Result I.Word) :=
  [roundToIntegralTiesToEven I a, roundToIntegralTiesToAway I a, roundToIntegralTowardZero I a,
    roundToIntegralTowardPositive I a, roundToIntegralTowardNegative I a]

private def exact (I : Interchange) [I.Valid] [I.IntegralRange] (a : I.Word) :
    List (Result I.Word) :=
  [.nearestEven, .nearestAway, .towardZero, .towardPositive, .towardNegative].map
    (fun m => roundToIntegralExact I m a)

private def clear : List Bool := [false, false, false, false, false]
private def inexact : List Bool := [false, false, false, false, true]
private def invalid : List Bool := [true, false, false, false, false]

-- Positive and negative ties, with either the lower or upper integer even.
example : (named fp32 0x40200000).map Result.value =
      [0x40000000, 0x40400000, 0x40000000, 0x40400000, 0x40000000] ∧
    (named fp32 0xbfc00000).map Result.value =
      [0xc0000000, 0xc0000000, 0xbf800000, 0xbf800000, 0xc0000000] ∧
    (named fp32 0xbfc00000).map flags = List.replicate 5 clear ∧
    (exact fp32 0xbfc00000).map flags = List.replicate 5 inexact := by decide +kernel

example : (named fp64 0x3ff8000000000000).map Result.value =
      [0x4000000000000000, 0x4000000000000000, 0x3ff0000000000000,
        0x4000000000000000, 0x3ff0000000000000] ∧
    (exact fp64 0xc004000000000000).map Result.value =
      [0xc000000000000000, 0xc008000000000000, 0xc000000000000000,
        0xc000000000000000, 0xc008000000000000] ∧
    (named fp64 0x3ff8000000000000).map flags = List.replicate 5 clear ∧
    (exact fp64 0xc004000000000000).map flags = List.replicate 5 inexact := by decide +kernel

-- Ties that return signed zero and least subnormals rounded to zero or one.
example : (roundToIntegralTiesToEven fp32 0xbf000000).value = 0x80000000#32 ∧
    (roundToIntegralTiesToAway fp32 0xbf000000).value = 0xbf800000#32 ∧
    (roundToIntegralTowardZero fp32 1).value = 0#32 ∧
    (roundToIntegralTowardNegative fp32 0x80000001).value = 0xbf800000#32 ∧
    flags (roundToIntegralExact fp32 .towardPositive 0x80000001) = inexact := by decide +kernel

example : (roundToIntegralTiesToEven fp64 0x3fe0000000000000).value = 0#64 ∧
    (roundToIntegralTiesToAway fp64 0x3fe0000000000000).value = 0x3ff0000000000000#64 ∧
    (roundToIntegralTowardPositive fp64 0x8000000000000001).value = 0x8000000000000000#64 ∧
    (roundToIntegralTowardPositive fp64 1).value = 0x3ff0000000000000#64 ∧
    flags (roundToIntegralExact fp64 .towardZero 1) = inexact := by decide +kernel

-- The last halfway input before the unit-spacing binade rounds into it.
example :
    let r := roundToIntegralExact fp32 .nearestEven 0x4affffff
    (r.value, flags r) = (0x4b000000#32, inexact) := by decide +kernel

example :
    let r := roundToIntegralExact fp64 .nearestEven 0x432fffffffffffff
    (r.value, flags r) = (0x4330000000000000#64, inexact) := by decide +kernel

-- Already integral encodings remain unchanged, including both signs of zero.
example : ([0, 0x80000000, 0xc0e00000, 0x7f7fffff].map fun a =>
      (exact fp32 a).map fun r => (r.value, flags r)) =
    [0, 0x80000000, 0xc0e00000, 0x7f7fffff].map
      (fun a => List.replicate 5 (a, clear)) := by decide +kernel

example : ([0, 0x8000000000000000, 0x401c000000000000, 0xffefffffffffffff].map fun a =>
      (exact fp64 a).map fun r => (r.value, flags r)) =
    [0, 0x8000000000000000, 0x401c000000000000, 0xffefffffffffffff].map
      (fun a => List.replicate 5 (a, clear)) := by decide +kernel

-- Both infinities and quiet NaNs retain their words, and signaling NaNs are
-- quieted with their sign and payload intact.
example : (exact fp32 0x7f800000).map (fun r => (r.value, flags r)) =
      List.replicate 5 (0x7f800000, clear) ∧
    (exact fp32 0xff800000).map (fun r => (r.value, flags r)) =
      List.replicate 5 (0xff800000, clear) ∧
    (named fp32 0x7fc01234).map (fun r => (r.value, flags r)) =
      List.replicate 5 (0x7fc01234, clear) ∧
    (exact fp32 0xff801234).map (fun r => (r.value, flags r)) =
      List.replicate 5 (0xffc01234, invalid) := by decide +kernel

example : (exact fp64 0x7ff0000000000000).map (fun r => (r.value, flags r)) =
      List.replicate 5 (0x7ff0000000000000, clear) ∧
    (exact fp64 0xfff0000000000000).map (fun r => (r.value, flags r)) =
      List.replicate 5 (0xfff0000000000000, clear) ∧
    (exact fp64 0xfff8000000001234).map (fun r => (r.value, flags r)) =
      List.replicate 5 (0xfff8000000001234, clear) ∧
    (named fp64 0x7ff0000000001234).map (fun r => (r.value, flags r)) =
      List.replicate 5 (0x7ff8000000001234, invalid) := by decide +kernel

example :
    let r := (Env.mk .towardPositive (Flags.singleton .overflow)).run
      (fun m => roundToIntegralExact fp32 m 0x40200000)
    (r.1, flags ⟨r.1, r.2.flags⟩) = (0x40400000#32, [false, false, true, false, true]) := by
  decide +kernel

example :
    let r := (Env.mk .towardPositive (Flags.singleton .inexact)).run
      (fun _ => roundToIntegralTowardNegative fp64 0xc004000000000000)
    (r.1, flags ⟨r.1, r.2.flags⟩) = (0xc008000000000000#64, inexact) ∧
      r.2.mode = .towardPositive := by decide +kernel

end FP.IEEE.Software.Tests

/-- info: 'FP.IEEE.Spec.roundInteger_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.roundInteger_representable

/-- info: 'FP.IEEE.Software.roundIntWithInexact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundIntWithInexact_spec

/-- info: 'FP.IEEE.Software.roundToIntegral_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundToIntegral_spec

/-- info: 'FP.IEEE.Software.roundToIntegralExact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundToIntegralExact_spec

/-- info: 'FP.IEEE.Software.roundToIntegral_zero_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundToIntegral_zero_word

/-- info: 'FP.IEEE.Software.roundToIntegral_nan_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundToIntegral_nan_word

/-- info: 'FP.IEEE.Software.roundToIntegral_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundToIntegral_run

/-- info: 'FP.IEEE.Software.roundToIntegralExact_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundToIntegralExact_run

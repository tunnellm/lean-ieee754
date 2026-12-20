import FP.IEEE.Software.RoundingCharacterization

/-! Boundary regressions and axiom guards for whole-set rounding. -/
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FP.IEEE.Software.Tests

private def modes : List RoundingMode :=
  [.nearestEven, .nearestAway, .towardZero, .towardPositive, .towardNegative]

/-- Halfway from the last subnormal to the first normal, in both signs. -/
example : (modes.map fun m =>
    (roundWithMode fp32 m ((2 : ℚ)^(-126 : ℤ) - (2 : ℚ)^(-150 : ℤ))).value.toNat) =
    [0x00800000, 0x00800000, 0x007fffff, 0x00800000, 0x007fffff] ∧
    (modes.map fun m =>
    (roundWithMode fp64 m (-(2 : ℚ)^(-1022 : ℤ) + (2 : ℚ)^(-1075 : ℤ))).value.toNat) =
    [0x8010000000000000, 0x8010000000000000, 0x800fffffffffffff,
      0x800fffffffffffff, 0x8010000000000000] := by decide +kernel

/-- The midpoint just above a binade boundary uses the coarser spacing. -/
example : (modes.map fun m => (roundWithMode fp32 m (2 + (2 : ℚ)^(-23 : ℤ))).value.toNat) =
    [0x40000000, 0x40000001, 0x40000000, 0x40000001, 0x40000000] ∧
    (modes.map fun m => (roundWithMode fp64 m (-(2 + (2 : ℚ)^(-52 : ℤ)))).value.toNat) =
    [0xc000000000000000, 0xc000000000000001, 0xc000000000000000,
      0xc000000000000000, 0xc000000000000001] := by decide +kernel

/-- The outward directed mode overflows even below the nearest cutoff. -/
example : (modes.map fun m => (roundWithMode fp32 m (maxFinite binary32 + (2 : ℚ)^102)).flags .overflow) =
    [false, false, false, true, false] ∧
    (modes.map fun m => (roundWithMode fp64 m (-(maxFinite binary64 + (2 : ℚ)^969))).flags .overflow) =
    [false, false, false, false, true] := by decide +kernel

/-- Immediately above the nearest cutoff, the inward directed modes still
return maxFinite without overflow, for either sign. -/
example : (modes.map fun m => (roundWithMode fp32 m (maxFinite binary32 + 3 * (2 : ℚ)^102)).flags .overflow) =
    [true, true, false, true, false] ∧
    (modes.map fun m => (roundWithMode fp64 m (-(maxFinite binary64 + 3 * (2 : ℚ)^969))).flags .overflow) =
    [true, true, false, false, true] := by decide +kernel

end FP.IEEE.Software.Tests

/-- info: 'FP.IEEE.Spec.roundWithMode_even_tie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.roundWithMode_even_tie

/-- info: 'FP.IEEE.Spec.roundWithMode_away_tie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.roundWithMode_away_tie

/-- info: 'FP.IEEE.Spec.isFiniteRound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.isFiniteRound_iff

/-- info: 'FP.IEEE.Spec.noOverflowWithMode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.noOverflowWithMode_iff

/-- info: 'FP.IEEE.Spec.nearestRounding_iff_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.nearestRounding_iff_rounding

/-- info: 'FP.IEEE.Software.roundWithMode_finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundWithMode_finite_iff

/-- info: 'FP.IEEE.Software.roundSqrt_finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundSqrt_finite_iff

/-- info: 'FP.IEEE.Software.sqrtOverflow_even_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sqrtOverflow_even_iff

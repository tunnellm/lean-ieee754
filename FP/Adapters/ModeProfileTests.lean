import FP.Adapters.ModeProfile

namespace FP.Adapters.ModeProfileTests
open FP.IEEE NumericalAdapters FP.Adapters.ModeProfile

set_option maxHeartbeats 1000000

private def rounded (m : Mode) (x : ℚ) :=
  Software.roundWithMode fp32 (toIEEE m) x false

private def value (m : Mode) (x : ℚ) :=
  (Interchange.Datum.decode fp32 (rounded m x).value).toRat?

example : value .nearestEven (1 + 1/2^24) = some 1 ∧
    value .nearestAway (1 + 1/2^24) = some (1 + 1/2^23) ∧
    value .nearestAway (-1 - 1/2^24) = some (-1 - 1/2^23) ∧
    value .nearestEven (-1 - 1/2^24) = some (-1) := by decide +kernel

example : value .towardNegative (1 - 1/2^25) = some (1 - 1/2^24) ∧
    value .towardPositive (1 + 1/2^25) = some (1 + 1/2^23) := by decide +kernel

example : (rounded .nearestEven (1/2^149)).flags .inexact = false ∧
    (rounded .nearestAway (1/2^150)).flags .underflow = true ∧
    value .nearestEven (1/2^126 - 1/2^151) = some (1/2^126) := by decide +kernel

example : value .towardZero (2^128) = some (Software.maxFinite binary32) ∧
    (rounded .towardZero (2^128)).flags .overflow = true := by decide +kernel

end FP.Adapters.ModeProfileTests

/-- info: 'FP.Adapters.ModeProfile.legacy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.legacy
/-- info: 'FP.Adapters.ModeProfile.bijective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.bijective
/-- info: 'FP.Adapters.ModeProfile.factor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.factor_pos

/-- info: 'FP.Adapters.ModeProfile.u_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.u_pos

/-- info: 'FP.Adapters.ModeProfile.eta_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.eta_pos

/-- info: 'FP.Adapters.ModeProfile.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.zero

/-- info: 'FP.Adapters.ModeProfile.nearestEven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.nearestEven

/-- info: 'FP.Adapters.ModeProfile.exact_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.exact_round

/-- info: 'FP.Adapters.ModeProfile.nearest_quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.nearest_quantum

/-- info: 'FP.Adapters.ModeProfile.quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.quantum

/-- info: 'FP.Adapters.ModeProfile.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.mixed

/-- info: 'FP.Adapters.ModeProfile.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.relative

/-- info: 'FP.Adapters.ModeProfile.directed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ModeProfile.directed

import FP.Adapters.IEEEFaithful
namespace FP.Adapters.IEEEFaithful.Tests
open FP.IEEE NumericalAdapters ModeProfile

private def gap (x : ℚ) := Software.scaledRound binary32 .towardPositive x -
  Software.scaledRound binary32 .towardNegative x

example : gap 0 = 0 ∧ gap (1/2^150) = 1/2^149 ∧ gap (-1/2^150) = 1/2^149 :=
  by decide +kernel
example : gap (1 - 1/2^25) = 1/2^24 ∧ gap (1 + 1/2^25) = 1/2^23 ∧
    gap (-1 - 1/2^25) = 1/2^23 := by decide +kernel
example : gap (Software.maxFinite binary32) = 0 ∧ gap (-Software.maxFinite binary32) = 0 :=
  by decide +kernel

end FP.Adapters.IEEEFaithful.Tests

/-- info: 'FP.Adapters.IEEEFaithful.bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEFaithful.bracket

/-- info: 'FP.Adapters.IEEEFaithful.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEFaithful.endpoints

/-- info: 'FP.Adapters.IEEEFaithful.faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEFaithful.faithful

/-- info: 'FP.Adapters.IEEEFaithful.ulp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEFaithful.ulp

/-- info: 'FP.Adapters.IEEEFaithful.tie_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEFaithful.tie_even

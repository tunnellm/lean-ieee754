import FP.Adapters.SelectedCast
namespace FP.Adapters.Selected.Tests
open FP.IEEE NumericalAdapters

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

example : ((convert fp32 fp64 .towardPositive).rich.apply 0x80000000#32).word.toNat =
    0x8000000000000000 := by decide +kernel
example : ((convert fp64 fp32 .towardZero).rich.apply 0x7fefffffffffffff#64).word.toNat =
    0x7f7fffff ∧
    ((convert fp64 fp32 .towardZero).rich.apply 0x7fefffffffffffff#64).flags.map
      (· .overflow) = some true := by decide +kernel
example : ((convert fp32 fp32 .nearestAway).rich.apply 0x7f800001#32).word.toNat =
    0x7fc00001 ∧ ((convert fp32 fp32 .nearestAway).rich.apply 0x7f800001#32).flags.map
      (· .invalid) = some true := by decide +kernel
example : ((convert fp64 fp64 .nearestEven).rich.apply 0x7ff8000000000001#64).word.toNat =
    0x7ff8000000000001 := by decide +kernel
example : ((convert fp64 fp32 .towardNegative).rich.apply 0x7ff8000000000001#64).word =
    ((convert fp64 fp32 .towardNegative).rich.apply 0x7ff8000000000002#64).word := by
  decide +kernel
end FP.Adapters.Selected.Tests

/-- info: 'FP.Adapters.Selected.convert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.convert

/-- info: 'FP.Adapters.Selected.widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.widen

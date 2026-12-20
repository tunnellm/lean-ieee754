import FP.Adapters.SelectedDivision

namespace FP.Adapters.Selected.Tests
open FP.IEEE NumericalAdapters
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

example : ((div fp32 .towardZero).rich.apply (0x3f800000#32, 0#32)).word.toNat =
    0x7f800000 ∧
    ((div fp32 .towardPositive).rich.apply (0x3f800000#32, 0x80000000#32)).word.toNat =
      0xff800000 ∧
    ((div fp32 .towardPositive).rich.apply (0x3f800000#32, 0x80000000#32)).flags.map
      (· .divideByZero) = some true := by decide +kernel
example : ((div fp64 .nearestEven).rich.apply (0#64, 0#64)).flags.map (· .invalid) =
    some true := by decide +kernel
example : ((div fp32 .nearestAway).rich.apply (0x3f800000#32, 0x40400000#32)).flags.map
    (· .inexact) = some true := by decide +kernel
example : ((sqrt fp32 .towardNegative).rich.apply 0xbf800000#32).flags.map (· .invalid) =
    some true := by decide +kernel
example : ((sqrt fp64 .towardPositive).rich.apply 0x8000000000000000#64).word.toNat =
    0x8000000000000000 := by decide +kernel
end FP.Adapters.Selected.Tests

/-- info: 'FP.Adapters.Selected.div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.div

/-- info: 'FP.Adapters.Selected.sqrt_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.sqrt_finite

/-- info: 'FP.Adapters.Selected.sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.sqrt

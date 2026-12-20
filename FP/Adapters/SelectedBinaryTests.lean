import FP.Adapters.SelectedBinary

namespace FP.Adapters.Selected.Tests
open FP.IEEE NumericalAdapters

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

example : ((sub fp32 .towardNegative).rich.apply (0x3f800000#32, 0x3f800000#32)).word.toNat =
    0x80000000 ∧
    ((sub fp32 .nearestEven).rich.apply (0x3f800000#32, 0x3f800000#32)).word.toNat = 0 := by
  decide +kernel

example : ((add fp64 .towardZero).rich.apply (0x7ff0000000000000#64, 0#64)).word.toNat =
    0x7ff0000000000000 := by decide +kernel

example : ((mul fp32 .nearestAway).rich.apply (0#32, 0x7f800000#32)).flags.map (· .invalid) =
    some true := by decide +kernel

example : ((mul fp32 .towardPositive).rich.apply (1#32, 0x3f000000#32)).flags.map
    (· .underflow) = some true := by decide +kernel

end FP.Adapters.Selected.Tests

/-- info: 'FP.Adapters.Selected.Site.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Site.total

/-- info: 'FP.Adapters.Selected.Site.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Site.mixed

/-- info: 'FP.Adapters.Selected.Site.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Site.relative

/-- info: 'FP.Adapters.Selected.Site.exact_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Site.exact_value

/-- info: 'FP.Adapters.Selected.rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.rational

/-- info: 'FP.Adapters.Selected.binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.binary

/-- info: 'FP.Adapters.Selected.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.cancellation

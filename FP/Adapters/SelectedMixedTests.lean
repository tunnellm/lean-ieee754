import FP.Adapters.SelectedMixed
namespace FP.Adapters.Selected.Mixed.Tests
open FP.IEEE NumericalAdapters

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

example : let r := result .nearestAway .nearestEven .towardPositive [0x3f800000#32,0x33800000#32]
          r.word.toNat = 0x3f800001 ∧ r.flags.map (· .inexact) = some true :=
  by decide +kernel

example : ((log .nearestAway .nearestEven .towardPositive [0x3f800000#32,0x33800000#32]).sites.map
    (fun e => (e.site, e.raised .inexact))) =
    [(.input,false),(.accumulate,false),(.input,false),(.accumulate,false),(.output,true)] :=
  by decide +kernel

example : (result .towardZero .towardNegative .nearestEven [0x80000000#32]).word.toNat =
    0x80000000 := by decide +kernel
example : (result .towardZero .towardNegative .nearestEven [0x7f800001#32]).flags.map
    (· .invalid) = some true := by decide +kernel

end FP.Adapters.Selected.Mixed.Tests

/-- info: 'FP.Adapters.Selected.Mixed.flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Mixed.flags

/-- info: 'FP.Adapters.Selected.Mixed.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Mixed.raw

/-- info: 'FP.Adapters.Selected.Mixed.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Mixed.bound

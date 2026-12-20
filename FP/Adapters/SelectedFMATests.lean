import FP.Adapters.SelectedFMA

namespace FP.Adapters.Selected.Tests
open FP.IEEE NumericalAdapters

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

/-- (1 + 2⁻²³)(1 - 2⁻²³) - 1. The rounded product is 1. -/
example :
    let a := 0x3f800001#32
    let b := 0x3f7ffffe#32
    let c := 0xbf800000#32
    let p := ((mul fp32 .nearestEven).rich.apply (a,b)).word
    ((add fp32 .nearestEven).rich.apply (p,c)).word.toNat = 0 ∧
    ((fma fp32 .nearestEven).rich.apply (a,b,c)).word.toNat = 0xa8800000 := by decide +kernel

example : ((fma fp32 .nearestAway).rich.apply (0#32, 0x7f800000#32, 0x7fc00001#32)).flags.map
    (· .invalid) = some true := by decide +kernel

example : ((fma fp64 .towardNegative).rich.apply
    (0#64, 0x3ff0000000000000#64, 0x8000000000000000#64)).word.toNat =
      0x8000000000000000 := by decide +kernel

end FP.Adapters.Selected.Tests

/-- info: 'FP.Adapters.Selected.fma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.fma

import FP.Adapters.SelectedSafety
namespace FP.Adapters.Selected.Safety.Tests
open FP.IEEE NumericalAdapters.Safety
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

/-- An exact least subnormal is finite and raises no underflow. -/
example : let t := separate fp32 .nearestEven 1#32 0x3f800000#32 0#32
          check .finite t = true ∧ check .noSubnormal t = false ∧
          check (.clear .underflow) t = true ∧ check .noFlush t = true := by decide +kernel

/-- Half a least subnormal rounds to zero. -/
example : let t := report fp32 .nearestEven .mul 1#32 0x3f000000#32
          check .finite t = true ∧ check .noSubnormal t = true ∧
          check (.clear .underflow) t = false ∧ check .noFlush t = false := by decide +kernel

example : let t := separate fp32 .towardNegative 0#32 0x3f800000#32 0#32
          check .noFlush t = true ∧ check (.clear .invalid) t = true ∧
          check (.clear .divideByZero) t = true ∧ check (.clear .overflow) t = true :=
  by decide +kernel

example : let t := report fp32 .towardZero .mul 0x7f7fffff#32 0x40000000#32
          check .finite t = true ∧ check (.clear .overflow) t = false := by decide +kernel
end FP.Adapters.Selected.Safety.Tests

/-- info: 'FP.Adapters.Selected.Safety.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Safety.result

/-- info: 'FP.Adapters.Selected.Safety.clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Safety.clear

/-- info: 'FP.Adapters.Selected.Safety.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Safety.finite

/-- info: 'FP.Adapters.Selected.Safety.no_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Safety.no_flush

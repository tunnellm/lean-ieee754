import FP.Adapters.SelectedSum

namespace FP.Adapters.Selected.SumTests
open FP.IEEE NumericalAdapters

private def a : ℕ → fp32.Word
  | 0 => 0x4c000000#32
  | 1 => 0xcc000000#32
  | _ => 0x3f800000#32

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

example : (sum fp32 .nearestEven a (sequentialTree 0 3)).word.toNat = 0x3f800000 ∧
    (sum fp32 .nearestEven a (pairwiseTree 0 3)).word.toNat = 0 ∧
    (sum fp32 .nearestEven a (pairwiseTree 0 3)).flags.map (· .inexact) = some true :=
  by decide +kernel

example : (sum fp64 .towardZero (fun _ => 0x8000000000000000#64) (.input 0)).word.toNat =
    0x8000000000000000 := by decide +kernel

example : (sumLog fp64 .towardPositive (fun _ => 0#64) (.add .zero (.input 0))).sites.length = 1 :=
  by decide +kernel

end FP.Adapters.Selected.SumTests

/-- info: 'FP.Adapters.Selected.decode_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.decode_zero

/-- info: 'FP.Adapters.Selected.sum_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.sum_agrees

/-- info: 'FP.Adapters.Selected.sum_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.sum_total

/-- info: 'FP.Adapters.Selected.sequential_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.sequential_total

/-- info: 'FP.Adapters.Selected.sum_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.sum_flags

/-- info: 'FP.Adapters.Selected.sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.sum_bound

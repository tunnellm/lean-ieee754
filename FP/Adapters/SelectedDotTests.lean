import FP.Adapters.SelectedDot
namespace FP.Adapters.Selected.Dot.Tests
open FP.IEEE Interchange NumericalAdapters

set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private def a : ℕ → fp32.Word
  | 0 => 0xbf800000#32
  | _ => 0x3f800001#32
private def b : ℕ → fp32.Word
  | 0 => 0x3f800000#32
  | _ => 0x3f7ffffe#32

private theorem projected (r : Logged (ℕ × Action) fp32.Word) (q : ℚ)
    (h : (Datum.decode fp32 r.value).toRat? = some q) :
    (result fp32 r).finiteOnly = some (q : ℝ) := by
  rw [result, Logged.observe_finite, ← Datum.toRat?_decode, h]
  rfl

example : (result fp32 (separate fp32 .nearestEven a b 2)).finiteOnly = some ((0 : ℚ) : ℝ) :=
  projected _ _ (by decide +kernel)
example : (result fp32 (fused fp32 .nearestEven a b 2)).finiteOnly =
    some ((-1/2^46 : ℚ) : ℝ) := projected _ _ (by decide +kernel)
example : (separate fp32 .nearestEven a b 2).value.toNat = 0 ∧
    (fused fp32 .nearestEven a b 2).value.toNat = 0xa8800000 ∧
    Logged.flags (separate fp32 .nearestEven a b 2) .inexact = true ∧
    Logged.flags (fused fp32 .nearestEven a b 2) .inexact = false := by decide +kernel

example (m : Mode) (x y : ℕ → fp64.Word) (n : ℕ) :
    EventLog.collapse (fused fp64 m x y n) = chain fp64 m x y n := fused_total _ _ _ _ _

end FP.Adapters.Selected.Dot.Tests

/-- info: 'FP.Adapters.Selected.Dot.separate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Dot.separate_total

/-- info: 'FP.Adapters.Selected.Dot.fused_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Dot.fused_total

/-- info: 'FP.Adapters.Selected.Dot.flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Dot.flags

/-- info: 'FP.Adapters.Selected.Dot.fused_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Dot.fused_error

/-- info: 'FP.Adapters.Selected.Dot.fused_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Dot.fused_bound

/-- info: 'FP.Adapters.Selected.Dot.separate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.Dot.separate_bound

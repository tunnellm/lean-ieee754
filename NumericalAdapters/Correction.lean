import Mathlib.Data.Real.Basic

/-! Shared correction schedule. Keep the original namespace for compatibility. -/
noncomputable section
namespace FP.Adapters.ExactOperations

/-- FastTwoSum's three rounded sites: add, subtract, add. This definition does
not assert exactness based on operand ordering alone. -/
structure CorrectionTrace where
  high : ℝ
  difference : ℝ
  low : ℝ

def correction (add sub : ℝ → ℝ → ℝ) (a b : ℝ) : CorrectionTrace :=
  let high := add a b
  let difference := sub a high
  ⟨high, difference, add difference b⟩

def CorrectionTrace.exact (t : CorrectionTrace) (a b : ℝ) : Prop :=
  t.high + t.low = a + b

end FP.Adapters.ExactOperations

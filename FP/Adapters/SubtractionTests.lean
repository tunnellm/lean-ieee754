import FP.Adapters.Subtraction
namespace FP.Adapters.SubtractionTests

/-- Lower operand bounds alone provide no positive lower bound on a difference. -/
theorem normal_operand_bounds_allow_tiny (lower : ℝ) (hl : 0 < lower) :
    lower ≤ |lower| ∧ lower ≤ |lower + lower / 2| ∧
      0 < |lower - (lower + lower / 2)| ∧
      |lower - (lower + lower / 2)| < lower := by
  have hx : 0 ≤ lower + lower / 2 := by positivity
  have hd : lower - (lower + lower / 2) = -(lower / 2) := by ring
  rw [abs_of_pos hl, abs_of_nonneg hx, hd, abs_neg, abs_of_pos (by positivity : 0 < lower / 2)]
  constructor
  · exact le_rfl
  constructor
  · linarith
  constructor <;> linarith

/-- Exact zero is compatible with a profile that has a positive normal threshold. -/
theorem cancellation_exact : (1 : ℝ) - 1 = 0 :=
  Subtraction.cancellation_zero
    (S := fun z : ℝ => z = 0) (sub := fun x y => x - y)
    (guard := fun x y => x = y) rfl
    (fun x y hg => ⟨by simp [hg], fun z _ => by simp [hg]⟩) (x := 1) rfl

end FP.Adapters.SubtractionTests

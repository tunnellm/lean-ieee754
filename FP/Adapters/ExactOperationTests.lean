import FP.Adapters.ExactOperations

namespace FP.Adapters.ExactOperationTests
open NumericalAdapters ExactOperations

def smallGrid (x : ℝ) : Prop := x = -(1 / 8 : ℝ) ∨ x = 0 ∨ x = 1 / 8

theorem smallGrid_neg {x : ℝ} (h : smallGrid x) : smallGrid (-x) := by
  rcases h with h | h | h <;> rcases h with rfl <;> norm_num [smallGrid]

/-- Exactness can include values below a chosen normal threshold. -/
theorem subnormal_magnitude_exact :
    smallGrid (1 / 8 : ℝ) ∧ |(1 / 8 : ℝ)| < 1 ∧
      (ExactError (1 / 8 : ℝ) (1 / 8 : ℝ)) := by
  norm_num [smallGrid, ExactError]

theorem scaling_requires_closure :
    smallGrid (1 / 8 : ℝ) ∧ ¬smallGrid (scaled (1 / 8, (-1 : ℤ))) := by
  norm_num [smallGrid, scaled]

theorem exact_abs_from_neg_closed :
    ExactProfile (fun x => |x|) (fun x => |x|) smallGrid :=
  absolute (fun _ h => smallGrid_neg h)
    (fun x hx => ⟨abs_mem (fun _ h => smallGrid_neg h) hx, fun z _ => by simp⟩)

/-- A rounded high part may be inexact while its separate correction is exact. -/
theorem correction_recovers_inexact_high :
    (correction (fun x y => if x = 1 then 1 else y) (fun x y => x - y)
      1 (1 / 8 : ℝ)).exact 1 (1 / 8 : ℝ) ∧
    (correction (fun x y => if x = 1 then 1 else y) (fun x y => x - y)
      1 (1 / 8 : ℝ)).high ≠ 1 + (1 / 8 : ℝ) := by
  norm_num [correction, CorrectionTrace.exact]

end FP.Adapters.ExactOperationTests

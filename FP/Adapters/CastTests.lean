import FP.Adapters.Casts
import Mathlib.Tactic

namespace FP.Adapters.CastTests
open Casts

theorem retain_both_additive_terms :
    FP.MixedError 0 (1 / 8 : ℝ) 1 (9 / 8) ∧
    FP.MixedError 0 (1 / 8 : ℝ) (9 / 8) (5 / 4) ∧
    FP.MixedError 0 (1 / 4 : ℝ) 1 (5 / 4) ∧
    ¬FP.MixedError 0 (1 / 8 : ℝ) 1 (5 / 4) := by
  norm_num [FP.MixedError]

/-- The first cast guard says nothing about the second rounded input. -/
theorem second_site_must_be_checked :
    (fun x : ℝ => x ≤ 1) 1 ∧
      ¬(fun x : ℝ => x ≤ 1) ((fun x : ℝ => x + 1 / 8) 1) := by
  norm_num

theorem composed_mixed_attains_endpoint :
    FP.MixedError (0 + 0 + 0 * 0) ((1 + 0) * (1 / 8) + 1 / 8)
      (1 : ℝ) (5 / 4) :=
  mixed_compose (by norm_num)
    (by norm_num [FP.MixedError] : FP.MixedError 0 (1 / 8) (1 : ℝ) (9 / 8))
    (by norm_num [FP.MixedError] : FP.MixedError 0 (1 / 8) (9 / 8 : ℝ) (5 / 4))

end FP.Adapters.CastTests

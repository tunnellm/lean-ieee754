import FP.Adapters.IEEE
import Mathlib.Tactic

namespace FP.Adapters.Tests
open NumericalAdapters FP.IEEE

/-- Every finite triple meeting the two actual operation ranges gets the mixed bound. -/
example (a b c : fp32.Word) (x y z : ℝ)
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (hc : fp32.decode? c = some z)
    (hm : |x * y| < binary32.overflowThreshold)
    (hs : |binary32.roundFinite (x * y) + z| < binary32.overflowThreshold) :
    ∃ r, fp32.decode? ((nearestEvenExecution fp32).mulAdd a b c) = some r ∧
      |r - (x * y + z)| ≤
        (1 + binary32.unitRoundoff) *
          (binary32.unitRoundoff * |x * y| + binary32.minSubnormal / 2) +
        binary32.unitRoundoff * |x * y + z| + binary32.minSubnormal / 2 :=
  binary32_mixed_adapter.2.mulAdd_bound binary32_mixed_adapter.1
    binary32.unitRoundoff_pos.le ha hb hc hm hs

/-- Stronger guards supply the conventional two relative-error witnesses. -/
example (a b c : fp64.Word) (x y z : ℝ)
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (hc : fp64.decode? c = some z)
    (hm : binary64.Safe (x * y))
    (hs : binary64.Safe (binary64.roundFinite (x * y) + z)) :
    ∃ p r deltaMul deltaAdd : ℝ,
      fp64.decode? (Software.mul fp64 .nearestEven a b).value = some p ∧
      fp64.decode? ((nearestEvenExecution fp64).mulAdd a b c) = some r ∧
      |deltaMul| ≤ binary64.unitRoundoff ∧ p = (x * y) * (1 + deltaMul) ∧
      |deltaAdd| ≤ binary64.unitRoundoff ∧ r = (p + z) * (1 + deltaAdd) :=
  binary64_relative_adapter.2.mulAdd_witness binary64_relative_adapter.1 ha hb hc hm hs

/-- Zero is allowed by the stronger guard, including exact cancellation. -/
example (x : ℝ) : (safeGuards binary32).add x (-x) := by
  exact Or.inl (add_neg_cancel x)

example (x : ℝ) : (safeGuards binary64).add x (-x) := by
  exact Or.inl (add_neg_cancel x)

/-- The product at half-minSubnormal needs the mixed profile, in both formats. -/
private theorem not_safe_half_minSubnormal (F : Format) :
    ¬ F.Safe (F.minSubnormal / 2) := by
  have hp : 0 < F.minSubnormal := by unfold Format.minSubnormal; positivity
  have hs : F.minSubnormal ≤ F.minNormal := by
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hhalf : 0 < F.minSubnormal / 2 := by positivity
  intro h
  rcases h with hzero | ⟨hn, _⟩
  · exact (ne_of_gt hhalf) hzero
  · rw [abs_of_pos hhalf] at hn
    linarith

example : ¬ binary32.Safe (binary32.minSubnormal / 2) :=
  not_safe_half_minSubnormal binary32

example : ¬ binary64.Safe (binary64.minSubnormal / 2) :=
  not_safe_half_minSubnormal binary64

end FP.Adapters.Tests

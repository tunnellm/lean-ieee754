import FP.Basic
import NumericalAdapters.FirstOrder
import Mathlib.Tactic.NormNum

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FP.Adapters.FirstOrderTests
open NumericalAdapters FirstOrder Filter
open scoped Topology

/-- At n*u=1/2 the quadratic coefficient pays the remaining half.
The same coefficient formula underestimates gamma outside its supplied cap. -/
theorem cap_is_material :
    Bound (1/4) (2*(1/4)) 8 (FP.gamma (1/4) 2) ∧
      ¬Bound (1/4) (3*(1/4)) 18 (FP.gamma (1/4) 3) := by
  constructor
  · constructor <;> norm_num [FP.gamma]
  · intro h
    have hb := h.bound
    norm_num [FP.gamma] at hb

/-- Any sequence choosing only binary32 or binary64 has a fixed positive
roundoff lower bound, so it cannot be a precision-to-zero family. -/
theorem two_formats_do_not_tend_to_zero (choose32 : ℕ → Bool) :
    ¬Tendsto (fun n => if choose32 n then BinaryParameters.binary32.unitRoundoff
      else BinaryParameters.binary64.unitRoundoff) atTop (𝓝 0) := by
  apply not_tendsto_zero_of_lower BinaryParameters.binary64.unitRoundoff_pos
  intro n
  cases h : choose32 n <;>
    norm_num [h, BinaryParameters.unitRoundoff, BinaryParameters.binary32,
      BinaryParameters.binary64, zpow_neg]

/-- Increasing precision is a distinct parameter family and keeps the original
count cap; arithmetic realization and range still need their own suppliers. -/
theorem binary32_family_size (count : ℕ)
    (h : (count:ℝ)*BinaryParameters.binary32.unitRoundoff ≤ 1/2) :
    ∀ extra, (count:ℝ)*(precisionParameters BinaryParameters.binary32 extra).unitRoundoff ≤ 1/2 :=
  fun extra => precision_count_cap BinaryParameters.binary32 extra count (1/2) h

end FP.Adapters.FirstOrderTests

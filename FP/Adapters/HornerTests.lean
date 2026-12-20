import FP.Adapters.Horner

namespace FP.Adapters.HornerTests
open NumericalAdapters Horner

/-- An abstract mixed contract can attain the entire propagated additive budget. -/
def additiveModel : ScalarModel where
  add := fun x y => x + y + 1
  mul := fun x y => x * y + 2

def allGuards : ScalarGuards := ⟨fun _ _ => True, fun _ _ => True⟩

theorem additive_contracts : MixedContracts additiveModel allGuards 0 1 0 2 := by
  constructor
  · intro x y _
    unfold FP.MixedError additiveModel
    ring_nf
    norm_num
  · intro x y _
    unfold FP.MixedError additiveModel
    ring_nf
    norm_num

theorem additive_budget_attained :
    |rounded additiveModel 2 0 [0, 0, 0] - exactValue 2 0 [0, 0, 0]| =
      Horner.residual 0 1 2 2 3 := by
  norm_num [rounded, exactValue, additiveModel, ScalarModel.mulAdd,
    Horner.residual, FP.geomWeight, Finset.sum_range_succ]

/-- At x=0 earlier errors are not amplified into later steps. -/
example : Horner.residual 0 1 2 0 3 = 3 := by
  norm_num [Horner.residual, FP.geomWeight, Finset.sum_range_succ]

/-- The leading coefficient is already stored; an empty schedule rounds nothing. -/
example (m : ScalarModel) (x a : ℝ) :
    |rounded m x a [] - exactValue x a []| = 0 := by
  simp [rounded, exactValue]

/-- Leading zeros can lower degree while the specified schedule still has four sites. -/
example : (polynomial 0 [0, 1]).natDegree = 0 ∧ 2 * ([0, 1] : List ℝ).length = 4 := by
  simp [polynomial]

end FP.Adapters.HornerTests

import NumericalAdapters.Correlated
import FP.Adapters.Profiles

/-! FP compatibility names and backend endpoint obstruction. -/
noncomputable section
namespace FP.Adapters
open NumericalAdapters
export NumericalAdapters (CorrelatedWitness CorrelatedProfile)

namespace CorrelatedWitness
export NumericalAdapters.CorrelatedWitness (mk equation relative_bound additive_bound disjoint)
variable {R A R' A' : ℝ → Prop} {x y d r u eta v theta : ℝ}

theorem of_product_zero (he : y = x * (1 + d) + r) (hd : R d) (hr : A r)
    (hp : d * r = 0) : CorrelatedWitness R A x y d r := by
  exact NumericalAdapters.CorrelatedWitness.of_product_zero he hd hr hp

theorem product_zero (h : CorrelatedWitness R A x y d r) : d * r = 0 := by
  exact NumericalAdapters.CorrelatedWitness.product_zero h

theorem weaken (h : CorrelatedWitness R A x y d r)
    (hr : ∀ z, R z → R' z) (ha : ∀ z, A z → A' z) :
    CorrelatedWitness R' A' x y d r := by
  exact NumericalAdapters.CorrelatedWitness.weaken h hr ha

theorem strict_relative_of_slack
    (h : CorrelatedWitness (fun z => |z| ≤ u) (fun z => |z| ≤ eta) x y d r)
    (hu : u < v) (he : eta ≤ theta) :
    CorrelatedWitness (fun z => |z| < v) (fun z => |z| ≤ theta) x y d r := by
  exact NumericalAdapters.CorrelatedWitness.strict_relative_of_slack h hu he

theorem strict_both_of_slack
    (h : CorrelatedWitness (fun z => |z| ≤ u) (fun z => |z| ≤ eta) x y d r)
    (hu : u < v) (he : eta < theta) :
    CorrelatedWitness (fun z => |z| < v) (fun z => |z| < theta) x y d r := by
  exact NumericalAdapters.CorrelatedWitness.strict_both_of_slack h hu he

theorem mixed
    (h : CorrelatedWitness (fun z => |z| ≤ u) (fun z => |z| ≤ eta) x y d r) :
    FP.MixedError u eta x y := by
  exact NumericalAdapters.CorrelatedWitness.mixed h

theorem relative_of_zero_additive
    (h : CorrelatedWitness (fun z => |z| ≤ u) A x y d r) (hr : r = 0) :
    FP.RelativeError u x y := by
  exact NumericalAdapters.CorrelatedWitness.relative_of_zero_additive h hr

/-- At a half-grid endpoint rounded to zero, a strict half-grid additive bound
cannot hold with a strict relative budget below one. -/
theorem half_grid_strict_impossible (heta : 0 < eta) (hu : u < 1) :
    ¬ ∃ d r, CorrelatedWitness (fun z => |z| < u) (fun z => |z| < eta) eta 0 d r := by
  rintro ⟨d, r, h⟩
  rcases h.disjoint with hd | hr
  · have he := h.equation
    have hb := h.additive_bound
    rw [hd] at he
    have hr : r = -eta := by nlinarith
    rw [hr, abs_neg, abs_of_pos heta] at hb
    exact (lt_irrefl eta) hb
  · have he := h.equation
    rw [hr] at he
    have hd : d = -1 := by nlinarith
    have hb := h.relative_bound
    rw [hd] at hb
    norm_num at hb
    linarith

end CorrelatedWitness

theorem CorrelatedProfile.execution : ∀ {ι α : Type*} {spec model : ι → ℝ}
    {guard : ι → Prop} {relative additive : ι → ℝ → Prop}
    {execute : ι → α} {decode : α → Option ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : CorrelatedProfile spec model guard relative additive) {i : ι} (hg : guard i),
    ∃ y d r, decode (execute i) = some y ∧
      CorrelatedWitness (relative i) (additive i) (spec i) y d r :=
  @NumericalAdapters.CorrelatedProfile.execution

end FP.Adapters

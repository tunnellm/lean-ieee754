import NumericalAdapters.ComputedError
import FP.Adapters.Profiles

/-! Compatibility statements retain the FP predicates and definitions.
The proofs are supplied by backend-neutral transport rules. -/
noncomputable section
namespace FP.Adapters.ComputedError
open NumericalAdapters
universe u v w

def ratio (exact computed : ℝ) : ℝ := |computed - exact| / |computed|

theorem ratio_of_inverse : ∀ {u exact computed : ℝ}
    (h : InverseRelativeError u exact computed) (hc : computed ≠ 0),
    ratio exact computed ≤ u :=
  @NumericalAdapters.ComputedError.ratio_of_inverse

theorem inverse_of_ratio : ∀ {u exact computed : ℝ} (hu : 0 ≤ u) (hc : computed ≠ 0)
    (h : ratio exact computed ≤ u),
    InverseRelativeError u exact computed :=
  @NumericalAdapters.ComputedError.inverse_of_ratio

theorem factor_of_inverse : ∀ {u exact computed : ℝ}
    (h : InverseRelativeError u exact computed) (he : exact ≠ 0),
    ∃ delta, |delta| ≤ u ∧ 1 + delta ≠ 0 ∧ computed = exact / (1 + delta) :=
  @NumericalAdapters.ComputedError.factor_of_inverse

theorem computed_nonzero : ∀ {u exact computed : ℝ} (hu : u < 1)
    (h : FP.RelativeError u exact computed) (he : exact ≠ 0),
    computed ≠ 0 :=
  @NumericalAdapters.ComputedError.computed_nonzero

theorem forward_to_ratio : ∀ {u exact computed : ℝ} (hu : 0 ≤ u) (hu1 : u < 1)
    (h : FP.RelativeError u exact computed) (he : exact ≠ 0),
    computed ≠ 0 ∧ ratio exact computed ≤ u / (1 - u) :=
  @NumericalAdapters.ComputedError.forward_to_ratio

theorem execution_from_forward : ∀ {ι α : Type*} {execute : ι → α}
    {decode : α → Option ℝ} {spec model : ι → ℝ} {guard : ι → Prop} {u : ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : RelativeProfile spec model guard (fun _ => u)) (hu : 0 ≤ u) (hu1 : u < 1)
    {i : ι} (hg : guard i) (hx : spec i ≠ 0),
    ∃ y, decode (execute i) = some y ∧ y ≠ 0 ∧ ratio (spec i) y ≤ u / (1 - u) ∧
      InverseRelativeError (u / (1 - u)) (spec i) y :=
  @NumericalAdapters.ComputedError.execution_from_forward

theorem execution_from_inverse : ∀ {ι α : Type*} {execute : ι → α}
    {decode : α → Option ℝ} {spec model : ι → ℝ} {guard : ι → Prop} {u : ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : InverseProfile spec model guard (fun _ => u))
    {i : ι} (hg : guard i) (hc : model i ≠ 0),
    ∃ y, decode (execute i) = some y ∧ y ≠ 0 ∧ ratio (spec i) y ≤ u ∧
      InverseRelativeError u (spec i) y :=
  @NumericalAdapters.ComputedError.execution_from_inverse

theorem exact_zero_inverse : ∀ {u : ℝ} (hu : 0 ≤ u),
    InverseRelativeError u 0 0 :=
  @NumericalAdapters.ComputedError.exact_zero_inverse

end FP.Adapters.ComputedError

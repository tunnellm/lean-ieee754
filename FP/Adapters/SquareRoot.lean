import NumericalAdapters.SquareRoot
import FP.Adapters.Profiles

/-! Compatibility statements retain the FP predicates and definitions.
The proofs are supplied by backend-neutral transport rules. -/
noncomputable section
namespace FP.Adapters.SquareRoot
open NumericalAdapters
universe u v w

def guard (site : ℝ → Prop) (x : ℝ) : Prop := 0 ≤ x ∧ site (Real.sqrt x)

theorem relative_profile : ∀ {round : ℝ → ℝ} {site : ℝ → Prop} {u : ℝ}
    (h : RelativeProfile id round site (fun _ => u)),
    RelativeProfile Real.sqrt (fun x => round (Real.sqrt x)) (guard site) (fun _ => u) :=
  @NumericalAdapters.SquareRoot.relative_profile

theorem mixed_profile : ∀ {round : ℝ → ℝ} {site : ℝ → Prop} {u eta : ℝ}
    (h : MixedProfile id round site (fun _ => u) (fun _ => eta)),
    MixedProfile Real.sqrt (fun x => round (Real.sqrt x)) (guard site)
      (fun _ => u) (fun _ => eta) :=
  @NumericalAdapters.SquareRoot.mixed_profile

theorem exact_zero : ∀ {round : ℝ → ℝ} (hzero : round 0 = 0),
    round (Real.sqrt 0) = 0 :=
  @NumericalAdapters.SquareRoot.exact_zero

theorem model_sqrt : ∀ {round : ℝ → ℝ} {site : ℝ → Prop} {u : ℝ}
    (h : RelativeProfile id round site (fun _ => u)) {x : ℝ}
    (hx : 0 ≤ x) (hg : site (Real.sqrt x)),
    ∃ delta, |delta| ≤ u ∧ round (Real.sqrt x) = Real.sqrt x * (1 + delta) :=
  @NumericalAdapters.SquareRoot.model_sqrt

theorem execution_relative : ∀ {α : Type*} {round : ℝ → ℝ} {site : ℝ → Prop}
    {execute : ℝ → α} {decode : α → Option ℝ} {u : ℝ}
    (hr : OperationRealizesOn execute decode (fun x => round (Real.sqrt x)) (guard site))
    (he : RelativeProfile id round site (fun _ => u)) {x : ℝ} (hg : guard site x),
    ∃ y, decode (execute x) = some y ∧ FP.RelativeError u (Real.sqrt x) y :=
  @NumericalAdapters.SquareRoot.execution_relative

theorem execution_mixed : ∀ {α : Type*} {round : ℝ → ℝ} {site : ℝ → Prop}
    {execute : ℝ → α} {decode : α → Option ℝ} {u eta : ℝ}
    (hr : OperationRealizesOn execute decode (fun x => round (Real.sqrt x)) (guard site))
    (he : MixedProfile id round site (fun _ => u) (fun _ => eta))
    {x : ℝ} (hg : guard site x),
    ∃ y, decode (execute x) = some y ∧ FP.MixedError u eta (Real.sqrt x) y :=
  @NumericalAdapters.SquareRoot.execution_mixed

theorem normalization_denominator : ∀ {x s mu u : ℝ} (hu : u < 1) (hmu : 0 < mu)
    (hx : mu ≤ Real.sqrt x) (he : FP.RelativeError u (Real.sqrt x) s),
    (1 - u) * mu ≤ s ∧ 0 < s :=
  @NumericalAdapters.SquareRoot.normalization_denominator

theorem normalization_denominator_of_sq : ∀ {x s mu u : ℝ} (hu : u < 1) (hmu : 0 < mu)
    (hx : mu ^ 2 ≤ x) (he : FP.RelativeError u (Real.sqrt x) s),
    (1 - u) * mu ≤ s ∧ 0 < s :=
  @NumericalAdapters.SquareRoot.normalization_denominator_of_sq

theorem normal_result_of_sq : ∀ {x s mu u minNormal : ℝ} (hu : u < 1) (hmu : 0 < mu)
    (hx : mu ^ 2 ≤ x) (he : FP.RelativeError u (Real.sqrt x) s)
    (hn : minNormal ≤ (1 - u) * mu),
    minNormal ≤ s :=
  @NumericalAdapters.SquareRoot.normal_result_of_sq

end FP.Adapters.SquareRoot

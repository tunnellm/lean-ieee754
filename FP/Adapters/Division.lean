import NumericalAdapters.Division
import FP.Adapters.Profiles

/-! Compatibility statements retain the FP predicates and definitions.
The proofs are supplied by backend-neutral transport rules. -/
noncomputable section
namespace FP.Adapters.Division
open NumericalAdapters
universe u v w

def exact (i : ℝ × ℝ) : ℝ := i.1 / i.2

def guard (site : ℝ → Prop) (i : ℝ × ℝ) : Prop := i.2 ≠ 0 ∧ site (exact i)

theorem relative_profile : ∀ {round : ℝ → ℝ} {site : ℝ → Prop} {u : ℝ}
    (h : RelativeProfile id round site (fun _ => u)),
    RelativeProfile exact (fun i => round (exact i)) (guard site) (fun _ => u) :=
  @NumericalAdapters.Division.relative_profile

theorem mixed_profile : ∀ {round : ℝ → ℝ} {site : ℝ → Prop} {u eta : ℝ}
    (h : MixedProfile id round site (fun _ => u) (fun _ => eta)),
    MixedProfile exact (fun i => round (exact i)) (guard site) (fun _ => u) (fun _ => eta) :=
  @NumericalAdapters.Division.mixed_profile

theorem model_div : ∀ {round : ℝ → ℝ} {site : ℝ → Prop} {u : ℝ}
    (h : RelativeProfile id round site (fun _ => u))
    {x y : ℝ} (hy : y ≠ 0) (hg : site (x / y)),
    ∃ delta, |delta| ≤ u ∧ round (x / y) = (x / y) * (1 + delta) :=
  @NumericalAdapters.Division.model_div

theorem execution_mixed : ∀ {α : Type*} {round : ℝ → ℝ} {site : ℝ → Prop}
    {execute : ℝ × ℝ → α} {decode : α → Option ℝ} {u eta : ℝ}
    (hr : OperationRealizesOn execute decode (fun i => round (exact i)) (guard site))
    (he : MixedProfile id round site (fun _ => u) (fun _ => eta))
    {i : ℝ × ℝ} (hg : guard site i),
    ∃ y, decode (execute i) = some y ∧ FP.MixedError u eta (i.1 / i.2) y :=
  @NumericalAdapters.Division.execution_mixed

theorem execution_relative : ∀ {α : Type*} {round : ℝ → ℝ} {site : ℝ → Prop}
    {execute : ℝ × ℝ → α} {decode : α → Option ℝ} {u : ℝ}
    (hr : OperationRealizesOn execute decode (fun i => round (exact i)) (guard site))
    (he : RelativeProfile id round site (fun _ => u)) {i : ℝ × ℝ} (hg : guard site i),
    ∃ y, decode (execute i) = some y ∧ FP.RelativeError u (i.1 / i.2) y :=
  @NumericalAdapters.Division.execution_relative

theorem denominator_lower : ∀ {y yh eps : ℝ} (h : |yh - y| ≤ eps),
    |y| - eps ≤ |yh| :=
  @NumericalAdapters.Division.denominator_lower

theorem quotient_transport : ∀ {x y xh yh epsx epsy mu : ℝ}
    (hy : y ≠ 0) (hmu : 0 < mu) (hden : mu ≤ |yh|)
    (hx : |xh - x| ≤ epsx) (hey : |yh - y| ≤ epsy),
    |xh / yh - x / y| ≤ (epsx * |y| + |x| * epsy) / (mu * |y|) :=
  @NumericalAdapters.Division.quotient_transport

theorem mixed_quotient_transport : ∀ {x y xh yh z epsx epsy mu u eta : ℝ}
    (hy : y ≠ 0) (hmu : 0 < mu) (hden : mu ≤ |yh|)
    (hx : |xh - x| ≤ epsx) (hey : |yh - y| ≤ epsy)
    (hr : FP.MixedError u eta (xh / yh) z),
    |z - x / y| ≤ u * |xh / yh| + eta +
      (epsx * |y| + |x| * epsy) / (mu * |y|) :=
  @NumericalAdapters.Division.mixed_quotient_transport

end FP.Adapters.Division

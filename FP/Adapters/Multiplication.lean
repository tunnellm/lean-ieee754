import FP.Adapters.Profiles

/-! One rounding of the exact product. The supplied rounding function fixes its
destination format and mode; its per-input guard is pulled back unchanged.
Relative and underflow-aware mixed profiles are separate inputs. -/
noncomputable section
namespace FP.Adapters.Multiplication
open NumericalAdapters

def exact (i : ℝ × ℝ) : ℝ := i.1 * i.2

theorem relative_profile {round : ℝ → ℝ} {guard : ℝ → Prop} {u : ℝ}
    (h : RelativeProfile id round guard (fun _ => u)) :
    RelativeProfile exact (fun i => round (exact i)) (fun i => guard (exact i)) (fun _ => u) :=
  h.comap exact

theorem mixed_profile {round : ℝ → ℝ} {guard : ℝ → Prop} {u eta : ℝ}
    (h : MixedProfile id round guard (fun _ => u) (fun _ => eta)) :
    MixedProfile exact (fun i => round (exact i)) (fun i => guard (exact i))
      (fun _ => u) (fun _ => eta) :=
  h.comap exact

theorem exact_profile {round : ℝ → ℝ} {guard : ℝ → Prop}
    (h : ExactProfile id round guard) :
    ExactProfile exact (fun i => round (exact i)) (fun i => guard (exact i)) :=
  h.comap exact

theorem model_mul {round : ℝ → ℝ} {guard : ℝ → Prop} {u : ℝ}
    (h : RelativeProfile id round guard (fun _ => u)) {x y : ℝ} (hg : guard (x * y)) :
    ∃ delta, |delta| ≤ u ∧ round (x * y) = (x * y) * (1 + delta) :=
  (relative_profile h).bound (x, y) hg

theorem execution_relative {α : Type*} {round : ℝ → ℝ} {guard : ℝ → Prop}
    {execute : ℝ × ℝ → α} {decode : α → Option ℝ} {u : ℝ}
    (hr : OperationRealizesOn execute decode (fun i => round (exact i))
      (fun i => guard (exact i)))
    (he : RelativeProfile id round guard (fun _ => u)) {i : ℝ × ℝ} (hg : guard (exact i)) :
    ∃ y, decode (execute i) = some y ∧ FP.RelativeError u (i.1 * i.2) y :=
  hr.transfer (relative_profile he) i hg

theorem execution_mixed {α : Type*} {round : ℝ → ℝ} {guard : ℝ → Prop}
    {execute : ℝ × ℝ → α} {decode : α → Option ℝ} {u eta : ℝ}
    (hr : OperationRealizesOn execute decode (fun i => round (exact i))
      (fun i => guard (exact i)))
    (he : MixedProfile id round guard (fun _ => u) (fun _ => eta))
    {i : ℝ × ℝ} (hg : guard (exact i)) :
    ∃ y, decode (execute i) = some y ∧ FP.MixedError u eta (i.1 * i.2) y :=
  hr.transfer (mixed_profile he) i hg

end FP.Adapters.Multiplication

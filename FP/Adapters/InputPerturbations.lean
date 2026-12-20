import FP.Adapters.Completion
import FP.Adapters.Addition
import FP.Adapters.Subtraction

/-! Two-input perturbations with their supplied combining operation. A relative
sum/difference contract supplies equal perturbations; an arbitrary two-input
contract is weaker and does not imply exact cancellation or Sterbenz. -/
noncomputable section
namespace FP.Adapters
open NumericalAdapters

def TwoInputWitness (combine : ℝ → ℝ → ℝ) (u x y computed alpha beta : ℝ) : Prop :=
  |alpha| ≤ u ∧ |beta| ≤ u ∧ computed = combine (x * (1 + alpha)) (y * (1 + beta))

namespace InputPerturbations
theorem add_of_relative {u x y computed : ℝ}
    (h : FP.RelativeError u (x + y) computed) :
    ∃ d, TwoInputWitness (fun a b => a + b) u x y computed d d := by
  obtain ⟨d, hd, he⟩ := h
  exact ⟨d, hd, hd, by rw [he]; ring⟩

theorem sub_of_relative {u x y computed : ℝ}
    (h : FP.RelativeError u (x - y) computed) :
    ∃ d, TwoInputWitness (fun a b => a - b) u x y computed d d := by
  obtain ⟨d, hd, he⟩ := h
  exact ⟨d, hd, hd, by rw [he]; ring⟩

theorem completed_add {rounded : ℝ × ℝ → ℝ} {guard : ℝ × ℝ → Prop} {u : ℝ}
    (h : RelativeProfile Addition.exact rounded guard (fun _ => u)) (hu : 0 ≤ u)
    (i : ℝ × ℝ) :
    ∃ d, TwoInputWitness (fun a b => a + b) u i.1 i.2
      (relativeCompletion Addition.exact rounded guard i) d d :=
  add_of_relative (relativeCompletion_error h (fun _ => hu) i)

theorem completed_sub {rounded : ℝ × ℝ → ℝ} {guard : ℝ × ℝ → Prop} {u : ℝ}
    (h : RelativeProfile Subtraction.exact rounded guard (fun _ => u)) (hu : 0 ≤ u)
    (i : ℝ × ℝ) :
    ∃ d, TwoInputWitness (fun a b => a - b) u i.1 i.2
      (relativeCompletion Subtraction.exact rounded guard i) d d :=
  sub_of_relative (relativeCompletion_error h (fun _ => hu) i)

theorem execution_add {α : Type*} {execute : ℝ × ℝ → α} {decode : α → Option ℝ}
    {model : ℝ × ℝ → ℝ} {guard : ℝ × ℝ → Prop} {u : ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : RelativeProfile Addition.exact model guard (fun _ => u))
    {i : ℝ × ℝ} (hg : guard i) :
    ∃ z d, decode (execute i) = some z ∧
      TwoInputWitness (fun a b => a + b) u i.1 i.2 z d d := by
  obtain ⟨d, h⟩ := add_of_relative (he.bound i hg)
  exact ⟨model i, d, hr.value i hg, h⟩

theorem execution_sub {α : Type*} {execute : ℝ × ℝ → α} {decode : α → Option ℝ}
    {model : ℝ × ℝ → ℝ} {guard : ℝ × ℝ → Prop} {u : ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : RelativeProfile Subtraction.exact model guard (fun _ => u))
    {i : ℝ × ℝ} (hg : guard i) :
    ∃ z d, decode (execute i) = some z ∧
      TwoInputWitness (fun a b => a - b) u i.1 i.2 z d d := by
  obtain ⟨d, h⟩ := sub_of_relative (he.bound i hg)
  exact ⟨model i, d, hr.value i hg, h⟩

end InputPerturbations
end FP.Adapters

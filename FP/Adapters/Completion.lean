import NumericalAdapters.Completion
import FP.Adapters.Profiles

/-! Compatibility definitions and statements for the neutral completion rules. -/
noncomputable section
namespace FP.Adapters
open NumericalAdapters
universe u

def relativeCompletion {ι : Type u} (spec rounded : ι → ℝ)
    (guard : ι → Prop) (i : ι) : ℝ := by
  classical
  exact if guard i then rounded i else spec i

theorem relativeCompletion_error : ∀ {ι : Type u} {spec rounded : ι → ℝ}
    {guard : ι → Prop} {budget : ι → ℝ}
    (h : RelativeProfile spec rounded guard budget)
    (hb : ∀ i, 0 ≤ budget i) (i : ι),
    FP.RelativeError (budget i) (spec i) (relativeCompletion spec rounded guard i) :=
  @NumericalAdapters.Completion.relativeCompletion_error

theorem relativeCompletion_agrees : ∀ {ι : Type u} {spec rounded : ι → ℝ}
    {guard : ι → Prop} {i : ι} (h : guard i ∨ rounded i = spec i),
    relativeCompletion spec rounded guard i = rounded i :=
  @NumericalAdapters.Completion.relativeCompletion_agrees

theorem OperationRealizesOn.relativeCompletion : ∀ {ι : Type u} {α : Type*}
    {execute : ι → α} {decode : α → Option ℝ} {spec rounded : ι → ℝ}
    {guard traceGuard : ι → Prop}
    (hreal : NumericalAdapters.OperationRealizesOn execute decode rounded traceGuard)
    (hc : ∀ i, traceGuard i → guard i ∨ rounded i = spec i),
    NumericalAdapters.OperationRealizesOn execute decode
      (relativeCompletion spec rounded guard) traceGuard :=
  @NumericalAdapters.Completion.OperationRealizesOn.relativeCompletion

def zeroLeftAddition (rounded : ℝ → ℝ → ℝ) (guard : ℝ → ℝ → Prop)
    (x y : ℝ) : ℝ := by
  classical
  exact if x = 0 then y else relativeCompletion
    (fun p : ℝ × ℝ => p.1 + p.2) (fun p => rounded p.1 p.2)
    (fun p => guard p.1 p.2) (x, y)

theorem zeroLeftAddition_zero : ∀ (rounded : ℝ → ℝ → ℝ)
    (guard : ℝ → ℝ → Prop) (y : ℝ),
    zeroLeftAddition rounded guard 0 y = y :=
  @NumericalAdapters.Completion.zeroLeftAddition_zero

theorem zeroLeftAddition_error : ∀ {rounded : ℝ → ℝ → ℝ}
    {guard : ℝ → ℝ → Prop} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ x y, guard x y → FP.RelativeError u (x + y) (rounded x y))
    (x y : ℝ),
    FP.RelativeError u (x + y) (zeroLeftAddition rounded guard x y) :=
  @NumericalAdapters.Completion.zeroLeftAddition_error

theorem zeroLeftAddition_agrees : ∀ {rounded : ℝ → ℝ → ℝ}
    {guard : ℝ → ℝ → Prop} {x y : ℝ}
    (hz : x = 0 → rounded x y = y)
    (h : guard x y ∨ rounded x y = x + y),
    zeroLeftAddition rounded guard x y = rounded x y :=
  @NumericalAdapters.Completion.zeroLeftAddition_agrees

end FP.Adapters

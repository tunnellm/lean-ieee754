import Mathlib.Data.Real.Basic

/-! Orthogonal guarded error and execution contracts for one specified operation.
Inputs may carry formats, modes, and representation witnesses. Per-input error
relations allow different precision and budgets at different rounding sites. -/
namespace NumericalAdapters
universe u v w

structure OperationErrorOn {ι : Type u} (spec model : ι → ℝ)
    (guard : ι → Prop) (error : ι → ℝ → ℝ → Prop) : Prop where
  bound : ∀ i, guard i → error i (spec i) (model i)

structure OperationRealizesOn {ι : Type u} {α : Type v}
    (execute : ι → α) (decode : α → Option ℝ)
    (model : ι → ℝ) (guard : ι → Prop) : Prop where
  value : ∀ i, guard i → decode (execute i) = some (model i)

theorem OperationErrorOn.weaken {ι : Type u} {spec model : ι → ℝ}
    {guard stronger : ι → Prop} {error weaker : ι → ℝ → ℝ → Prop}
    (h : OperationErrorOn spec model guard error)
    (hguard : ∀ i, stronger i → guard i)
    (herror : ∀ i x y, error i x y → weaker i x y) :
    OperationErrorOn spec model stronger weaker :=
  ⟨fun i hi => herror i _ _ (h.bound i (hguard i hi))⟩

theorem OperationRealizesOn.restrict {ι : Type u} {α : Type v}
    {execute : ι → α} {decode : α → Option ℝ} {model : ι → ℝ}
    {guard stronger : ι → Prop}
    (h : OperationRealizesOn execute decode model guard)
    (hguard : ∀ i, stronger i → guard i) :
    OperationRealizesOn execute decode model stronger :=
  ⟨fun i hi => h.value i (hguard i hi)⟩

theorem OperationRealizesOn.transfer {ι : Type u} {α : Type v}
    {execute : ι → α} {decode : α → Option ℝ} {spec model : ι → ℝ}
    {guard : ι → Prop} {error : ι → ℝ → ℝ → Prop}
    (hreal : OperationRealizesOn execute decode model guard)
    (herr : OperationErrorOn spec model guard error) (i : ι) (hi : guard i) :
    ∃ y, decode (execute i) = some y ∧ error i (spec i) y :=
  ⟨model i, hreal.value i hi, herr.bound i hi⟩


/-- Reuse a rounding law at an exact operation's argument map. All site guards
and per-site error parameters are pulled back by the same map. -/
theorem OperationErrorOn.comap {ι : Type u} {κ : Type v}
    {spec model : ι → ℝ} {guard : ι → Prop} {error : ι → ℝ → ℝ → Prop}
    (h : OperationErrorOn spec model guard error) (f : κ → ι) :
    OperationErrorOn (fun j => spec (f j)) (fun j => model (f j))
      (fun j => guard (f j)) (fun j => error (f j)) :=
  ⟨fun j hj => h.bound (f j) hj⟩

theorem OperationRealizesOn.comap {ι : Type u} {κ : Type v} {α : Type w}
    {execute : ι → α} {decode : α → Option ℝ} {model : ι → ℝ} {guard : ι → Prop}
    (h : OperationRealizesOn execute decode model guard) (f : κ → ι) :
    OperationRealizesOn (fun j => execute (f j)) decode (fun j => model (f j))
      (fun j => guard (f j)) :=
  ⟨fun j hj => h.value (f j) hj⟩

end NumericalAdapters

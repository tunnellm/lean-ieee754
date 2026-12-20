import NumericalAdapters.Schedule
import NumericalAdapters.Profiles

/-! Conditional elementary-function adapters. A proved selector or error
supplier is required; a deterministic approximation is not a correct-rounding
provider. Domain and finite-result guards refer to the actual stored inputs.
Product schedules and subsequent arithmetic remain supplied explicitly. -/
noncomputable section
namespace NumericalAdapters.Elementary
open Profiles Error

abbrev CorrectlyRoundedOn {ι α : Type*} (execute : ι → α)
    (decode : α → Option ℝ) (exact selected : ℝ → ℝ) (argument : ι → ℝ)
    (guard : ι → Prop) :=
  OperationRealizesOn execute decode (fun i => selected (exact (argument i))) guard

/-- Pull the rounding law back to the exact elementary output. Output range
and input domain are separate obligations. No success/finiteness is inferred. -/
theorem selected_error {ι α : Type*} {execute : ι → α} {decode : α → Option ℝ}
    {exact selected : ℝ → ℝ} {argument : ι → ℝ} {guard : ι → Prop}
    {roundGuard : ℝ → Prop} {error : ℝ → ℝ → ℝ → Prop}
    (hr : CorrectlyRoundedOn execute decode exact selected argument guard)
    (he : OperationErrorOn id selected roundGuard error)
    (hg : ∀ i, guard i → roundGuard (exact (argument i))) {i : ι} (hi : guard i) :
    ∃ y, decode (execute i) = some y ∧ error (exact (argument i)) (exact (argument i)) y :=
  hr.transfer ⟨fun i hi => he.bound _ (hg i hi)⟩ i hi

theorem selected_relative {ι α : Type*} {execute : ι → α} {decode : α → Option ℝ}
    {exact selected : ℝ → ℝ} {argument : ι → ℝ} {guard : ι → Prop}
    {roundGuard : ℝ → Prop} {u : ℝ → ℝ}
    (hr : CorrectlyRoundedOn execute decode exact selected argument guard)
    (he : RelativeProfile id selected roundGuard u)
    (hg : ∀ i, guard i → roundGuard (exact (argument i))) {i : ι} (hi : guard i) :
    ∃ y, decode (execute i) = some y ∧
      Error.RelativeError (u (exact (argument i))) (exact (argument i)) y :=
  selected_error hr he hg hi

theorem selected_mixed {ι α : Type*} {execute : ι → α} {decode : α → Option ℝ}
    {exact selected : ℝ → ℝ} {argument : ι → ℝ} {guard : ι → Prop}
    {roundGuard : ℝ → Prop} {u eta : ℝ → ℝ}
    (hr : CorrectlyRoundedOn execute decode exact selected argument guard)
    (he : MixedProfile id selected roundGuard u eta)
    (hg : ∀ i, guard i → roundGuard (exact (argument i))) {i : ι} (hi : guard i) :
    ∃ y, decode (execute i) = some y ∧
      Error.MixedError (u (exact (argument i))) (eta (exact (argument i))) (exact (argument i)) y :=
  selected_error hr he hg hi

/-- Accept an independently proved approximation budget without claiming
equality to any rounding selector. A mixed profile still retains its floor. -/
theorem provider_error {ι α : Type*} {execute : ι → α} {decode : α → Option ℝ}
    {exact model : ι → ℝ} {guard : ι → Prop} {error : ι → ℝ → ℝ → Prop}
    (hr : OperationRealizesOn execute decode model guard)
    (he : OperationErrorOn exact model guard error) {i : ι} (hi : guard i) :
    ∃ y, decode (execute i) = some y ∧ error i (exact i) y :=
  hr.transfer he i hi

structure ExpLogTrace (β γ δ : Type*) (n : ℕ) where
  expValues : Fin n → β
  productValue : γ
  result : δ

/-- Exp, the supplied product stage, then log. Each stage may use its own
carrier/format. An optional provider may use an Option carrier and bind. -/
def expLogTrace {α β γ δ : Type*} {n : ℕ}
    (exp : α → β) (product : (Fin n → β) → γ) (log : γ → δ)
    (x : Fin n → α) : ExpLogTrace β γ δ n :=
  let values := fun i => exp (x i)
  let p := product values
  ⟨values, p, log p⟩

theorem exp_log_transfer {α β γ δ : Type*} {n : ℕ}
    {input : α → ℝ → Prop} {exps : β → ℝ → Prop}
    {products : γ → ℝ → Prop} {results : δ → ℝ → Prop}
    {exp : α → β} {product : (Fin n → β) → γ} {log : γ → δ}
    {expModel : ℝ → ℝ} {productModel : (Fin n → ℝ) → ℝ} {logModel : ℝ → ℝ}
    {expGuard logGuard : ℝ → Prop} {productGuard : (Fin n → ℝ) → Prop}
    (he : Schedule.RefinesOn input exps exp expModel expGuard)
    (hp : Schedule.RefinesOn (fun a s => ∀ i, exps (a i) (s i))
      products product productModel productGuard)
    (hl : Schedule.RefinesOn products results log logModel logGuard)
    {x : Fin n → α} {v : Fin n → ℝ} (hx : ∀ i, input (x i) (v i))
    (hg : (∀ i, expGuard (v i)) ∧ productGuard (fun i => expModel (v i)) ∧
      logGuard (productModel (fun i => expModel (v i)))) :
    (∀ i, exps ((expLogTrace exp product log x).expValues i) (expModel (v i))) ∧
    products (expLogTrace exp product log x).productValue
      (productModel (fun i => expModel (v i))) ∧
    results (expLogTrace exp product log x).result
      (logModel (productModel (fun i => expModel (v i)))) := by
  have hv : ∀ i, exps (exp (x i)) (expModel (v i)) := fun i => he _ _ (hx i) (hg.1 i)
  have hprod := hp _ _ hv hg.2.1
  exact ⟨hv, hprod, hl _ _ hprod hg.2.2⟩

/-- Add subsequent arithmetic's explicit allowance to an ideal real formula
bound. Taking the allowance to zero requires an exactness proof. -/
theorem post_error {computed ideal target rounding approximation : ℝ}
    (hr : |computed - ideal| ≤ rounding) (ha : |ideal - target| ≤ approximation) :
    |computed - target| ≤ rounding + approximation := by
  calc
    |computed-target| = |(computed-ideal)+(ideal-target)| := by congr 1; ring
    _ ≤ |computed-ideal|+|ideal-target| := abs_add_le _ _
    _ ≤ rounding+approximation := add_le_add hr ha

end NumericalAdapters.Elementary

import NumericalAdapters.Operation

/-! Decoding projection and result/flag agreement are orthogonal. A value
projection may deliberately forget NaN payload/kind; matching finite values
does not establish matching exceptional outcomes or flags. -/
namespace NumericalAdapters
universe u v w z

structure DecodeProjection {α : Type u} {σ : Type v}
    (backend : α → Option ℝ) (source : σ → Option ℝ) (project : α → σ) : Prop where
  decoding : ∀ a, source (project a) = backend a

theorem DecodeProjection.compose {α : Type u} {β : Type v} {γ : Type w}
    {da : α → Option ℝ} {db : β → Option ℝ} {dc : γ → Option ℝ}
    {ab : α → β} {bc : β → γ}
    (h1 : DecodeProjection da db ab) (h2 : DecodeProjection db dc bc) :
    DecodeProjection da dc (bc ∘ ab) :=
  ⟨fun a => (h2.decoding (ab a)).trans (h1.decoding a)⟩

theorem DecodeProjection.realizes {ι : Type w} {α : Type u} {σ : Type v}
    {backend : α → Option ℝ} {source : σ → Option ℝ} {project : α → σ}
    (hp : DecodeProjection backend source project)
    {execute : ι → α} {model : ι → ℝ} {guard : ι → Prop}
    (hr : OperationRealizesOn (project ∘ execute) source model guard) :
    OperationRealizesOn execute backend model guard :=
  ⟨fun i hg => (hp.decoding (execute i)).symm.trans (hr.value i hg)⟩

/-- Each flag proposition must agree on the specified common domain.
This contract cannot be inferred from equality of projected values. -/
structure OutcomeAgreementOn {ι : Type w} {α : Type u} {σ : Type v}
    {V : Type z} {F : Type*}
    (backendValue : α → V) (sourceValue : σ → V)
    (backendFlag : α → F → Prop) (sourceFlag : σ → F → Prop)
    (execute : ι → α) (model : ι → σ) (guard : ι → Prop) : Prop where
  value : ∀ i, guard i → backendValue (execute i) = sourceValue (model i)
  flag : ∀ i, guard i → ∀ f, backendFlag (execute i) f ↔ sourceFlag (model i) f

theorem OutcomeAgreementOn.flags_equal {ι α σ V F : Type*}
    {bv : α → V} {sv : σ → V} {bf : α → F → Prop} {sf : σ → F → Prop}
    {execute : ι → α} {model : ι → σ} {guard : ι → Prop}
    (h : OutcomeAgreementOn bv sv bf sf execute model guard)
    {i : ι} (hg : guard i) : bf (execute i) = sf (model i) := by
  funext f
  exact propext (h.flag i hg f)

theorem OutcomeAgreementOn.value_property {ι α σ V F : Type*}
    {bv : α → V} {sv : σ → V} {bf : α → F → Prop} {sf : σ → F → Prop}
    {execute : ι → α} {model : ι → σ} {guard : ι → Prop}
    (h : OutcomeAgreementOn bv sv bf sf execute model guard)
    {i : ι} (hg : guard i) (P : V → Prop) (hp : P (sv (model i))) :
    P (bv (execute i)) := by
  rw [h.value i hg]
  exact hp

theorem OutcomeAgreementOn.no_flags {ι α σ V F : Type*}
    {bv : α → V} {sv : σ → V} {bf : α → F → Prop} {sf : σ → F → Prop}
    {execute : ι → α} {model : ι → σ} {guard : ι → Prop}
    (h : OutcomeAgreementOn bv sv bf sf execute model guard)
    {i : ι} (hg : guard i) (hn : ∀ f, ¬sf (model i) f) :
    ∀ f, ¬bf (execute i) f :=
  fun f hf => hn f ((h.flag i hg f).mp hf)

end NumericalAdapters

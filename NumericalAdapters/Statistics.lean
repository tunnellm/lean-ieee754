import NumericalAdapters.Profiles

/-! Deterministic samples for statistical adapters. Canonical normalized errors,
absolute residuals, finite decoding and moment bounds are separate from a
probability law's centering and cross-moment assumptions. -/
noncomputable section
namespace NumericalAdapters.Statistics
open Profiles Error

def residual (exact computed : ℝ) : ℝ := computed-exact
def normalized (exact computed : ℝ) : ℝ := residual exact computed / exact

/-- At exact zero the pure relative contract forces computed zero; the
canonical normalized witness is then zero rather than an arbitrary choice. -/
theorem normalized_relative {u exact computed : ℝ} (hu : 0 ≤ u)
    (h : Error.RelativeError u exact computed) :
    |normalized exact computed| ≤ u ∧
      computed = exact*(1+normalized exact computed) := by
  by_cases hz : exact = 0
  · subst exact
    obtain ⟨d, _, hc⟩ := h
    simp at hc
    simp [normalized, residual, hc, hu]
  · have hb := relative_abs_bound h
    constructor
    · rw [normalized, abs_div]
      exact (div_le_iff₀ (abs_pos.mpr hz)).mpr hb
    · dsimp [normalized, residual]
      field_simp
      ring

/-- Gradual-underflow normalization needs a nonzero denominator margin. -/
theorem normalized_mixed {u eta margin exact computed : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ eta) (hm : 0 < margin) (hx : margin ≤ |exact|)
    (h : Error.MixedError u eta exact computed) :
    |normalized exact computed| ≤ u+eta/margin ∧
      computed = exact*(1+normalized exact computed) :=
  normalized_relative (add_nonneg hu (div_nonneg he hm.le))
    (mixed_relative_of_separated hu he hm hx h)

theorem residual_mixed {u eta exact computed : ℝ}
    (h : Error.MixedError u eta exact computed) :
    |residual exact computed| ≤ u*|exact|+eta := h

/-- A probability provider supplies monotonicity and its expectation of a
constant. A deterministic bound supplies only the second-moment inequality. -/
theorem second_moment_of_bound {Ω : Type*}
    (expect : (Ω → ℝ) → ℝ)
    (hmono : ∀ f g, (∀ ω, f ω ≤ g ω) → expect f ≤ expect g)
    (hconst : ∀ c, expect (fun _ => c) = c)
    {error : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B) (he : ∀ ω, |error ω| ≤ B) :
    expect (fun ω => (error ω)^2) ≤ B^2 := by
  have h := hmono (fun ω => (error ω)^2) (fun _ => B^2)
    (fun ω => (sq_le_sq).mpr (by simpa only [abs_of_nonneg hB] using he ω))
  simpa only [hconst] using h

theorem absolute_mixed_bound {Ω : Type*} {exact computed : Ω → ℝ}
    {u eta M : ℝ} (hu : 0 ≤ u) (hx : ∀ ω, |exact ω| ≤ M)
    (he : ∀ ω, Error.MixedError u eta (exact ω) (computed ω)) :
    ∀ ω, |residual (exact ω) (computed ω)| ≤ u*M+eta :=
  fun ω => (he ω).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hx ω) hu) le_rfl)

/-- Realization uses all samples in the proposed experiment. A rejected/nonfinite
sample needs a different, explicitly conditioned experiment. -/
theorem relative_experiment {ι α : Type*} {execute : ι → α} {decode : α → Option ℝ}
    {exact model : ι → ℝ} {guard : ι → Prop} {u : ι → ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : RelativeProfile exact model guard u) (hu : ∀ i, 0 ≤ u i)
    (hg : ∀ i, guard i) :
    ∀ i, decode (execute i) = some (exact i*(1+normalized (exact i) (model i))) ∧
      |normalized (exact i) (model i)| ≤ u i := by
  intro i
  have h := normalized_relative (hu i) (he.bound i (hg i))
  exact ⟨by rw [← h.2]; exact hr.value i (hg i), h.1⟩

theorem mixed_absolute_experiment {ι α : Type*}
    {execute : ι → α} {decode : α → Option ℝ}
    {exact model : ι → ℝ} {guard : ι → Prop} {u eta : ι → ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : MixedProfile exact model guard u eta) (hg : ∀ i, guard i) :
    ∀ i, decode (execute i) = some (exact i+residual (exact i) (model i)) ∧
      |residual (exact i) (model i)| ≤ u i*|exact i|+eta i := by
  intro i
  exact ⟨by simpa [residual] using hr.value i (hg i), he.bound i (hg i)⟩

theorem mixed_normalized_experiment {ι α : Type*}
    {execute : ι → α} {decode : α → Option ℝ}
    {exact model : ι → ℝ} {guard : ι → Prop} {u eta margin : ι → ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : MixedProfile exact model guard u eta)
    (hu : ∀ i, 0 ≤ u i) (heta : ∀ i, 0 ≤ eta i)
    (hm : ∀ i, 0 < margin i) (hx : ∀ i, margin i ≤ |exact i|)
    (hg : ∀ i, guard i) :
    ∀ i, decode (execute i) = some (exact i*(1+normalized (exact i) (model i))) ∧
      |normalized (exact i) (model i)| ≤ u i+eta i/margin i := by
  intro i
  have h := normalized_mixed (hu i) (heta i) (hm i) (hx i) (he.bound i (hg i))
  exact ⟨by rw [← h.2]; exact hr.value i (hg i), h.1⟩

/-- Preserve failed decoding instead of totalizing it to a zero error. -/
def decodeError {α : Type*} (decode : α → Option ℝ) (exact : ℝ) (a : α) : Option ℝ :=
  (decode a).map (fun computed => residual exact computed)

theorem decode_error {α : Type*} {decode : α → Option ℝ}
    {a : α} {exact computed : ℝ} (h : decode a = some computed) :
    decodeError decode exact a = some (residual exact computed) := by
  simp [decodeError, h]

end NumericalAdapters.Statistics

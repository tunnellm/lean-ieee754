import NumericalAdapters.Profiles

/-! Quantitative profile strengthening preserves guards, schedules and residuals. -/
noncomputable section
namespace NumericalAdapters.Profiles
open NumericalAdapters.Error

/-- A larger positive valid separation margin improves the effective relative budget. -/
theorem separated_budget_antitone {u eta small large : ℝ}
    (he : 0 ≤ eta) (hs : 0 < small) (hsl : small ≤ large) :
    u + eta / large ≤ u + eta / small :=
  add_le_add le_rfl (div_le_div_of_nonneg_left he hs hsl)

theorem RelativeProfile.weaken_budget {ι : Type*}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget larger : ι → ℝ}
    (h : RelativeProfile spec model guard budget)
    (hb : ∀ i, guard i → budget i ≤ larger i) :
    RelativeProfile spec model guard larger :=
  ⟨fun i hi => relative_weaken (h.bound i hi) (hb i hi)⟩

theorem MixedProfile.weaken_budget {ι : Type*}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget larger floor allowance : ι → ℝ}
    (h : MixedProfile spec model guard budget floor)
    (hb : ∀ i, guard i → budget i ≤ larger i)
    (hf : ∀ i, guard i → floor i ≤ allowance i) :
    MixedProfile spec model guard larger allowance :=
  ⟨fun i hi => mixed_weaken (h.bound i hi) (hb i hi) (hf i hi)⟩

/-- A zero additive allowance recovers a pure relative profile, including at zero. -/
theorem MixedProfile.relative_of_zero_floor {ι : Type*}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget : ι → ℝ}
    (h : MixedProfile spec model guard budget (fun _ => 0))
    (hb : ∀ i, guard i → 0 ≤ budget i) :
    RelativeProfile spec model guard budget :=
  ⟨fun i hi => (mixedError_zero_iff (hb i hi)).mp (h.bound i hi)⟩

/-- Exact sites can include zero or representable subnormals; other sites retain
their independently supplied relative contract and guard. -/
theorem relative_profile_of_exact_or_guarded {ι : Type*}
    {spec model : ι → ℝ} {certified ordinary : ι → Prop} {budget : ι → ℝ}
    (hrelative : RelativeProfile spec model ordinary budget)
    (hb : ∀ i, certified i → 0 ≤ budget i)
    (hcases : ∀ i, certified i → ExactError (spec i) (model i) ∨ ordinary i) :
    RelativeProfile spec model certified budget := by
  constructor
  intro i hi
  rcases hcases i hi with he | ho
  · exact exact_relative (hb i hi) he
  · exact hrelative.bound i ho

theorem RelativeProfile.two_sided {ι : Type*}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget : ι → ℝ}
    (h : RelativeProfile spec model guard budget) (i : ι) (hi : guard i) :
    (1 - budget i) * |spec i| ≤ |model i| ∧
      |model i| ≤ (1 + budget i) * |spec i| :=
  relative_two_sided (h.bound i hi)

theorem MixedProfile.two_sided {ι : Type*}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget floor : ι → ℝ}
    (h : MixedProfile spec model guard budget floor) (i : ι) (hi : guard i) :
    (1 - budget i) * |spec i| - floor i ≤ |model i| ∧
      |model i| ≤ (1 + budget i) * |spec i| + floor i :=
  mixed_two_sided (h.bound i hi)

end NumericalAdapters.Profiles

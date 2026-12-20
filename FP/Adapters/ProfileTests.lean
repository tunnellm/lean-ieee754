import FP.Adapters.Profiles

namespace FP.Adapters.ProfileTests
open NumericalAdapters
universe u v

/-- A single execution theorem works with a separated mixed profile, site-dependent
budgets, and the enlarged relative budget; no operation proof is repeated. -/
theorem separated_execution {ι : Type u} {α : Type v}
    {execute : ι → α} {decode : α → Option ℝ} {spec model : ι → ℝ}
    {guard : ι → Prop} {budget floor mu : ι → ℝ}
    (hreal : OperationRealizesOn execute decode model guard)
    (herr : MixedProfile spec model guard budget floor)
    (hb : ∀ i, guard i → 0 ≤ budget i) (he : ∀ i, guard i → 0 ≤ floor i)
    (hm : ∀ i, guard i → 0 < mu i) (hs : ∀ i, guard i → mu i ≤ |spec i|)
    (i : ι) (hi : guard i) :
    ∃ y, decode (execute i) = some y ∧
      FP.RelativeError (budget i + floor i / mu i) (spec i) y :=
  hreal.transfer (herr.relative_of_separated hb he hm hs) i hi

/-- An additive floor alone cannot supply the original relative budget. -/
example : FP.MixedError 0 (1 / 2) 1 (3 / 2) ∧
    ¬ FP.RelativeError 0 1 (3 / 2) := by
  constructor
  · norm_num [FP.MixedError]
  · intro h
    have hb := relative_abs_bound h
    norm_num at hb

/-- A generic forward witness cannot preserve its nominal budget when inverted. -/
example : FP.RelativeError (1 / 2) 1 (1 / 2) ∧
    ¬ InverseRelativeError (1 / 2) 1 (1 / 2) := by
  constructor
  · exact ⟨-1 / 2, by norm_num, by norm_num⟩
  · intro h
    have hb := relative_abs_bound h
    norm_num at hb

/-- Exact, relative, and mixed views of the same supplied operation. -/
theorem exact_views {ι : Type u} {spec model : ι → ℝ} {guard : ι → Prop}
    {budget floor : ι → ℝ}
    (h : ExactProfile spec model guard)
    (hb : ∀ i, guard i → 0 ≤ budget i) (he : ∀ i, guard i → 0 ≤ floor i) :
    RelativeProfile spec model guard budget ∧ MixedProfile spec model guard budget floor :=
  ⟨h.relative hb, (h.relative hb).mixed he⟩

end FP.Adapters.ProfileTests

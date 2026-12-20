import NumericalAdapters.Profiles

noncomputable section
namespace NumericalAdapters.ProfileTests
open Error Profiles
universe u v

theorem separated_execution {ι : Type u} {α : Type v}
    {execute : ι → α} {decode : α → Option ℝ} {spec model : ι → ℝ}
    {guard : ι → Prop} {budget floor margin : ι → ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : MixedProfile spec model guard budget floor)
    (hb : ∀ i, guard i → 0 ≤ budget i) (hf : ∀ i, guard i → 0 ≤ floor i)
    (hm : ∀ i, guard i → 0 < margin i) (hs : ∀ i, guard i → margin i ≤ |spec i|)
    (i : ι) (hi : guard i) :
    ∃ r, decode (execute i)=some r ∧ RelativeError (budget i+floor i/margin i) (spec i) r :=
  hr.transfer (he.relative_of_separated hb hf hm hs) i hi

theorem exact_profile_conversions {ι : Type u}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget floor : ι → ℝ}
    (he : ExactProfile spec model guard)
    (hb : ∀ i, guard i → 0 ≤ budget i) (hf : ∀ i, guard i → 0 ≤ floor i) :
    RelativeProfile spec model guard budget ∧ MixedProfile spec model guard budget floor :=
  ⟨he.relative hb,(he.relative hb).mixed hf⟩

example : MixedError 0 (1/2) 1 (3/2) ∧ ¬RelativeError 0 1 (3/2) := by
  constructor
  · norm_num [MixedError]
  · intro h
    have hb := relative_abs_bound h
    norm_num at hb

end NumericalAdapters.ProfileTests

/-- info: 'NumericalAdapters.ProfileTests.separated_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileTests.separated_execution

/-- info: 'NumericalAdapters.ProfileTests.exact_profile_conversions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileTests.exact_profile_conversions

/-- info: 'NumericalAdapters.Error.relativeError_of_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Error.relativeError_of_abs

/-- info: 'NumericalAdapters.Error.mixedError_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Error.mixedError_decomposition

/-- info: 'NumericalAdapters.Error.recurrence_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Error.recurrence_bound

/-- info: 'NumericalAdapters.Profiles.mixed_relative_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Profiles.mixed_relative_of_separated

/-- info: 'NumericalAdapters.Profiles.relative_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Profiles.relative_inverse

/-- info: 'NumericalAdapters.Profiles.ExactProfile.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Profiles.ExactProfile.relative

/-- info: 'NumericalAdapters.Profiles.MixedProfile.relative_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Profiles.MixedProfile.relative_of_separated

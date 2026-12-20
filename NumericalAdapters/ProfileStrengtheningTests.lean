import NumericalAdapters.ProfileStrengthening
import Mathlib.Tactic

noncomputable section
namespace NumericalAdapters.ProfileStrengtheningTests
open Error Profiles

/-- One mixed supplier yields two valid relative budgets and their ordering. -/
theorem margin_continuum {u eta small large x y : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ eta) (hs : 0 < small)
    (hsl : small ≤ large) (hx : large ≤ |x|) (h : MixedError u eta x y) :
    RelativeError (u + eta / large) x y ∧
    RelativeError (u + eta / small) x y ∧
    u + eta / large ≤ u + eta / small := by
  have hl : 0 < large := hs.trans_le hsl
  have strong := mixed_relative_of_separated hu he hl hx h
  have order := separated_budget_antitone (u := u) he hs hsl
  exact ⟨strong, relative_weaken strong order, order⟩

theorem zero_floor_at_zero {u y : ℝ} (hu : 0 ≤ u) (h : MixedError u 0 0 y) :
    RelativeError u 0 y ∧ y = 0 := by
  have he := (mixedError_zero_iff hu).mp h
  obtain ⟨d, hd, hy⟩ := he
  exact ⟨⟨d, hd, hy⟩, by simpa using hy⟩

/-- Exactness is supplied by the backend, independently of any normality test. -/
theorem exact_dyadic_subnormal_branch
    (round : ℝ → ℝ) (exponent : ℕ) (minimum : ℝ)
    (hpos : 0 < (2 : ℝ) ^ (-(exponent : ℤ)))
    (hsub : (2 : ℝ) ^ (-(exponent : ℤ)) < minimum)
    (hexact : round ((2 : ℝ) ^ (-(exponent : ℤ))) =
      (2 : ℝ) ^ (-(exponent : ℤ))) :
    RelativeError 0 ((2 : ℝ) ^ (-(exponent : ℤ)))
      (round ((2 : ℝ) ^ (-(exponent : ℤ)))) ∧
    ¬ minimum ≤ |(2 : ℝ) ^ (-(exponent : ℤ))| :=
  ⟨exact_relative le_rfl hexact, by rw [abs_of_pos hpos]; exact not_le.mpr hsub⟩

/-- Binary32's minimum positive dyadic is below its normal threshold. -/
theorem binary32_exact_subnormal (round : ℝ → ℝ)
    (hexact : round ((2 : ℝ) ^ (-149 : ℤ)) = (2 : ℝ) ^ (-149 : ℤ)) :
    RelativeError 0 ((2 : ℝ) ^ (-149 : ℤ)) (round ((2 : ℝ) ^ (-149 : ℤ))) ∧
    ¬ (2 : ℝ) ^ (-126 : ℤ) ≤ |(2 : ℝ) ^ (-149 : ℤ)| :=
  exact_dyadic_subnormal_branch round 149 ((2 : ℝ) ^ (-126 : ℤ))
    (by positivity) (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)) hexact

theorem binary64_exact_subnormal (round : ℝ → ℝ)
    (hexact : round ((2 : ℝ) ^ (-1074 : ℤ)) = (2 : ℝ) ^ (-1074 : ℤ)) :
    RelativeError 0 ((2 : ℝ) ^ (-1074 : ℤ)) (round ((2 : ℝ) ^ (-1074 : ℤ))) ∧
    ¬ (2 : ℝ) ^ (-1022 : ℤ) ≤ |(2 : ℝ) ^ (-1074 : ℤ)| :=
  exact_dyadic_subnormal_branch round 1074 ((2 : ℝ) ^ (-1022 : ℤ))
    (by positivity) (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)) hexact

/-- At zero a nonzero residual still prevents a pure relative conclusion. -/
theorem residual_at_zero : MixedError 0 (1/2) 0 (1/2) ∧
    ¬ RelativeError 0 0 (1/2) := by
  constructor
  · norm_num [MixedError]
  · rintro ⟨d, hd, hy⟩
    norm_num at hy

theorem exact_or_normal_profile {spec model : ℝ → ℝ} {minimum u : ℝ}
    (hu : 0 ≤ u)
    (hn : RelativeProfile spec model (fun x => minimum ≤ |spec x|) (fun _ => u))
    (he : ∀ x, ExactError (spec x) (model x) ∨ minimum ≤ |spec x|) :
    RelativeProfile spec model (fun _ => True) (fun _ => u) :=
  relative_profile_of_exact_or_guarded hn (fun _ _ => hu) (fun x _ => he x)

end NumericalAdapters.ProfileStrengtheningTests

/-- info: 'NumericalAdapters.Profiles.separated_budget_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Profiles.separated_budget_antitone

/-- info: 'NumericalAdapters.Profiles.RelativeProfile.weaken_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Profiles.RelativeProfile.weaken_budget

/-- info: 'NumericalAdapters.Profiles.MixedProfile.weaken_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Profiles.MixedProfile.weaken_budget

/-- info: 'NumericalAdapters.Profiles.MixedProfile.relative_of_zero_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Profiles.MixedProfile.relative_of_zero_floor

/-- info: 'NumericalAdapters.Profiles.relative_profile_of_exact_or_guarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Profiles.relative_profile_of_exact_or_guarded

/-- info: 'NumericalAdapters.Profiles.RelativeProfile.two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Profiles.RelativeProfile.two_sided

/-- info: 'NumericalAdapters.Profiles.MixedProfile.two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Profiles.MixedProfile.two_sided

/-- info: 'NumericalAdapters.ProfileStrengtheningTests.margin_continuum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileStrengtheningTests.margin_continuum

/-- info: 'NumericalAdapters.ProfileStrengtheningTests.zero_floor_at_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileStrengtheningTests.zero_floor_at_zero

/-- info: 'NumericalAdapters.ProfileStrengtheningTests.exact_dyadic_subnormal_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileStrengtheningTests.exact_dyadic_subnormal_branch

/-- info: 'NumericalAdapters.ProfileStrengtheningTests.binary32_exact_subnormal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileStrengtheningTests.binary32_exact_subnormal

/-- info: 'NumericalAdapters.ProfileStrengtheningTests.binary64_exact_subnormal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileStrengtheningTests.binary64_exact_subnormal

/-- info: 'NumericalAdapters.ProfileStrengtheningTests.residual_at_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileStrengtheningTests.residual_at_zero

/-- info: 'NumericalAdapters.ProfileStrengtheningTests.exact_or_normal_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileStrengtheningTests.exact_or_normal_profile

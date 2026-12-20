import NumericalAdapters.Providers
import NumericalAdapters.ComputedError

/-! Necessary error budgets for a result decoded as zero. These lemmas apply
to any represented input and make no assumption about the sign bit of zero. -/
namespace NumericalAdapters
open Error Profiles

theorem Error.mixed_zero_iff {u eta x : ℝ} :
    MixedError u eta x 0 ↔ (1 - u) * |x| ≤ eta := by
  simp only [MixedError, zero_sub, abs_neg]
  constructor <;> intro h <;> linarith

theorem Error.not_relative_zero {u x : ℝ} (hu : u < 1) (hx : x ≠ 0) :
    ¬ RelativeError u x 0 :=
  fun h => ComputedError.computed_nonzero hu h hx rfl

namespace Providers.Binding
variable {A S F : Type*} {rep : S → A → Prop} {decode : F → Option ℝ}
  (p : Binding rep decode) {spec : A → ℝ} {s : S} {x : A} {u eta : A → ℝ}

/-- A mixed profile must budget at least this much absolute error at this site. -/
theorem floor_of_zero (law : MixedProfile spec p.model p.guard u eta)
    (hr : rep s x) (hg : p.guard x) (hz : decode (p.run s) = some 0) :
    (1 - u x) * |spec x| ≤ eta x := by
  have h := law.bound x hg
  rw [Option.some.inj ((p.realizes s x hr hg).symm.trans hz)] at h
  exact mixed_zero_iff.mp h

/-- A single zero result can refute a proposed relative profile on its guard. -/
theorem not_relative_of_zero (hr : rep s x) (hg : p.guard x)
    (hz : decode (p.run s) = some 0) (hx : spec x ≠ 0) (hu : u x < 1) :
    ¬ RelativeProfile spec p.model p.guard u := by
  intro law
  have h := law.bound x hg
  rw [Option.some.inj ((p.realizes s x hr hg).symm.trans hz)] at h
  exact not_relative_zero hu hx h

end Providers.Binding
end NumericalAdapters

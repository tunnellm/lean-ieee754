import NumericalAdapters.Operation
import NumericalAdapters.Error.Mixed

/-! Error profiles and proved implication rules. A mode and schedule are carried
by the supplied operation; changing a profile does not change its execution. -/
noncomputable section
namespace NumericalAdapters.Profiles
open NumericalAdapters.Error

/-- An error measured relative to the computed value. -/
def InverseRelativeError (u x y : ℝ) : Prop := RelativeError u y x

def ExactError (x y : ℝ) : Prop := y = x

theorem relative_abs_bound {u x y : ℝ} (h : RelativeError u x y) :
    |y - x| ≤ u * |x| := by
  obtain ⟨d, hd, hy⟩ := h
  rw [hy, show x * (1 + d) - x = x * d by ring, abs_mul]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hd (abs_nonneg x)

theorem relative_weaken {u v x y : ℝ} (h : RelativeError u x y) (huv : u ≤ v) :
    RelativeError v x y := by
  obtain ⟨d, hd, hy⟩ := h
  exact ⟨d, hd.trans huv, hy⟩

theorem mixed_weaken {u v eta theta x y : ℝ}
    (h : MixedError u eta x y) (huv : u ≤ v) (het : eta ≤ theta) :
    MixedError v theta x y :=
  h.trans (add_le_add (mul_le_mul_of_nonneg_right huv (abs_nonneg x)) het)

theorem exact_relative {u x y : ℝ} (hu : 0 ≤ u) (h : ExactError x y) :
    RelativeError u x y := by
  exact ⟨0, by simpa using hu, by simpa [ExactError] using h⟩

theorem relative_mixed {u eta x y : ℝ} (h : RelativeError u x y) (he : 0 ≤ eta) :
    MixedError u eta x y :=
  (relative_abs_bound h).trans (le_add_of_nonneg_right he)

theorem mixed_relative_of_separated {u eta mu x y : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ eta) (hmu : 0 < mu) (hx : mu ≤ |x|)
    (h : MixedError u eta x y) : RelativeError (u + eta / mu) x y := by
  have hf : eta ≤ eta / mu * |x| := by
    calc
      eta = eta / mu * mu := (div_mul_cancel₀ eta hmu.ne').symm
      _ ≤ eta / mu * |x| := mul_le_mul_of_nonneg_left hx (div_nonneg he hmu.le)
  apply relativeError_of_abs (add_nonneg hu (div_nonneg he hmu.le))
  unfold MixedError at h
  nlinarith

/-- Generic forward bounds require the changed inverse budget u/(1-u). -/
theorem relative_inverse {u x y : ℝ} (hu : 0 ≤ u) (hu1 : u < 1)
    (h : RelativeError u x y) : InverseRelativeError (u / (1 - u)) x y := by
  have hden : 0 < 1 - u := by linarith
  have hb := relative_abs_bound h
  have ht : |x| ≤ |y| + |y - x| := by
    have ht := abs_add_le (x - y) y
    rw [sub_add_cancel, add_comm, abs_sub_comm] at ht
    exact ht
  apply relativeError_of_abs (div_nonneg hu hden.le)
  rw [abs_sub_comm, div_mul_eq_mul_div, le_div_iff₀ hden]
  nlinarith

theorem relative_two_sided {u x y : ℝ} (h : RelativeError u x y) :
    (1 - u) * |x| ≤ |y| ∧ |y| ≤ (1 + u) * |x| := by
  have hb := relative_abs_bound h
  have hl : |x| ≤ |y| + |y - x| := by
    have ht := abs_add_le (x - y) y
    rw [sub_add_cancel, add_comm, abs_sub_comm] at ht
    exact ht
  have hh : |y| ≤ |x| + |y - x| := by
    simpa only [add_sub_cancel] using abs_add_le x (y - x)
  constructor <;> nlinarith

theorem mixed_two_sided {u eta x y : ℝ} (h : MixedError u eta x y) :
    (1 - u) * |x| - eta ≤ |y| ∧ |y| ≤ (1 + u) * |x| + eta := by
  have hl : |x| ≤ |y| + |y - x| := by
    have ht := abs_add_le (x - y) y
    rw [sub_add_cancel, add_comm, abs_sub_comm] at ht
    exact ht
  have hh : |y| ≤ |x| + |y - x| := by
    simpa only [add_sub_cancel] using abs_add_le x (y - x)
  unfold MixedError at h
  constructor <;> nlinarith

open NumericalAdapters
universe u
abbrev RelativeProfile {ι : Type u} (spec model : ι → ℝ) (guard : ι → Prop)
    (budget : ι → ℝ) :=
  OperationErrorOn spec model guard (fun i => RelativeError (budget i))
abbrev MixedProfile {ι : Type u} (spec model : ι → ℝ) (guard : ι → Prop)
    (budget floor : ι → ℝ) :=
  OperationErrorOn spec model guard (fun i => MixedError (budget i) (floor i))
abbrev ExactProfile {ι : Type u} (spec model : ι → ℝ) (guard : ι → Prop) :=
  OperationErrorOn spec model guard (fun _ => ExactError)
abbrev InverseProfile {ι : Type u} (spec model : ι → ℝ) (guard : ι → Prop)
    (budget : ι → ℝ) :=
  OperationErrorOn spec model guard (fun i => InverseRelativeError (budget i))
abbrev AbsoluteProfile {ι : Type u} (spec model : ι → ℝ) (guard : ι → Prop)
    (floor : ι → ℝ) := MixedProfile spec model guard (fun _ => 0) floor

theorem ExactProfile.relative {ι : Type u}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget : ι → ℝ}
    (h : ExactProfile spec model guard) (hb : ∀ i, guard i → 0 ≤ budget i) :
    RelativeProfile spec model guard budget :=
  ⟨fun i hi => exact_relative (hb i hi) (h.bound i hi)⟩

theorem RelativeProfile.mixed {ι : Type u}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget floor : ι → ℝ}
    (h : RelativeProfile spec model guard budget) (he : ∀ i, guard i → 0 ≤ floor i) :
    MixedProfile spec model guard budget floor :=
  ⟨fun i hi => relative_mixed (h.bound i hi) (he i hi)⟩

theorem MixedProfile.relative_of_separated {ι : Type u}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget floor mu : ι → ℝ}
    (h : MixedProfile spec model guard budget floor)
    (hb : ∀ i, guard i → 0 ≤ budget i) (he : ∀ i, guard i → 0 ≤ floor i)
    (hm : ∀ i, guard i → 0 < mu i) (hs : ∀ i, guard i → mu i ≤ |spec i|) :
    RelativeProfile spec model guard (fun i => budget i + floor i / mu i) :=
  ⟨fun i hi => mixed_relative_of_separated (hb i hi) (he i hi) (hm i hi)
    (hs i hi) (h.bound i hi)⟩

theorem RelativeProfile.inverse {ι : Type u}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget : ι → ℝ}
    (h : RelativeProfile spec model guard budget)
    (hb : ∀ i, guard i → 0 ≤ budget i) (hb1 : ∀ i, guard i → budget i < 1) :
    InverseProfile spec model guard (fun i => budget i / (1 - budget i)) :=
  ⟨fun i hi => relative_inverse (hb i hi) (hb1 i hi) (h.bound i hi)⟩

/-- A gamma consequence rechecks size at the enlarged effective budget. -/
theorem separated_growth_le_gamma {u eta mu : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ eta) (hmu : 0 < mu) (n : ℕ)
    (hsize : n * (u + eta / mu) < 1) :
    growth (u + eta / mu) n ≤ gamma (u + eta / mu) n :=
  growth_le_gamma (add_nonneg hu (div_nonneg he hmu.le)) n hsize

end NumericalAdapters.Profiles

import NumericalAdapters.Profiles
import FP.MixedError

/-! Compatibility names for the backend-neutral numerical-analysis API. -/
noncomputable section
namespace FP.Adapters
open NumericalAdapters
universe u

def InverseRelativeError (u x y : ℝ) : Prop := FP.RelativeError u y x
def ExactError (x y : ℝ) : Prop := y = x
theorem relative_abs_bound {u x y : ℝ} (h : FP.RelativeError u x y) :
    |y - x| ≤ u * |x| := NumericalAdapters.Profiles.relative_abs_bound h

theorem relative_weaken {u v x y : ℝ} (h : FP.RelativeError u x y) (huv : u ≤ v) :
    FP.RelativeError v x y := NumericalAdapters.Profiles.relative_weaken h huv

theorem mixed_weaken {u v eta theta x y : ℝ}
    (h : FP.MixedError u eta x y) (huv : u ≤ v) (het : eta ≤ theta) :
    FP.MixedError v theta x y := NumericalAdapters.Profiles.mixed_weaken h huv het

theorem exact_relative {u x y : ℝ} (hu : 0 ≤ u) (h : ExactError x y) :
    FP.RelativeError u x y := NumericalAdapters.Profiles.exact_relative hu h

theorem relative_mixed {u eta x y : ℝ} (h : FP.RelativeError u x y) (he : 0 ≤ eta) :
    FP.MixedError u eta x y := NumericalAdapters.Profiles.relative_mixed h he

theorem mixed_relative_of_separated {u eta mu x y : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ eta) (hmu : 0 < mu) (hx : mu ≤ |x|)
    (h : FP.MixedError u eta x y) : FP.RelativeError (u + eta / mu) x y := NumericalAdapters.Profiles.mixed_relative_of_separated hu he hmu hx h

theorem relative_inverse {u x y : ℝ} (hu : 0 ≤ u) (hu1 : u < 1)
    (h : FP.RelativeError u x y) : InverseRelativeError (u / (1 - u)) x y := NumericalAdapters.Profiles.relative_inverse hu hu1 h

theorem relative_two_sided {u x y : ℝ} (h : FP.RelativeError u x y) :
    (1 - u) * |x| ≤ |y| ∧ |y| ≤ (1 + u) * |x| := NumericalAdapters.Profiles.relative_two_sided h

theorem mixed_two_sided {u eta x y : ℝ} (h : FP.MixedError u eta x y) :
    (1 - u) * |x| - eta ≤ |y| ∧ |y| ≤ (1 + u) * |x| + eta := NumericalAdapters.Profiles.mixed_two_sided h

abbrev RelativeProfile {ι : Type u} (spec model : ι → ℝ) (guard : ι → Prop)
    (budget : ι → ℝ) :=
  OperationErrorOn spec model guard (fun i => FP.RelativeError (budget i))
abbrev MixedProfile {ι : Type u} (spec model : ι → ℝ) (guard : ι → Prop)
    (budget floor : ι → ℝ) :=
  OperationErrorOn spec model guard (fun i => FP.MixedError (budget i) (floor i))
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
    RelativeProfile spec model guard budget := NumericalAdapters.Profiles.ExactProfile.relative h hb

theorem RelativeProfile.mixed {ι : Type u}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget floor : ι → ℝ}
    (h : RelativeProfile spec model guard budget) (he : ∀ i, guard i → 0 ≤ floor i) :
    MixedProfile spec model guard budget floor := NumericalAdapters.Profiles.RelativeProfile.mixed h he

theorem MixedProfile.relative_of_separated {ι : Type u}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget floor mu : ι → ℝ}
    (h : MixedProfile spec model guard budget floor)
    (hb : ∀ i, guard i → 0 ≤ budget i) (he : ∀ i, guard i → 0 ≤ floor i)
    (hm : ∀ i, guard i → 0 < mu i) (hs : ∀ i, guard i → mu i ≤ |spec i|) :
    RelativeProfile spec model guard (fun i => budget i + floor i / mu i) := NumericalAdapters.Profiles.MixedProfile.relative_of_separated h hb he hm hs

theorem RelativeProfile.inverse {ι : Type u}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget : ι → ℝ}
    (h : RelativeProfile spec model guard budget)
    (hb : ∀ i, guard i → 0 ≤ budget i) (hb1 : ∀ i, guard i → budget i < 1) :
    InverseProfile spec model guard (fun i => budget i / (1 - budget i)) := NumericalAdapters.Profiles.RelativeProfile.inverse h hb hb1

theorem separated_growth_le_gamma {u eta mu : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ eta) (hmu : 0 < mu) (n : ℕ)
    (hsize : n * (u + eta / mu) < 1) :
    FP.growth (u + eta / mu) n ≤ FP.gamma (u + eta / mu) n := NumericalAdapters.Profiles.separated_growth_le_gamma hu he hmu n hsize


end FP.Adapters

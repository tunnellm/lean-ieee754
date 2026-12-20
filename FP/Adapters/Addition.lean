import FP.Adapters.Profiles
import NumericalAdapters.Nearest

/-! Same-format addition profiles assembled from nearest rounding, exact grid
closure, and normal-region bounds. Grid closure is a proved provider obligation,
not an implication from non-subnormal operands. -/
noncomputable section
namespace FP.Adapters
open NumericalAdapters
universe u

namespace RoundingProfiles
theorem exact_on_mem {ι : Type u} {S : ℝ → Prop}
    {spec model : ι → ℝ} {guard : ι → Prop}
    (hn : OperationErrorOn spec model guard (fun _ x y => Nearest S x y))
    (hm : ∀ i, guard i → S (spec i)) :
    ExactProfile spec model guard :=
  ⟨fun i hg => (hn.bound i hg).eq_self (hm i hg)⟩

/-- The small branch is exact; the remaining branch retains its own error budget. -/
theorem relative_of_small_grid {ι : Type u} {S : ℝ → Prop}
    {spec model : ι → ℝ} {guard : ι → Prop} {budget : ι → ℝ} (lower : ℝ)
    (hb : ∀ i, guard i → 0 ≤ budget i)
    (hn : OperationErrorOn spec model guard (fun _ x y => Nearest S x y))
    (hgrid : ∀ i, guard i → |spec i| < lower → S (spec i))
    (hrel : RelativeProfile spec model (fun i => guard i ∧ lower ≤ |spec i|) budget) :
    RelativeProfile spec model guard budget := by
  constructor
  intro i hg
  by_cases hs : |spec i| < lower
  · exact exact_relative (hb i hg) ((hn.bound i hg).eq_self (hgrid i hg hs))
  · exact hrel.bound i ⟨hg, le_of_not_gt hs⟩
end RoundingProfiles

namespace Addition
def exact (i : ℝ × ℝ) : ℝ := i.1 + i.2

theorem zero_left {S : ℝ → Prop} {add : ℝ → ℝ → ℝ} {guard : ℝ → ℝ → Prop}
    (hn : ∀ x y, guard x y → Nearest S (x + y) (add x y))
    {x : ℝ} (hx : S x) (hg : guard 0 x) : add 0 x = x := by
  simpa using (hn 0 x hg).eq_self (by simpa using hx)

theorem zero_right {S : ℝ → Prop} {add : ℝ → ℝ → ℝ} {guard : ℝ → ℝ → Prop}
    (hn : ∀ x y, guard x y → Nearest S (x + y) (add x y))
    {x : ℝ} (hx : S x) (hg : guard x 0) : add x 0 = x := by
  simpa using (hn x 0 hg).eq_self (by simpa using hx)

theorem relative_profile {S : ℝ → Prop} {add : ℝ → ℝ → ℝ}
    {guard : ℝ → ℝ → Prop} (lower u : ℝ) (hu : 0 ≤ u)
    (hn : ∀ x y, guard x y → Nearest S (x + y) (add x y))
    (hgrid : ∀ x y, guard x y → |x + y| < lower → S (x + y))
    (hrel : ∀ x y, guard x y → lower ≤ |x + y| →
      FP.RelativeError u (x + y) (add x y)) :
    RelativeProfile exact (fun i => add i.1 i.2) (fun i => guard i.1 i.2) (fun _ => u) :=
  RoundingProfiles.relative_of_small_grid lower (fun _ _ => hu)
    ⟨fun i hg => hn i.1 i.2 hg⟩
    (fun i hg hs => hgrid i.1 i.2 hg hs)
    ⟨fun i hi => hrel i.1 i.2 hi.1 hi.2⟩

theorem execution_relative {α : Type*} {add : ℝ → ℝ → ℝ}
    {execute : ℝ × ℝ → α} {decode : α → Option ℝ} {guard : ℝ × ℝ → Prop} {u : ℝ}
    (hr : OperationRealizesOn execute decode (fun i => add i.1 i.2) guard)
    (he : RelativeProfile exact (fun i => add i.1 i.2) guard (fun _ => u))
    {i : ℝ × ℝ} (hg : guard i) :
    ∃ y, decode (execute i) = some y ∧ FP.RelativeError u (i.1 + i.2) y :=
  hr.transfer he i hg

theorem execution_mixed {α : Type*} {add : ℝ → ℝ → ℝ}
    {execute : ℝ × ℝ → α} {decode : α → Option ℝ} {guard : ℝ × ℝ → Prop} {u eta : ℝ}
    (hr : OperationRealizesOn execute decode (fun i => add i.1 i.2) guard)
    (he : MixedProfile exact (fun i => add i.1 i.2) guard (fun _ => u) (fun _ => eta))
    {i : ℝ × ℝ} (hg : guard i) :
    ∃ y, decode (execute i) = some y ∧ FP.MixedError u eta (i.1 + i.2) y :=
  hr.transfer he i hg
end Addition
end FP.Adapters

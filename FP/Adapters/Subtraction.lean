import FP.Adapters.Addition

/-! Subtraction uses the same exact-small-grid rule as addition. Cancellation
and exact zero are separate sites; normal operands give no lower result bound. -/
noncomputable section
namespace FP.Adapters.Subtraction
open NumericalAdapters

def exact (i : ℝ × ℝ) : ℝ := i.1 - i.2

theorem relative_profile {S : ℝ → Prop} {sub : ℝ → ℝ → ℝ}
    {guard : ℝ → ℝ → Prop} (lower u : ℝ) (hu : 0 ≤ u)
    (hn : ∀ x y, guard x y → Nearest S (x - y) (sub x y))
    (hgrid : ∀ x y, guard x y → |x - y| < lower → S (x - y))
    (hrel : ∀ x y, guard x y → lower ≤ |x - y| →
      FP.RelativeError u (x - y) (sub x y)) :
    RelativeProfile exact (fun i => sub i.1 i.2) (fun i => guard i.1 i.2) (fun _ => u) :=
  RoundingProfiles.relative_of_small_grid lower (fun _ _ => hu)
    ⟨fun i hg => hn i.1 i.2 hg⟩
    (fun i hg hs => hgrid i.1 i.2 hg hs)
    ⟨fun i hi => hrel i.1 i.2 hi.1 hi.2⟩

theorem cancellation_zero {S : ℝ → Prop} {sub : ℝ → ℝ → ℝ}
    {guard : ℝ → ℝ → Prop} (hzero : S 0)
    (hn : ∀ x y, guard x y → Nearest S (x - y) (sub x y))
    {x : ℝ} (hg : guard x x) : sub x x = 0 := by
  simpa using (hn x x hg).eq_self (by simpa using hzero)

theorem execution_relative {α : Type*} {sub : ℝ → ℝ → ℝ}
    {execute : ℝ × ℝ → α} {decode : α → Option ℝ} {guard : ℝ × ℝ → Prop} {u : ℝ}
    (hr : OperationRealizesOn execute decode (fun i => sub i.1 i.2) guard)
    (he : RelativeProfile exact (fun i => sub i.1 i.2) guard (fun _ => u))
    {i : ℝ × ℝ} (hg : guard i) :
    ∃ y, decode (execute i) = some y ∧ FP.RelativeError u (i.1 - i.2) y :=
  hr.transfer he i hg

theorem execution_mixed {α : Type*} {sub : ℝ → ℝ → ℝ}
    {execute : ℝ × ℝ → α} {decode : α → Option ℝ} {guard : ℝ × ℝ → Prop} {u eta : ℝ}
    (hr : OperationRealizesOn execute decode (fun i => sub i.1 i.2) guard)
    (he : MixedProfile exact (fun i => sub i.1 i.2) guard (fun _ => u) (fun _ => eta))
    {i : ℝ × ℝ} (hg : guard i) :
    ∃ y, decode (execute i) = some y ∧ FP.MixedError u eta (i.1 - i.2) y :=
  hr.transfer he i hg

end FP.Adapters.Subtraction

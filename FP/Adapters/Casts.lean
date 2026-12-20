import NumericalAdapters.Casts
import FP.Adapters.Profiles

/-! Compatibility statements retain the FP predicates and definitions.
The proofs are supplied by backend-neutral transport rules. -/
noncomputable section
namespace FP.Adapters.Casts
open NumericalAdapters
universe u v w

export NumericalAdapters.Casts (RealizesOn)
namespace RealizesOn
export NumericalAdapters.Casts.RealizesOn (mk value)
end RealizesOn

theorem RealizesOn.compose : ∀ {α : Type u} {β : Type v} {γ : Type w}
    {da : α → Option ℝ} {db : β → Option ℝ} {dc : γ → Option ℝ}
    {ab : α → β} {bc : β → γ} {first second : ℝ → ℝ}
    {g1 g2 : ℝ → Prop}
    (h1 : RealizesOn da db ab first g1) (h2 : RealizesOn db dc bc second g2),
    RealizesOn da dc (bc ∘ ab) (second ∘ first) (fun x => g1 x ∧ g2 (first x)) :=
  @NumericalAdapters.Casts.RealizesOn.compose

theorem RealizesOn.exact : ∀ {α : Type u} {β : Type v}
    {da : α → Option ℝ} {db : β → Option ℝ} {cast : α → β}
    {model : ℝ → ℝ} {guard : ℝ → Prop}
    (hr : RealizesOn da db cast model guard) (he : ExactProfile id model guard),
    RealizesOn da db cast id guard :=
  @NumericalAdapters.Casts.RealizesOn.exact

theorem RealizesOn.relative : ∀ {α : Type u} {β : Type v}
    {da : α → Option ℝ} {db : β → Option ℝ} {cast : α → β}
    {model : ℝ → ℝ} {guard : ℝ → Prop} {budget : ℝ → ℝ}
    (hr : RealizesOn da db cast model guard) (he : RelativeProfile id model guard budget)
    {a : α} {x : ℝ} (ha : da a = some x) (hg : guard x),
    ∃ y, db (cast a) = some y ∧ FP.RelativeError (budget x) x y :=
  @NumericalAdapters.Casts.RealizesOn.relative

theorem RealizesOn.mixed : ∀ {α : Type u} {β : Type v}
    {da : α → Option ℝ} {db : β → Option ℝ} {cast : α → β}
    {model : ℝ → ℝ} {guard : ℝ → Prop} {budget floor : ℝ → ℝ}
    (hr : RealizesOn da db cast model guard) (he : MixedProfile id model guard budget floor)
    {a : α} {x : ℝ} (ha : da a = some x) (hg : guard x),
    ∃ y, db (cast a) = some y ∧ FP.MixedError (budget x) (floor x) x y :=
  @NumericalAdapters.Casts.RealizesOn.mixed

theorem mixed_compose : ∀ {x mid result u1 e1 u2 e2 : ℝ}
    (hu2 : 0 ≤ u2) (h1 : FP.MixedError u1 e1 x mid)
    (h2 : FP.MixedError u2 e2 mid result),
    FP.MixedError (u1 + u2 + u1 * u2) ((1 + u2) * e1 + e2) x result :=
  @NumericalAdapters.Casts.mixed_compose

theorem relative_compose : ∀ {x mid result u1 u2 : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (h1 : FP.RelativeError u1 x mid) (h2 : FP.RelativeError u2 mid result),
    FP.RelativeError (u1 + u2 + u1 * u2) x result :=
  @NumericalAdapters.Casts.relative_compose

theorem mixed_profile_compose : ∀ {first second : ℝ → ℝ} {g1 g2 : ℝ → Prop}
    {u1 e1 u2 e2 : ℝ} (hu2 : 0 ≤ u2)
    (h1 : MixedProfile id first g1 (fun _ => u1) (fun _ => e1))
    (h2 : MixedProfile id second g2 (fun _ => u2) (fun _ => e2)),
    MixedProfile id (second ∘ first) (fun x => g1 x ∧ g2 (first x))
      (fun _ => u1 + u2 + u1 * u2) (fun _ => (1 + u2) * e1 + e2) :=
  @NumericalAdapters.Casts.mixed_profile_compose

end FP.Adapters.Casts

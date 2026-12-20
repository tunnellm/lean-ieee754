import NumericalAdapters.Providers
import NumericalAdapters.Profiles
import Mathlib.Analysis.Real.Sqrt

/-! Typed finite cast refinement. Each cast fixes its source/destination
decoders, mode, range guard and rounding map. Composition visits both sites;
exact widening and rounded narrowing are different contracts. -/
noncomputable section
namespace NumericalAdapters.Casts
open NumericalAdapters Error Profiles
universe u v w

structure RealizesOn {α : Type u} {β : Type v}
    (source : α → Option ℝ) (destination : β → Option ℝ)
    (cast : α → β) (model : ℝ → ℝ) (guard : ℝ → Prop) : Prop where
  value : ∀ a x, source a = some x → guard x → destination (cast a) = some (model x)

/-- A typed provider can be used directly with the cast transport rules. -/
theorem ofProvider {A B : Type*} {da : A → Option ℝ} {db : B → Option ℝ}
    (p : Providers.Cast da db) : RealizesOn da db p.run p.model p.guard :=
  ⟨p.realizes⟩

theorem RealizesOn.compose {α : Type u} {β : Type v} {γ : Type w}
    {da : α → Option ℝ} {db : β → Option ℝ} {dc : γ → Option ℝ}
    {ab : α → β} {bc : β → γ} {first second : ℝ → ℝ}
    {g1 g2 : ℝ → Prop}
    (h1 : RealizesOn da db ab first g1) (h2 : RealizesOn db dc bc second g2) :
    RealizesOn da dc (bc ∘ ab) (second ∘ first) (fun x => g1 x ∧ g2 (first x)) :=
  ⟨fun a x ha hg => h2.value (ab a) (first x) (h1.value a x ha hg.1) hg.2⟩

theorem RealizesOn.exact {α : Type u} {β : Type v}
    {da : α → Option ℝ} {db : β → Option ℝ} {cast : α → β}
    {model : ℝ → ℝ} {guard : ℝ → Prop}
    (hr : RealizesOn da db cast model guard) (he : ExactProfile id model guard) :
    RealizesOn da db cast id guard := by
  constructor
  intro a x ha hx
  rw [hr.value a x ha hx, he.bound x hx]

theorem RealizesOn.relative {α : Type u} {β : Type v}
    {da : α → Option ℝ} {db : β → Option ℝ} {cast : α → β}
    {model : ℝ → ℝ} {guard : ℝ → Prop} {budget : ℝ → ℝ}
    (hr : RealizesOn da db cast model guard) (he : RelativeProfile id model guard budget)
    {a : α} {x : ℝ} (ha : da a = some x) (hg : guard x) :
    ∃ y, db (cast a) = some y ∧ Error.RelativeError (budget x) x y :=
  ⟨model x, hr.value a x ha hg, he.bound x hg⟩

theorem RealizesOn.mixed {α : Type u} {β : Type v}
    {da : α → Option ℝ} {db : β → Option ℝ} {cast : α → β}
    {model : ℝ → ℝ} {guard : ℝ → Prop} {budget floor : ℝ → ℝ}
    (hr : RealizesOn da db cast model guard) (he : MixedProfile id model guard budget floor)
    {a : α} {x : ℝ} (ha : da a = some x) (hg : guard x) :
    ∃ y, db (cast a) = some y ∧ Error.MixedError (budget x) (floor x) x y :=
  ⟨model x, hr.value a x ha hg, he.bound x hg⟩

theorem mixed_compose {x mid result u1 e1 u2 e2 : ℝ}
    (hu2 : 0 ≤ u2) (h1 : Error.MixedError u1 e1 x mid)
    (h2 : Error.MixedError u2 e2 mid result) :
    Error.MixedError (u1 + u2 + u1 * u2) ((1 + u2) * e1 + e2) x result := by
  have hm := (mixed_two_sided h1).2
  have ht : |result - x| ≤ |result - mid| + |mid - x| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (result - mid) (mid - x)
  have hp := mul_le_mul_of_nonneg_left hm hu2
  unfold Error.MixedError at h1 h2 ⊢
  nlinarith

/-- Finish any computed high-precision stage with a guarded conversion.
The second site consumes the computed value, including the first stage's error. -/
theorem RealizesOn.finish {A B : Type*} {da : A → Option ℝ} {db : B → Option ℝ}
    {run : A → B} {model : ℝ → ℝ} {guard : ℝ → Prop}
    (hr : RealizesOn da db run model guard)
    {u e v f x y : ℝ} (hv : 0 ≤ v)
    (law : MixedProfile id model guard (fun _ => v) (fun _ => f))
    {a : A} (ha : da a = some y) (hg : guard y) (h : MixedError u e x y) :
    ∃ z, db (run a) = some z ∧ MixedError (u + v + u*v) ((1+v)*e+f) x z := by
  obtain ⟨z,hz,he⟩ := hr.mixed law ha hg
  exact ⟨z,hz,mixed_compose hv h he⟩

theorem relative_compose {x mid result u1 u2 : ℝ}
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (h1 : Error.RelativeError u1 x mid) (h2 : Error.RelativeError u2 mid result) :
    Error.RelativeError (u1 + u2 + u1 * u2) x result := by
  apply Error.relativeError_of_abs (add_nonneg (add_nonneg hu1 hu2) (mul_nonneg hu1 hu2))
  have h := mixed_compose hu2 (relative_mixed h1 (le_refl 0))
    (relative_mixed h2 (le_refl 0))
  simpa [Error.MixedError] using h

theorem mixed_profile_compose {first second : ℝ → ℝ} {g1 g2 : ℝ → Prop}
    {u1 e1 u2 e2 : ℝ} (hu2 : 0 ≤ u2)
    (h1 : MixedProfile id first g1 (fun _ => u1) (fun _ => e1))
    (h2 : MixedProfile id second g2 (fun _ => u2) (fun _ => e2)) :
    MixedProfile id (second ∘ first) (fun x => g1 x ∧ g2 (first x))
      (fun _ => u1 + u2 + u1 * u2) (fun _ => (1 + u2) * e1 + e2) :=
  ⟨fun x hx => mixed_compose hu2 (h1.bound x hx.1) (h2.bound _ hx.2)⟩

end NumericalAdapters.Casts

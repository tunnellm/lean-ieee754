import NumericalAdapters.Profiles
import Mathlib.Analysis.Real.Sqrt

/-! Nonnegative square-root input, rounding-input range, exact zero, and a
positive normalization denominator are independent contracts. -/
noncomputable section
namespace NumericalAdapters.SquareRoot
open NumericalAdapters Error Profiles

def guard (site : ℝ → Prop) (x : ℝ) : Prop := 0 ≤ x ∧ site (Real.sqrt x)

theorem relative_profile {round : ℝ → ℝ} {site : ℝ → Prop} {u : ℝ}
    (h : RelativeProfile id round site (fun _ => u)) :
    RelativeProfile Real.sqrt (fun x => round (Real.sqrt x)) (guard site) (fun _ => u) :=
  (h.comap Real.sqrt).weaken (fun _ hi => hi.2) (fun _ _ _ he => he)

theorem mixed_profile {round : ℝ → ℝ} {site : ℝ → Prop} {u eta : ℝ}
    (h : MixedProfile id round site (fun _ => u) (fun _ => eta)) :
    MixedProfile Real.sqrt (fun x => round (Real.sqrt x)) (guard site)
      (fun _ => u) (fun _ => eta) :=
  (h.comap Real.sqrt).weaken (fun _ hi => hi.2) (fun _ _ _ he => he)

theorem exact_zero {round : ℝ → ℝ} (hzero : round 0 = 0) :
    round (Real.sqrt 0) = 0 := by simpa using hzero

theorem model_sqrt {round : ℝ → ℝ} {site : ℝ → Prop} {u : ℝ}
    (h : RelativeProfile id round site (fun _ => u)) {x : ℝ}
    (hx : 0 ≤ x) (hg : site (Real.sqrt x)) :
    ∃ delta, |delta| ≤ u ∧ round (Real.sqrt x) = Real.sqrt x * (1 + delta) :=
  (relative_profile h).bound x ⟨hx, hg⟩

theorem execution_relative {α : Type*} {round : ℝ → ℝ} {site : ℝ → Prop}
    {execute : ℝ → α} {decode : α → Option ℝ} {u : ℝ}
    (hr : OperationRealizesOn execute decode (fun x => round (Real.sqrt x)) (guard site))
    (he : RelativeProfile id round site (fun _ => u)) {x : ℝ} (hg : guard site x) :
    ∃ y, decode (execute x) = some y ∧ Error.RelativeError u (Real.sqrt x) y :=
  hr.transfer (relative_profile he) x hg

theorem execution_mixed {α : Type*} {round : ℝ → ℝ} {site : ℝ → Prop}
    {execute : ℝ → α} {decode : α → Option ℝ} {u eta : ℝ}
    (hr : OperationRealizesOn execute decode (fun x => round (Real.sqrt x)) (guard site))
    (he : MixedProfile id round site (fun _ => u) (fun _ => eta))
    {x : ℝ} (hg : guard site x) :
    ∃ y, decode (execute x) = some y ∧ Error.MixedError u eta (Real.sqrt x) y :=
  hr.transfer (mixed_profile he) x hg

/-- A positive lower bound on the exact square root and u<1 supplies a strictly
positive rounded denominator. Exact zero remains a separate branch. -/
theorem normalization_denominator {x s mu u : ℝ} (hu : u < 1) (hmu : 0 < mu)
    (hx : mu ≤ Real.sqrt x) (he : Error.RelativeError u (Real.sqrt x) s) :
    (1 - u) * mu ≤ s ∧ 0 < s := by
  obtain ⟨d, hd, rfl⟩ := he
  have hdl : -u ≤ d := (abs_le.mp hd).1
  have hs : 0 < Real.sqrt x := lt_of_lt_of_le hmu hx
  have hlow : (1 - u) * mu ≤ Real.sqrt x * (1 + d) := by
    calc
      _ ≤ (1 - u) * Real.sqrt x :=
        mul_le_mul_of_nonneg_left hx (by linarith)
      _ = Real.sqrt x * (1 - u) := mul_comm _ _
      _ ≤ Real.sqrt x * (1 + d) :=
        mul_le_mul_of_nonneg_left (by linarith) hs.le
  exact ⟨hlow, lt_of_lt_of_le (mul_pos (by linarith) hmu) hlow⟩

theorem normalization_denominator_of_sq {x s mu u : ℝ} (hu : u < 1) (hmu : 0 < mu)
    (hx : mu ^ 2 ≤ x) (he : Error.RelativeError u (Real.sqrt x) s) :
    (1 - u) * mu ≤ s ∧ 0 < s :=
  normalization_denominator hu hmu (Real.le_sqrt_of_sq_le hx) he

/-- Normality of the rounded result still needs an explicit threshold comparison. -/
theorem normal_result_of_sq {x s mu u minNormal : ℝ} (hu : u < 1) (hmu : 0 < mu)
    (hx : mu ^ 2 ≤ x) (he : Error.RelativeError u (Real.sqrt x) s)
    (hn : minNormal ≤ (1 - u) * mu) : minNormal ≤ s :=
  hn.trans (normalization_denominator_of_sq hu hmu hx he).1

end NumericalAdapters.SquareRoot

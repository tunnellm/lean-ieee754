import NumericalAdapters.Profiles
import Mathlib.Analysis.Real.Sqrt

/-! One rounding of a quotient. A nonzero stored denominator, exact-quotient
range, and denominator separation for perturbation transport are distinct. -/
noncomputable section
namespace NumericalAdapters.Division
open NumericalAdapters Error Profiles

def exact (i : ℝ × ℝ) : ℝ := i.1 / i.2
def guard (site : ℝ → Prop) (i : ℝ × ℝ) : Prop := i.2 ≠ 0 ∧ site (exact i)

theorem relative_profile {round : ℝ → ℝ} {site : ℝ → Prop} {u : ℝ}
    (h : RelativeProfile id round site (fun _ => u)) :
    RelativeProfile exact (fun i => round (exact i)) (guard site) (fun _ => u) :=
  (h.comap exact).weaken (fun _ hi => hi.2) (fun _ _ _ he => he)

theorem mixed_profile {round : ℝ → ℝ} {site : ℝ → Prop} {u eta : ℝ}
    (h : MixedProfile id round site (fun _ => u) (fun _ => eta)) :
    MixedProfile exact (fun i => round (exact i)) (guard site) (fun _ => u) (fun _ => eta) :=
  (h.comap exact).weaken (fun _ hi => hi.2) (fun _ _ _ he => he)

theorem model_div {round : ℝ → ℝ} {site : ℝ → Prop} {u : ℝ}
    (h : RelativeProfile id round site (fun _ => u))
    {x y : ℝ} (hy : y ≠ 0) (hg : site (x / y)) :
    ∃ delta, |delta| ≤ u ∧ round (x / y) = (x / y) * (1 + delta) :=
  (relative_profile h).bound (x, y) ⟨hy, hg⟩

theorem execution_mixed {α : Type*} {round : ℝ → ℝ} {site : ℝ → Prop}
    {execute : ℝ × ℝ → α} {decode : α → Option ℝ} {u eta : ℝ}
    (hr : OperationRealizesOn execute decode (fun i => round (exact i)) (guard site))
    (he : MixedProfile id round site (fun _ => u) (fun _ => eta))
    {i : ℝ × ℝ} (hg : guard site i) :
    ∃ y, decode (execute i) = some y ∧ Error.MixedError u eta (i.1 / i.2) y :=
  hr.transfer (mixed_profile he) i hg

theorem execution_relative {α : Type*} {round : ℝ → ℝ} {site : ℝ → Prop}
    {execute : ℝ × ℝ → α} {decode : α → Option ℝ} {u : ℝ}
    (hr : OperationRealizesOn execute decode (fun i => round (exact i)) (guard site))
    (he : RelativeProfile id round site (fun _ => u)) {i : ℝ × ℝ} (hg : guard site i) :
    ∃ y, decode (execute i) = some y ∧ Error.RelativeError u (i.1 / i.2) y :=
  hr.transfer (relative_profile he) i hg

/-- A quantitative perturbation hypothesis supplies the denominator's lower bound. -/
theorem denominator_lower {y yh eps : ℝ} (h : |yh - y| ≤ eps) :
    |y| - eps ≤ |yh| := by
  have ht : |y| ≤ |yh| + |yh - y| := by
    calc
      |y| = |yh + (y - yh)| := by congr 1; ring
      _ ≤ |yh| + |y - yh| := abs_add_le _ _
      _ = |yh| + |yh - y| := by rw [abs_sub_comm]
  linarith

/-- The lower bound on the perturbed denominator cannot be inferred from finiteness. -/
theorem quotient_transport {x y xh yh epsx epsy mu : ℝ}
    (hy : y ≠ 0) (hmu : 0 < mu) (hden : mu ≤ |yh|)
    (hx : |xh - x| ≤ epsx) (hey : |yh - y| ≤ epsy) :
    |xh / yh - x / y| ≤ (epsx * |y| + |x| * epsy) / (mu * |y|) := by
  have habsy : 0 < |y| := abs_pos.mpr hy
  have habsyh : 0 < |yh| := lt_of_lt_of_le hmu hden
  have hyh : yh ≠ 0 := abs_pos.mp habsyh
  have hex : 0 ≤ epsx := (abs_nonneg _).trans hx
  have hey0 : 0 ≤ epsy := (abs_nonneg _).trans hey
  have hid : xh / yh - x / y = ((xh - x) * y + x * (y - yh)) / (yh * y) := by
    field_simp
    ring
  have hnum : |(xh - x) * y + x * (y - yh)| ≤ epsx * |y| + |x| * epsy := by
    calc
      _ ≤ |xh - x| * |y| + |x| * |y - yh| := by
        simpa only [abs_mul] using abs_add_le ((xh - x) * y) (x * (y - yh))
      _ ≤ epsx * |y| + |x| * epsy := by
        exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg y))
          (mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hey) (abs_nonneg x))
  rw [hid, abs_div, abs_mul]
  calc
    _ ≤ (epsx * |y| + |x| * epsy) / (|yh| * |y|) :=
      div_le_div_of_nonneg_right hnum (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ (epsx * |y| + |x| * epsy) / (mu * |y|) :=
      div_le_div_of_nonneg_left
        (add_nonneg (mul_nonneg hex (abs_nonneg y)) (mul_nonneg (abs_nonneg x) hey0))
        (mul_pos hmu habsy) (mul_le_mul_of_nonneg_right hden (abs_nonneg y))

theorem mixed_quotient_transport {x y xh yh z epsx epsy mu u eta : ℝ}
    (hy : y ≠ 0) (hmu : 0 < mu) (hden : mu ≤ |yh|)
    (hx : |xh - x| ≤ epsx) (hey : |yh - y| ≤ epsy)
    (hr : Error.MixedError u eta (xh / yh) z) :
    |z - x / y| ≤ u * |xh / yh| + eta +
      (epsx * |y| + |x| * epsy) / (mu * |y|) := by
  calc
    _ ≤ |z - xh / yh| + |xh / yh - x / y| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (z - xh / yh) (xh / yh - x / y)
    _ ≤ _ := add_le_add hr (quotient_transport hy hmu hden hx hey)

end NumericalAdapters.Division

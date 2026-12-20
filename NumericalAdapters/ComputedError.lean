import NumericalAdapters.Profiles
import Mathlib.Analysis.Real.Sqrt

/-! Computed-denominator estimates and inverse-factor witnesses. A generic
forward budget u becomes u/(1-u); nominal u needs a separate sharp supplier.
The ratio is interpreted only with a nonzero computed denominator. -/
noncomputable section
namespace NumericalAdapters.ComputedError
open NumericalAdapters Error Profiles

def ratio (exact computed : ℝ) : ℝ := |computed - exact| / |computed|

theorem ratio_of_inverse {u exact computed : ℝ}
    (h : InverseRelativeError u exact computed) (hc : computed ≠ 0) :
    ratio exact computed ≤ u := by
  have hb := relative_abs_bound h
  rw [ratio, div_le_iff₀ (abs_pos.mpr hc)]
  simpa [abs_sub_comm] using hb

theorem inverse_of_ratio {u exact computed : ℝ} (hu : 0 ≤ u) (hc : computed ≠ 0)
    (h : ratio exact computed ≤ u) : InverseRelativeError u exact computed := by
  apply Error.relativeError_of_abs hu
  rw [ratio, div_le_iff₀ (abs_pos.mpr hc)] at h
  simpa [abs_sub_comm] using h

theorem factor_of_inverse {u exact computed : ℝ}
    (h : InverseRelativeError u exact computed) (he : exact ≠ 0) :
    ∃ delta, |delta| ≤ u ∧ 1 + delta ≠ 0 ∧ computed = exact / (1 + delta) := by
  obtain ⟨d, hd, hx⟩ := h
  have hn : 1 + d ≠ 0 := by
    intro hzero
    apply he
    rw [hx, hzero, mul_zero]
  exact ⟨d, hd, hn, (eq_div_iff hn).mpr hx.symm⟩

theorem computed_nonzero {u exact computed : ℝ} (hu : u < 1)
    (h : Error.RelativeError u exact computed) (he : exact ≠ 0) : computed ≠ 0 := by
  obtain ⟨d, hd, rfl⟩ := h
  have hp : 0 < 1 + d := by
    have hl := (abs_le.mp hd).1
    linarith
  exact mul_ne_zero he hp.ne'

theorem forward_to_ratio {u exact computed : ℝ} (hu : 0 ≤ u) (hu1 : u < 1)
    (h : Error.RelativeError u exact computed) (he : exact ≠ 0) :
    computed ≠ 0 ∧ ratio exact computed ≤ u / (1 - u) :=
  ⟨computed_nonzero hu1 h he, ratio_of_inverse (relative_inverse hu hu1 h)
    (computed_nonzero hu1 h he)⟩

theorem execution_from_forward {ι α : Type*} {execute : ι → α}
    {decode : α → Option ℝ} {spec model : ι → ℝ} {guard : ι → Prop} {u : ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : RelativeProfile spec model guard (fun _ => u)) (hu : 0 ≤ u) (hu1 : u < 1)
    {i : ι} (hg : guard i) (hx : spec i ≠ 0) :
    ∃ y, decode (execute i) = some y ∧ y ≠ 0 ∧ ratio (spec i) y ≤ u / (1 - u) ∧
      InverseRelativeError (u / (1 - u)) (spec i) y := by
  have hs := he.bound i hg
  have hf := forward_to_ratio hu hu1 hs hx
  exact ⟨model i, hr.value i hg, hf.1, hf.2, relative_inverse hu hu1 hs⟩

/-- A sharp inverse profile can retain its nominal budget without conversion. -/
theorem execution_from_inverse {ι α : Type*} {execute : ι → α}
    {decode : α → Option ℝ} {spec model : ι → ℝ} {guard : ι → Prop} {u : ℝ}
    (hr : OperationRealizesOn execute decode model guard)
    (he : InverseProfile spec model guard (fun _ => u))
    {i : ι} (hg : guard i) (hc : model i ≠ 0) :
    ∃ y, decode (execute i) = some y ∧ y ≠ 0 ∧ ratio (spec i) y ≤ u ∧
      InverseRelativeError u (spec i) y :=
  ⟨model i, hr.value i hg, hc, ratio_of_inverse (he.bound i hg) hc, he.bound i hg⟩

theorem exact_zero_inverse {u : ℝ} (hu : 0 ≤ u) : InverseRelativeError u 0 0 :=
  exact_relative hu rfl

end NumericalAdapters.ComputedError

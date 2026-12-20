import NumericalAdapters.Profiles

/-! Exact-input, stored-value, no-flush and flag conditions are independent. -/
noncomputable section
namespace NumericalAdapters.Normality
open NumericalAdapters.Profiles

/-- A condition on an exact input to rounding, including exact cancellation. -/
def RoundingInput (minimum threshold x : ℝ) : Prop :=
  x = 0 ∨ minimum ≤ |x| ∧ |x| < threshold

/-- A condition on a finite decoded stored value. No flag assertion is included. -/
def NormalStorage {α : Type*} (minimum : ℝ) (decode : α → Option ℝ) (a : α) : Prop :=
  ∃ y, decode a = some y ∧ (y = 0 ∨ minimum ≤ |y|)

/-- This stronger property excludes a nonzero exact input being rounded to zero. -/
def NoNonzeroFlush (exact stored : ℝ) : Prop := exact ≠ 0 → stored ≠ 0

/-- Generic relative profiles need a lower-margin condition to prove storage
normality. An operation-specific stronger theorem may require less. -/
theorem storage_of_relative_margin {α : Type*} {minimum u x y : ℝ}
    {decode : α → Option ℝ} {a : α}
    (hd : decode a = some y) (he : Error.RelativeError u x y)
    (hm : minimum ≤ (1 - u) * |x|) : NormalStorage minimum decode a :=
  ⟨y, hd, Or.inr (hm.trans (relative_two_sided he).1)⟩

theorem no_flush_of_relative {u x y : ℝ} (hu : u < 1)
    (he : Error.RelativeError u x y) : NoNonzeroFlush x y := by
  intro hx hy
  have hm := (relative_two_sided he).1
  rw [hy, abs_zero] at hm
  have hpos : 0 < (1 - u) * |x| := mul_pos (by linarith) (abs_pos.mpr hx)
  exact (not_le_of_gt hpos) hm

/-- Tininess refers to the backend's declared policy (for IEEE after-rounding
tininess, an unbounded-exponent precision round), not stored-value classification. -/
structure UnderflowOn {ι : Type*} (spec model : ι → ℝ)
    (guard overflow tiny : ι → Prop) (flag : ι → Bool) : Prop where
  raises : ∀ i, guard i → (flag i = true ↔ ¬overflow i ∧ model i ≠ spec i ∧ tiny i)

def checkNoUnderflow (overflow tiny inexact : Bool) : Bool :=
  !(!overflow && inexact && tiny)

theorem UnderflowOn.of_exact {ι : Type*} {spec model : ι → ℝ}
    {guard overflow tiny : ι → Prop} {flag : ι → Bool}
    (h : UnderflowOn spec model guard overflow tiny flag)
    {i : ι} (hg : guard i) (he : model i = spec i) : flag i = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  exact ((h.raises i hg).mp hf).2.1 he

theorem UnderflowOn.of_not_tiny {ι : Type*} {spec model : ι → ℝ}
    {guard overflow tiny : ι → Prop} {flag : ι → Bool}
    (h : UnderflowOn spec model guard overflow tiny flag)
    {i : ι} (hg : guard i) (ht : ¬tiny i) : flag i = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  exact ht ((h.raises i hg).mp hf).2.2

theorem UnderflowOn.checked {ι : Type*} {spec model : ι → ℝ}
    {guard overflow tiny : ι → Prop} {flag : ι → Bool}
    (h : UnderflowOn spec model guard overflow tiny flag)
    {i : ι} (hg : guard i) (o t e : Bool)
    (ho : overflow i ↔ o = true) (ht : tiny i ↔ t = true)
    (he : model i ≠ spec i ↔ e = true)
    (hc : checkNoUnderflow o t e = true) : flag i = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  obtain ⟨hn, hi, hti⟩ := (h.raises i hg).mp hf
  have ho' : o = false := Bool.eq_false_iff.mpr (fun h => hn (ho.mpr h))
  have he' := he.mp hi
  have ht' := ht.mp hti
  simp [checkNoUnderflow, ho', he', ht'] at hc

end NumericalAdapters.Normality

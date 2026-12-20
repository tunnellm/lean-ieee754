import NumericalAdapters.ScalarProfiles
import NumericalAdapters.LowerRange

/-! One separately rounded multiply-then-add kernel, instantiated with exact,
relative and mixed profiles. The original forward-error proof is reused; the
magnitude enclosure keeps each underflow allowance. No FMA substitution. -/
noncomputable section
namespace NumericalAdapters.ProfileKernel
open Profiles Error Normality LowerRange

def lower (u etaAdd etaMul x y z : ℝ) : ℝ :=
  (1 - u)^2 * |x * y| - (1 - u) * |z| - (1 - u) * etaMul - etaAdd
def upper (u etaAdd etaMul x y z : ℝ) : ℝ :=
  (1 + u)^2 * |x * y| + (1 + u) * |z| + (1 + u) * etaMul + etaAdd
def errorBound (u etaAdd etaMul x y z : ℝ) : ℝ :=
  (1 + u) * (u * |x * y| + etaMul) + u * |x * y + z| + etaAdd

theorem magnitude_bounds {u etaAdd etaMul x y z p r : ℝ} (hu : 0 ≤ u) (hu1 : u < 1)
    (hm : Error.MixedError u etaMul (x * y) p) (ha : Error.MixedError u etaAdd (p + z) r) :
    lower u etaAdd etaMul x y z ≤ |r| ∧ |r| ≤ upper u etaAdd etaMul x y z := by
  have hminus : 0 ≤ 1 - u := by linarith
  have hplus : 0 ≤ 1 + u := by linarith
  have hp := mixed_two_sided hm
  have hr := mixed_two_sided ha
  have hlo : |p| - |z| ≤ |p + z| := by
    have ht := abs_add_le (p + z) (-z)
    have he : p + z + -z = p := by ring
    rw [he, abs_neg] at ht
    linarith
  have hhi := abs_add_le p z
  have hl1 := mul_le_mul_of_nonneg_left hp.1 hminus
  have hl2 := mul_le_mul_of_nonneg_left hlo hminus
  have hh1 := mul_le_mul_of_nonneg_left hp.2 hplus
  have hh2 := mul_le_mul_of_nonneg_left hhi hplus
  constructor <;> simp only [lower, upper] <;> nlinarith

theorem mixed_kernel {α : Type*} {exec : ScalarExecution α} {model : ScalarModel}
    {guards : ScalarGuards} {u etaAdd etaMul : ℝ}
    (he : MixedContracts model guards u etaAdd u etaMul) (hr : RealizesOn exec model guards)
    (hu : 0 ≤ u) (hu1 : u < 1)
    {a b c : α} {x y z : ℝ} (ha : exec.decode a = some x)
    (hb : exec.decode b = some y) (hc : exec.decode c = some z)
    (hm : guards.mul x y) (hs : guards.add (model.mul x y) z) :
    ∃ r, exec.decode (exec.mulAdd a b c) = some r ∧
      |r - (x * y + z)| ≤ errorBound u etaAdd etaMul x y z ∧
      lower u etaAdd etaMul x y z ≤ |r| ∧ |r| ≤ upper u etaAdd etaMul x y z := by
  obtain ⟨r, hd, herr⟩ := MixedContracts.mulAdd_bound he hr hu ha hb hc hm hs
  have heq : r = model.mulAdd x y z := Option.some.inj (hd.symm.trans (hr.mulAdd ha hb hc hm hs))
  have hadd : Error.MixedError u etaAdd (model.mul x y + z) r := by
    rw [heq]
    exact he.add _ _ hs
  have hbounds := magnitude_bounds hu hu1 (he.mul x y hm) hadd
  exact ⟨r, hd, herr, hbounds⟩

theorem relative_kernel {α : Type*} {exec : ScalarExecution α} {model : ScalarModel}
    {guards : ScalarGuards} {u : ℝ}
    (he : RelativeContracts model guards u u) (hr : RealizesOn exec model guards)
    (hu : 0 ≤ u) (hu1 : u < 1)
    {a b c : α} {x y z : ℝ} (ha : exec.decode a = some x)
    (hb : exec.decode b = some y) (hc : exec.decode c = some z)
    (hm : guards.mul x y) (hs : guards.add (model.mul x y) z) :
    ∃ r, exec.decode (exec.mulAdd a b c) = some r ∧
      |r - (x * y + z)| ≤ errorBound u 0 0 x y z ∧
      lower u 0 0 x y z ≤ |r| ∧ |r| ≤ upper u 0 0 x y z := by
  have hmix : MixedContracts model guards u 0 u 0 :=
    ⟨fun x y h => relative_mixed (he.add x y h) le_rfl,
      fun x y h => relative_mixed (he.mul x y h) le_rfl⟩
  exact mixed_kernel hmix hr hu hu1 ha hb hc hm hs

theorem exact_kernel {α : Type*} {exec : ScalarExecution α} {model : ScalarModel}
    {guards : ScalarGuards}
    (he : ErrorOn model guards ExactError ExactError) (hr : RealizesOn exec model guards)
    {a b c : α} {x y z : ℝ} (ha : exec.decode a = some x)
    (hb : exec.decode b = some y) (hc : exec.decode c = some z)
    (hm : guards.mul x y) (hs : guards.add (model.mul x y) z) :
    exec.decode (exec.mulAdd a b c) = some (x * y + z) := by
  have hmix : MixedContracts model guards 0 0 0 0 :=
    ⟨fun x y h => relative_mixed (exact_relative le_rfl (he.add x y h)) le_rfl,
      fun x y h => relative_mixed (exact_relative le_rfl (he.mul x y h)) le_rfl⟩
  obtain ⟨r, hd, herr, _⟩ := mixed_kernel hmix hr le_rfl (by norm_num) ha hb hc hm hs
  have hz : r - (x * y + z) = 0 := abs_nonpos_iff.mp (by simpa [errorBound] using herr)
  have heq := sub_eq_zero.mp hz
  simpa only [heq] using hd

/-- One visited product guard follows from an input storage invariant and a
nonshrinking multiplier. This says nothing about cancellation in the later add. -/
theorem product_input_guard {α : Type*} {decode : α → Option ℝ} {a : α}
    {minimum threshold x y : ℝ}
    (hn : NormalStorage minimum decode a) (hd : decode a = some x)
    (hy : 1 ≤ |y|) (hu : |x * y| < threshold) :
    RoundingInput minimum threshold (x * y) := by
  obtain ⟨v, hv, hs⟩ := hn
  have hvx : v = x := Option.some.inj (hv.symm.trans hd)
  subst v
  rcases hs with hz | hm
  · exact Or.inl (by simp [hz])
  · exact Or.inr ⟨by simpa using product_lower (show (0 : ℝ) ≤ 1 by norm_num) hm hy, hu⟩

end NumericalAdapters.ProfileKernel

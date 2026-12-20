import NumericalAdapters.NormalityCore
import NumericalAdapters.Fold

/-! Sufficient lower bounds with cancellation hypotheses and rounded feedback.
The bounds are composable mathematical facts; finite execution, upper range,
rounding mode and each destination's minimum remain separate site obligations. -/
namespace NumericalAdapters.LowerRange
open NumericalAdapters.Profiles Normality

theorem same_sign_add {x y : ℝ} (h : 0 ≤ x * y) : |x + y| = |x| + |y| := by
  rcases mul_nonneg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · simp [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
  · simp [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy), add_comm]

theorem sum_lower {x y mx my : ℝ} (h : 0 ≤ x * y)
    (hx : mx ≤ |x|) (hy : my ≤ |y|) : mx + my ≤ |x + y| := by
  rw [same_sign_add h]
  exact add_le_add hx hy

theorem separated_sub_lower {x y gap : ℝ}
    (h : gap + y ≤ x ∨ gap + x ≤ y) : gap ≤ |x - y| := by
  rcases h with h | h
  · linarith [le_abs_self (x - y)]
  · linarith [neg_le_abs (x - y)]

theorem product_lower {x y mx my : ℝ} (hmy : 0 ≤ my)
    (hx : mx ≤ |x|) (hy : my ≤ |y|) : mx * my ≤ |x * y| := by
  rw [abs_mul]
  exact mul_le_mul hx hy hmy (abs_nonneg x)

theorem quotient_lower {x y numerator denominator : ℝ}
    (hx : numerator ≤ |x|) (hy : |y| ≤ denominator)
    (hne : y ≠ 0) : numerator / denominator ≤ |x / y| := by
  rw [abs_div]
  exact div_le_div₀ (abs_nonneg x) hx (abs_pos.mpr hne) hy

theorem sqrt_lower {x minimum : ℝ} (hm : 0 ≤ minimum)
    (hx : minimum ^ 2 ≤ x) : minimum ≤ Real.sqrt x := by
  have hn : 0 ≤ x := (sq_nonneg minimum).trans hx
  exact (Real.le_sqrt hm hn).mpr hx

theorem scaling_lower {x minimum : ℝ} (hx : minimum ≤ |x|) (k : ℤ) :
    minimum * (2 : ℝ) ^ k ≤ |x * (2 : ℝ) ^ k| := by
  rw [abs_mul, abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)]
  exact mul_le_mul_of_nonneg_right hx (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)

/-- A cast or any other site can use its own u and additive floor. -/
theorem rounded_lower_mixed {u eta x y minimum : ℝ} (hu : u ≤ 1)
    (hx : minimum ≤ |x|) (he : Error.MixedError u eta x y) :
    (1 - u) * minimum - eta ≤ |y| := by
  have hm := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1 - u by linarith)
  have hl := (mixed_two_sided he).1
  linarith

theorem rounded_lower_relative {u x y minimum : ℝ} (hu : u ≤ 1)
    (hx : minimum ≤ |x|) (he : Error.RelativeError u x y) :
    (1 - u) * minimum ≤ |y| := by
  exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ 1 - u by linarith)).trans
    (relative_two_sided he).1

theorem exact_cast_lower {x y minimum : ℝ}
    (hx : minimum ≤ |x|) (he : ExactError x y) : minimum ≤ |y| := by
  rw [he]
  exact hx

/-- Exact zero is a separate branch; the nonzero branch pays the underflow
floor and needs enough margin for the declared storage minimum. -/
theorem normal_storage_of_lower {α : Type*} {decode : α → Option ℝ} {a : α}
    {x y minimum inputMinimum u eta : ℝ}
    (hd : decode a = some y) (hu : u ≤ 1) (he : Error.MixedError u eta x y)
    (hz : x = 0 → y = 0) (hl : x ≠ 0 → inputMinimum ≤ |x|)
    (hm : minimum ≤ (1 - u) * inputMinimum - eta) :
    NormalStorage minimum decode a := by
  by_cases hx : x = 0
  · exact ⟨y, hd, Or.inl (hz hx)⟩
  · exact ⟨y, hd, Or.inr (hm.trans (rounded_lower_mixed hu (hl hx) he))⟩

/-- Positive output margin additionally excludes nonzero-to-zero rounding.
This does not assert anything about the independent exception flags. -/
theorem no_flush_of_positive_lower {x y minimum u eta : ℝ}
    (hu : u ≤ 1) (he : Error.MixedError u eta x y) (hl : minimum ≤ |x|)
    (hm : 0 < (1 - u) * minimum - eta) : NoNonzeroFlush x y := by
  intro _ hy
  have hp := hm.trans_le (rounded_lower_mixed hu hl he)
  simp [hy] at hp

/-- Reuse initialization/preservation for the actual rounded executor. The
invariant supplies exact-input lower bounds and per-site destination margins;
normal stored values are proved from them, not assumed at the next site. -/
theorem fold_storage_of_invariant {α β : Type*}
    {decode : α → Option ℝ} {execute : α → β → α}
    {spec model lower budget floor : α → β → ℝ} {minimum : β → ℝ}
    {guard : α → β → Prop} {P : ℕ → α → Prop} {input : β → Prop}
    (preserve : ∀ n a b, input b → P n a →
      guard a b ∧ P (n + 1) (execute a b))
    (decoded : ∀ n a b, input b → P n a → guard a b →
      decode (execute a b) = some (model a b))
    (errors : ∀ n a b, input b → P n a → guard a b →
      Error.MixedError (budget a b) (floor a b) (spec a b) (model a b))
    (small : ∀ n a b, input b → P n a → guard a b → budget a b ≤ 1)
    (zero : ∀ n a b, input b → P n a → guard a b → spec a b = 0 → model a b = 0)
    (separated : ∀ n a b, input b → P n a → guard a b →
      spec a b ≠ 0 → lower a b ≤ |spec a b|)
    (margin : ∀ n a b, input b → P n a → guard a b →
      minimum b ≤ (1 - budget a b) * lower a b - floor a b)
    {bs : List β} (hb : ∀ b ∈ bs, input b) {n : ℕ} {a : α} {initialMinimum : ℝ}
    (hi : P n a) (hn : NormalStorage initialMinimum decode a) :
    NormalStorage initialMinimum decode a ∧
      FoldGuards execute (fun a b => guard a b ∧ NormalStorage (minimum b) decode (execute a b)) a bs ∧
      P (n + bs.length) (bs.foldl execute a) := by
  refine ⟨hn, ?_⟩
  apply foldGuards_of_invariant (P := P) (input := input) (hinputs := hb) (hinit := hi)
  intro n a b hb hp
  obtain ⟨hg, hnext⟩ := preserve n a b hb hp
  exact ⟨⟨hg, normal_storage_of_lower (decoded n a b hb hp hg)
    (small n a b hb hp hg) (errors n a b hb hp hg)
    (zero n a b hb hp hg) (separated n a b hb hp hg) (margin n a b hb hp hg)⟩,
    hnext⟩

end NumericalAdapters.LowerRange

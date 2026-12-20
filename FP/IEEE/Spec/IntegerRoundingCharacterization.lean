import FP.IEEE.Spec.RealRounding

/-! Nearest integer rounding and its two midpoint policies. -/
namespace FP.IEEE.Spec
noncomputable section

theorem roundInteger_away_midpoint (k : ℤ) :
    roundInteger .nearestAway ((k : ℝ) + 1 / 2) = if k < 0 then k else k + 1 := by
  have hf : ⌊(k : ℝ) + 1 / 2⌋ = k := Int.floor_eq_iff.mpr (by constructor <;> linarith)
  have hx : (k : ℝ) + 1 / 2 < 0 ↔ k < 0 := by
    rw [← Int.floor_lt_zero, hf]
  unfold roundInteger
  rw [hf]
  dsimp only
  rw [show (k : ℝ) + 1 / 2 - k = 1 / 2 by ring]
  simp only [lt_self_iff_false, if_false, hx]

/-- Both nearest modes minimize distance over all integers. -/
theorem roundInteger_nearest (mode : RoundingMode)
    (hm : mode = .nearestEven ∨ mode = .nearestAway) (x : ℝ) (k : ℤ) :
    |(roundInteger mode x : ℝ) - x| ≤ |(k : ℝ) - x| := by
  by_cases hk : roundInteger mode x = k
  · rw [hk]
  have hi : (1 : ℤ) ≤ |roundInteger mode x - k| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hk)
    omega
  have hr : (1 : ℝ) ≤ |(roundInteger mode x : ℝ) - k| := by exact_mod_cast hi
  have ht := abs_add_le ((roundInteger mode x : ℝ) - x) (x - k)
  rw [sub_add_sub_cancel, abs_sub_comm x] at ht
  linarith [roundInteger_nearest_error mode hm x]

private theorem nearest_tie_adjacent (mode : RoundingMode)
    (hm : mode = .nearestEven ∨ mode = .nearestAway) (x : ℝ) (k : ℤ)
    (hk : k ≠ roundInteger mode x) (hd : |(roundInteger mode x : ℝ) - x| = |(k : ℝ) - x|) :
    let r := roundInteger mode x
    (k = r + 1 ∧ x = (r : ℝ) + 1 / 2) ∨ (r = k + 1 ∧ x = (k : ℝ) + 1 / 2) := by
  have he := roundInteger_nearest_error mode hm x
  dsimp only
  generalize roundInteger mode x = r at *
  have ht := abs_add_le ((r : ℝ) - x) (x - k)
  rw [sub_add_sub_cancel, abs_sub_comm x, ← hd] at ht
  have hle : |(r : ℝ) - k| ≤ 1 := by linarith
  have hi : |r - k| ≤ (1 : ℤ) := by exact_mod_cast hle
  have hinj : (r : ℝ) ≠ (k : ℝ) := by exact_mod_cast Ne.symm hk
  have hx : (r : ℝ) - x = -((k : ℝ) - x) := by
    rcases abs_eq_abs.mp hd with h | h
    · exact (hinj (by linarith)).elim
    · exact h
  have h : k = r + 1 ∨ r = k + 1 := by
    rw [abs_le] at hi
    omega
  rcases h with h | h
  · left
    refine ⟨h, ?_⟩
    rw [h, Int.cast_add, Int.cast_one] at hx
    linarith
  · right
    refine ⟨h, ?_⟩
    rw [h, Int.cast_add, Int.cast_one] at hx
    linarith

/-- At a genuine nearest-even tie, the selected integer is even and its
equally close competitor is odd. -/
theorem roundInteger_even_tie (x : ℝ) (k : ℤ) (hk : k ≠ roundInteger .nearestEven x)
    (hd : |(roundInteger .nearestEven x : ℝ) - x| = |(k : ℝ) - x|) :
    roundInteger .nearestEven x % 2 = 0 ∧ k % 2 = 1 := by
  rcases nearest_tie_adjacent .nearestEven (Or.inl rfl) x k hk hd with ⟨h, hx⟩ | ⟨h, hx⟩
  · have he := congrArg roundEven hx
    rw [roundEven_midpoint] at he
    change roundInteger .nearestEven x = roundInteger .nearestEven x +
      roundInteger .nearestEven x % 2 at he
    omega
  · have he := congrArg roundEven hx
    rw [roundEven_midpoint] at he
    change roundInteger .nearestEven x = k + k % 2 at he
    omega

/-- At a genuine nearest-away tie, the selected integer has larger magnitude. -/
theorem roundInteger_away_tie (x : ℝ) (k : ℤ) (hk : k ≠ roundInteger .nearestAway x)
    (hd : |(roundInteger .nearestAway x : ℝ) - x| = |(k : ℝ) - x|) :
    |k| < |roundInteger .nearestAway x| := by
  rcases nearest_tie_adjacent .nearestAway (Or.inr rfl) x k hk hd with ⟨h, hx⟩ | ⟨h, hx⟩
  · have he := congrArg (roundInteger .nearestAway) hx
    rw [roundInteger_away_midpoint] at he
    change roundInteger .nearestAway x = _ at he
    split_ifs at he with hn
    · rw [h, abs_of_nonpos (by omega : roundInteger .nearestAway x + 1 ≤ 0),
        abs_of_neg hn]
      omega
    · omega
  · have he := congrArg (roundInteger .nearestAway) hx
    rw [roundInteger_away_midpoint] at he
    split_ifs at he with hn
    · omega
    · rw [h, abs_of_nonneg (by omega : 0 ≤ k), abs_of_nonneg (by omega : 0 ≤ k + 1)]
      omega

end
end FP.IEEE.Spec

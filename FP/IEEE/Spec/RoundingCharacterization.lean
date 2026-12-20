import FP.IEEE.Spec.Directed
import FP.IEEE.Spec.IntegerRoundingCharacterization

/-! Whole finite-set specifications for gradual-underflow rounding.
At a nearest-even tie, parity is measured in units of the distance between
the two neighbors. This includes a carry into the next binade. -/
namespace FP.IEEE.Spec
noncomputable section

private theorem lattice_distance (x h : ℝ) (hp : 0 < h) (a : ℤ) :
    |(a : ℝ) - x / h| * h = |(a : ℝ) * h - x| := by
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
  congr 1
  field_simp

private theorem roundWithMode_nearest_lattice (F : Format) (mode : RoundingMode)
    (hm : mode = .nearestEven ∨ mode = .nearestAway) (x : ℝ) (k : ℤ) :
    |roundWithMode F mode x - x| ≤ |(k : ℝ) * F.quantum x - x| := by
  have hp := F.quantum_pos x
  have h := mul_le_mul_of_nonneg_right (roundInteger_nearest mode hm (x / F.quantum x) k) hp.le
  simpa only [lattice_distance x (F.quantum x) hp, roundWithMode] using h

private theorem nearest_compare (F : Format) (mode : RoundingMode)
    (hm : mode = .nearestEven ∨ mode = .nearestAway) (x z : ℝ) (hz : F.Representable z) :
    |roundWithMode F mode x - x| ≤ |z - x| ∧
    (|roundWithMode F mode x - x| = |z - x| → ∃ k : ℤ, z = (k : ℝ) * F.quantum x) := by
  rcases le_total z x with hzx | hxz
  · let k := roundInteger .towardNegative (x / F.quantum x)
    have h1 : z ≤ (k : ℝ) * F.quantum x := roundWithMode_le_down F x z hz hzx
    have h2 : (k : ℝ) * F.quantum x ≤ x := roundWithMode_down F x
    have h := roundWithMode_nearest_lattice F mode hm x k
    rw [abs_of_nonpos (sub_nonpos.mpr h2)] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hzx)]
    exact ⟨by linarith, fun hd => ⟨k, by linarith⟩⟩
  · let k := roundInteger .towardPositive (x / F.quantum x)
    have h1 : (k : ℝ) * F.quantum x ≤ z := roundWithMode_up_le F x z hz hxz
    have h2 : x ≤ (k : ℝ) * F.quantum x := roundWithMode_up F x
    have h := roundWithMode_nearest_lattice F mode hm x k
    rw [abs_of_nonneg (sub_nonneg.mpr h2)] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hxz)]
    exact ⟨by linarith, fun hd => ⟨k, by linarith⟩⟩

/-- Both nearest modes minimize absolute error over the entire finite format. -/
theorem roundWithMode_nearest (F : Format) (mode : RoundingMode)
    (hm : mode = .nearestEven ∨ mode = .nearestAway) (x z : ℝ) (hz : F.Representable z) :
    |roundWithMode F mode x - x| ≤ |z - x| :=
  (nearest_compare F mode hm x z hz).1

private theorem nearest_tie_lattice (F : Format) (mode : RoundingMode)
    (hm : mode = .nearestEven ∨ mode = .nearestAway) (x z : ℝ) (hz : F.Representable z)
    (hne : z ≠ roundWithMode F mode x) (hd : |roundWithMode F mode x - x| = |z - x|) :
    ∃ k : ℤ, z = (k : ℝ) * F.quantum x ∧ k ≠ roundInteger mode (x / F.quantum x) ∧
      |(roundInteger mode (x / F.quantum x) : ℝ) - x / F.quantum x| =
        |(k : ℝ) - x / F.quantum x| := by
  obtain ⟨k, hk⟩ := (nearest_compare F mode hm x z hz).2 hd
  refine ⟨k, hk, ?_, ?_⟩
  · intro h
    exact hne (by rw [hk, h]; rfl)
  · have hp := F.quantum_pos x
    apply (mul_left_inj' hp.ne').mp
    rw [lattice_distance x (F.quantum x) hp, lattice_distance x (F.quantum x) hp, ← hk]
    exact hd

/-- Two distinct closest values are one quantum apart, even if the upper
magnitude is in the next binade. -/
theorem roundWithMode_nearest_tie_gap (F : Format) (mode : RoundingMode)
    (hm : mode = .nearestEven ∨ mode = .nearestAway) (x z : ℝ) (hz : F.Representable z)
    (hne : z ≠ roundWithMode F mode x) (hd : |roundWithMode F mode x - x| = |z - x|) :
    |roundWithMode F mode x - z| = F.quantum x := by
  obtain ⟨k, hk, hne', hd'⟩ := nearest_tie_lattice F mode hm x z hz hne hd
  let u := x / F.quantum x
  let r := roundInteger mode u
  have he := roundInteger_nearest_error mode hm u
  have ht := abs_add_le ((r : ℝ) - u) (u - (k : ℝ))
  rw [sub_add_sub_cancel, abs_sub_comm u, ← hd'] at ht
  have hle : |(r : ℝ) - k| ≤ 1 := by linarith
  have hge : (1 : ℝ) ≤ |(r : ℝ) - k| := by
    have hi : (1 : ℤ) ≤ |r - k| := by
      have hpos : 0 < |r - k| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne'))
      omega
    exact_mod_cast hi
  rw [hk, roundWithMode, ← sub_mul, abs_mul, abs_of_pos (F.quantum_pos x)]
  change |(r : ℝ) - k| * F.quantum x = F.quantum x
  rw [le_antisymm hle hge, one_mul]

/-- At a genuine nearest-even tie, the selected value is an even multiple
of the gap and the equally close competitor is an odd multiple. -/
theorem roundWithMode_even_tie (F : Format) (x z : ℝ) (hz : F.Representable z)
    (hne : z ≠ roundWithMode F .nearestEven x)
    (hd : |roundWithMode F .nearestEven x - x| = |z - x|) :
    let gap := |roundWithMode F .nearestEven x - z|
    ∃ a b : ℤ, roundWithMode F .nearestEven x = (a : ℝ) * gap ∧
      z = (b : ℝ) * gap ∧ a % 2 = 0 ∧ b % 2 = 1 := by
  dsimp only
  rw [roundWithMode_nearest_tie_gap F .nearestEven (Or.inl rfl) x z hz hne hd]
  obtain ⟨k, hk, hne', hd'⟩ := nearest_tie_lattice F .nearestEven (Or.inl rfl) x z hz hne hd
  exact ⟨roundInteger .nearestEven (x / F.quantum x), k, rfl, hk,
    roundInteger_even_tie _ k hne' hd'⟩

/-- A distinct equally close finite value has smaller magnitude than the
nearest-away selection. -/
theorem roundWithMode_away_tie (F : Format) (x z : ℝ) (hz : F.Representable z)
    (hne : z ≠ roundWithMode F .nearestAway x)
    (hd : |roundWithMode F .nearestAway x - x| = |z - x|) :
    |z| < |roundWithMode F .nearestAway x| := by
  obtain ⟨k, hk, hne', hd'⟩ := nearest_tie_lattice F .nearestAway (Or.inr rfl) x z hz hne hd
  have h : |(k : ℝ)| < |(roundInteger .nearestAway (x / F.quantum x) : ℝ)| := by
    exact_mod_cast roundInteger_away_tie _ k hne' hd'
  rw [hk, roundWithMode, abs_mul, abs_mul, abs_of_pos (F.quantum_pos x)]
  exact mul_lt_mul_of_pos_right h (F.quantum_pos x)

theorem roundWithMode_zero_of_neg (F : Format) {x : ℝ} (hx : x < 0) :
    roundWithMode F .towardZero x = roundWithMode F .towardPositive x := by
  simp [roundWithMode, roundInteger, div_neg_of_neg_of_pos hx (F.quantum_pos x)]

theorem roundWithMode_zero_of_nonneg (F : Format) {x : ℝ} (hx : 0 ≤ x) :
    roundWithMode F .towardZero x = roundWithMode F .towardNegative x := by
  simp [roundWithMode, roundInteger, not_lt.mpr (div_nonneg hx (F.quantum_pos x).le)]

/-- The whole finite-set specification for a nonoverflowing exact input. -/
def IsFiniteRound (F : Format) (mode : RoundingMode) (x y : ℝ) : Prop :=
  F.Representable y ∧ match mode with
  | .towardNegative => y ≤ x ∧ ∀ z, F.Representable z → z ≤ x → z ≤ y
  | .towardPositive => x ≤ y ∧ ∀ z, F.Representable z → x ≤ z → y ≤ z
  | .towardZero => if x < 0 then
      x ≤ y ∧ ∀ z, F.Representable z → x ≤ z → y ≤ z
    else y ≤ x ∧ ∀ z, F.Representable z → z ≤ x → z ≤ y
  | .nearestEven => ∀ z, F.Representable z →
      |y - x| ≤ |z - x| ∧ (z ≠ y → |y - x| = |z - x| →
        ∃ a b : ℤ, y = (a : ℝ) * |y - z| ∧ z = (b : ℝ) * |y - z| ∧
          a % 2 = 0 ∧ b % 2 = 1)
  | .nearestAway => ∀ z, F.Representable z →
      |y - x| ≤ |z - x| ∧ (z ≠ y → |y - x| = |z - x| → |z| < |y|)

theorem roundWithMode_isFiniteRound (F : Format) (mode : RoundingMode) (x : ℝ)
    (h : ¬ OverflowWithMode F mode x) : IsFiniteRound F mode x (roundWithMode F mode x) := by
  refine ⟨roundWithMode_representable F mode x h, ?_⟩
  cases mode with
  | towardNegative => exact ⟨roundWithMode_down F x, roundWithMode_le_down F x⟩
  | towardPositive => exact ⟨roundWithMode_up F x, roundWithMode_up_le F x⟩
  | towardZero =>
    dsimp only
    split_ifs with hx
    · rw [roundWithMode_zero_of_neg F hx]
      exact ⟨roundWithMode_up F x, roundWithMode_up_le F x⟩
    · rw [roundWithMode_zero_of_nonneg F (le_of_not_gt hx)]
      exact ⟨roundWithMode_down F x, roundWithMode_le_down F x⟩
  | nearestEven => exact fun z hz => ⟨roundWithMode_nearest F _ (Or.inl rfl) x z hz,
      roundWithMode_even_tie F x z hz⟩
  | nearestAway => exact fun z hz => ⟨roundWithMode_nearest F _ (Or.inr rfl) x z hz,
      roundWithMode_away_tie F x z hz⟩

theorem IsFiniteRound.unique {F : Format} {mode : RoundingMode} {x y z : ℝ}
    (hy : IsFiniteRound F mode x y) (hz : IsFiniteRound F mode x z) : y = z := by
  obtain ⟨hy, hy'⟩ := hy
  obtain ⟨hz, hz'⟩ := hz
  cases mode with
  | towardNegative => exact le_antisymm (hz'.2 y hy hy'.1) (hy'.2 z hz hz'.1)
  | towardPositive => exact le_antisymm (hy'.2 z hz hz'.1) (hz'.2 y hy hy'.1)
  | towardZero =>
    dsimp only at hy' hz'
    split_ifs at hy' hz'
    · exact le_antisymm (hy'.2 z hz hz'.1) (hz'.2 y hy hy'.1)
    · exact le_antisymm (hz'.2 y hy hy'.1) (hy'.2 z hz hz'.1)
  | nearestEven =>
    by_contra h
    obtain ⟨hle, ht⟩ := hy' z hz
    obtain ⟨hge, hs⟩ := hz' y hy
    obtain ⟨a, _, ha, _, hEven, _⟩ := ht (fun he => h he.symm) (le_antisymm hle hge)
    obtain ⟨_, d, _, hd, _, hOdd⟩ := hs h (le_antisymm hge hle)
    rw [abs_sub_comm z y] at hd
    have hg : |y - z| ≠ 0 := (abs_pos.mpr (sub_ne_zero.mpr h)).ne'
    have had := (mul_left_inj' hg).mp (ha.symm.trans hd)
    have : a = d := by exact_mod_cast had
    omega
  | nearestAway =>
    by_contra h
    obtain ⟨hle, ht⟩ := hy' z hz
    obtain ⟨hge, hs⟩ := hz' y hy
    exact (not_lt_of_ge (ht (fun he => h he.symm) (le_antisymm hle hge)).le)
      (hs h (le_antisymm hge hle))

/-- The nonoverflowing rounder is the unique result satisfying the whole-set
specification in its selected mode. -/
theorem isFiniteRound_iff (F : Format) (mode : RoundingMode) (x y : ℝ)
    (h : ¬ OverflowWithMode F mode x) :
    IsFiniteRound F mode x y ↔ y = roundWithMode F mode x := by
  have hr := roundWithMode_isFiniteRound F mode x h
  exact ⟨fun hy => hy.unique hr, fun hy => hy ▸ hr⟩

/-- Any implementation satisfying the real rounding contract also satisfies
the whole finite-set specification of its selected mode. -/
theorem Rounding.finite_iff_of_noOverflow {I : Interchange} {mode : RoundingMode}
    {x : ℝ} {zeroSign : Bool} {r : Result I.Word} (hr : Rounding I mode x zeroSign r)
    (h : ¬ OverflowWithMode I.format mode x) (y : ℝ) :
    I.decode? r.value = some y ↔ IsFiniteRound I.format mode x y := by
  rw [hr.finite h, isFiniteRound_iff _ _ _ _ h, Option.some.injEq, eq_comm]

end
end FP.IEEE.Spec

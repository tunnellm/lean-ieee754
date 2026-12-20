import FP.IEEE.Spec.Arithmetic

/-! Same-format IEEE remainder with default exception handling. -/
namespace FP.IEEE.Spec
open Interchange
noncomputable section

/-- Distance at most half an integer spacing, with even parity at equality. -/
def NearestEvenQuotient (q : ℝ) (n : ℤ) : Prop :=
  |(n : ℝ) - q| ≤ 1 / 2 ∧ (|(n : ℝ) - q| = 1 / 2 → n % 2 = 0)

private theorem one_le_int_distance {m n : ℤ} (h : m ≠ n) : (1 : ℝ) ≤ |(m : ℝ) - n| := by
  have hi : (1 : ℤ) ≤ |m - n| := by
    have := abs_pos.mpr (sub_ne_zero.mpr h)
    omega
  exact_mod_cast hi

theorem NearestEvenQuotient.nearest {q : ℝ} {n : ℤ}
    (h : NearestEvenQuotient q n) (k : ℤ) : |(n : ℝ) - q| ≤ |(k : ℝ) - q| := by
  by_cases hnk : n = k
  · rw [hnk]
  have ht := abs_add_le ((n : ℝ) - q) (q - k)
  rw [sub_add_sub_cancel, abs_sub_comm q] at ht
  linarith [h.1, one_le_int_distance hnk]

/-- The half-spacing and parity conditions determine a unique quotient. -/
theorem NearestEvenQuotient.unique {q : ℝ} {m n : ℤ}
    (hm : NearestEvenQuotient q m) (hn : NearestEvenQuotient q n) : m = n := by
  by_contra h
  have hr := one_le_int_distance h
  have ht := abs_add_le ((m : ℝ) - q) (q - n)
  rw [sub_add_sub_cancel, abs_sub_comm q] at ht
  have hsmall : |(m : ℝ) - n| ≤ 1 := by linarith [hm.1, hn.1]
  have hi : |m - n| ≤ 1 := by exact_mod_cast hsmall
  rw [abs_le] at hi
  have hme := hm.2 (by linarith [hm.1, hn.1])
  have hne := hn.2 (by linarith [hm.1, hn.1])
  omega

theorem nearestEvenQuotient_roundEven (q : ℝ) : NearestEvenQuotient q (roundEven q) := by
  refine ⟨roundEven_error q, ?_⟩
  intro h
  let n := roundEven q
  change |(n : ℝ) - q| = 1 / 2 at h
  have hm : ∃ k : ℤ, q = (k : ℝ) + 1 / 2 := by
    by_cases hs : 0 ≤ (n : ℝ) - q
    · refine ⟨n - 1, ?_⟩
      rw [abs_of_nonneg hs] at h
      push_cast
      linarith
    · refine ⟨n, ?_⟩
      rw [abs_of_neg (lt_of_not_ge hs)] at h
      linarith
  obtain ⟨k, rfl⟩ := hm
  rw [roundEven_midpoint]
  omega

/-- The exact remainder lies on the finer operand lattice. Its magnitude
is bounded by that operand: compare with quotient zero for the dividend,
or use the half-divisor bound for the divisor. -/
theorem remainder_representable (F : Format) {x y : ℝ} {n : ℤ}
    (hx : F.Representable x) (hy : F.Representable y) (hy0 : y ≠ 0)
    (hn : NearestEvenQuotient (x / y) n) :
    F.Representable (x - y * (n : ℝ)) := by
  have hscale (k : ℤ) : |x - y * (k : ℝ)| = |(k : ℝ) - x / y| * |y| := by
    rw [← abs_mul, abs_sub_comm]
    congr 1
    field_simp
  have hxbound : |x - y * (n : ℝ)| ≤ |x| := by
    have h := mul_le_mul_of_nonneg_right (hn.nearest 0) (abs_nonneg y)
    rw [← hscale, ← hscale] at h
    simpa using h
  have hybound : |x - y * (n : ℝ)| ≤ |y| := by
    rw [hscale]
    calc
      _ ≤ (1 / 2 : ℝ) * |y| := mul_le_mul_of_nonneg_right hn.1 (abs_nonneg y)
      _ ≤ |y| := by linarith [abs_nonneg y]
  obtain ⟨a, ea, hal, hau, ha, rfl⟩ := hx
  obtain ⟨b, eb, hbl, hbu, hb, rfl⟩ := hy
  have coarser (e₁ e₂ : ℤ) (h : e₁ ≤ e₂) :
      (2 : ℝ) ^ e₂ = (2 : ℝ) ^ (e₂ - e₁).toNat * (2 : ℝ) ^ e₁ := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
  by_cases he : ea ≤ eb
  · let m : ℤ := a - b * 2 ^ (eb - ea).toNat * n
    have hv : (a : ℝ) * 2 ^ ea - (b : ℝ) * 2 ^ eb * n = (m : ℝ) * 2 ^ ea := by
      rw [coarser ea eb he]
      dsimp [m]
      push_cast
      ring
    refine ⟨m, ea, hal, hau, ?_, hv⟩
    simp only [hv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ea)] at hxbound
    exact (le_of_mul_le_mul_right hxbound (by positivity)).trans_lt ha
  · let m : ℤ := a * 2 ^ (ea - eb).toNat - b * n
    have hv : (a : ℝ) * 2 ^ ea - (b : ℝ) * 2 ^ eb * n = (m : ℝ) * 2 ^ eb := by
      rw [coarser eb ea (le_of_not_ge he)]
      dsimp [m]
      push_cast
      ring
    refine ⟨m, eb, hbl, hbu, ?_, hv⟩
    simp only [hv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ eb)] at hybound
    exact (le_of_mul_le_mul_right hybound (by positivity)).trans_lt hb

/-- The real contract for finite operands. The quotient is an unbounded
integer and the residual is stored exactly, including an exact subnormal. -/
def FiniteRemainder (I : Interchange) (x y : ℝ) (dividendSign : Bool)
    (r : Result I.Word) : Prop :=
  y ≠ 0 ∧ ∃ n : ℤ, NearestEvenQuotient (x / y) n ∧
    I.decode? r.value = some (x - y * (n : ℝ)) ∧
    I.negative r.value = realSign (x - y * (n : ℝ)) dividendSign ∧
    r.flags = Flags.empty

/-- Total result and five local flags. In the NaN branch the library chooses
the first signaling operand, otherwise the first quiet operand. -/
def Remainder (I : Interchange) (a b : I.Word) (r : Result I.Word) : Prop :=
  let da := Datum.decode I a
  let db := Datum.decode I b
  if da.isNaN || db.isNaN then NaNResult I [da, db] r
  else if da.isInfinite || db.isZero then InvalidResult I r
  else if db.isInfinite then r.value = a ∧ r.flags = Flags.empty
  else FiniteRemainder I (I.value a) (I.value b) (I.negative a) r

end
end FP.IEEE.Spec

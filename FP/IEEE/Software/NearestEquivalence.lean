import FP.IEEE.Software.TotalRound
import FP.IEEE.Spec.RoundingOverflow

/-! Equivalence of the midpoint overflow threshold and the IEEE
unbounded-exponent test, including both signs of the exact midpoint. -/
namespace FP.IEEE.Software

/-- The open interval that rounds strictly inside an even integer boundary. -/
theorem roundInt_even_abs_lt (n : ℕ) (hn : (n : ℤ) % 2 = 0) (hp : 0 < n) (x : ℚ) :
    |(roundInt .nearestEven x : ℚ)| < n ↔ |x| < (n : ℚ) - 1 / 2 := by
  rw [← Rat.cast_lt (K := ℝ), ← Rat.cast_lt (K := ℝ)]
  simpa only [Rat.cast_abs, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_sub, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat, roundInt_cast] using
    Spec.roundInteger_nearest_abs_lt .nearestEven (Or.inl rfl) n hn hp (x : ℝ)

theorem precisionRound_abs_upper (F : Format) (mode : RoundingMode) (x : ℚ) :
    |precisionRoundWithMode F mode x| ≤ (2 : ℚ)^(Int.log 2 |x| + 1) := by
  have h := Spec.precisionRoundWithMode_abs_upper F mode (x : ℝ)
  rw [← precisionRoundWithMode_cast, log_abs_cast] at h
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_abs, Rat.cast_zpow, Rat.cast_ofNat] using h

/-- The IEEE unbounded-exponent overflow test is exactly the old nearest-even
midpoint threshold, for every rational input, including signed ties. -/
theorem overflowWithMode_even_iff (F : Format) (x : ℚ) :
    overflowWithMode F .nearestEven x = true ↔ ¬ |x| < overflowThreshold F := by
  rw [overflowWithMode_spec, Spec.overflowWithMode_nearestEven_iff, ← overflowThreshold_cast]
  exact_mod_cast (Iff.rfl : (¬ |x| < overflowThreshold F) ↔ _)

/-- Exact equality of the two total interfaces: result bits and every flag.
The old threshold-based API and the new all-mode API are interchangeable. -/
theorem roundWithMode_even_eq (I : Interchange) (x : ℚ) (zeroSign : Bool) :
    roundWithMode I .nearestEven x zeroSign = roundNearest I x zeroSign := by
  have hc := overflowWithMode_even_iff I.format x
  by_cases h : |x| < overflowThreshold I.format
  · have ho : overflowWithMode I.format .nearestEven x = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      exact (hc.mp hh) h
    unfold roundWithMode roundNearest
    simp only [ho, Bool.false_eq_true, not_false_eq_true, dif_neg, h, dif_pos]
    congr 1
    funext e
    cases e <;> simp only [roundingFlags, ho, Bool.false_or, Bool.not_false, Bool.true_and,
      tinyWithMode_even] <;> rfl
  · have ho := hc.mpr h
    unfold roundWithMode roundNearest
    simp only [ho, dif_pos, h]
    congr 1
    funext e
    cases e <;> simp only [roundingFlags, ho, Bool.true_or, Bool.not_true, Bool.false_and] <;> rfl

/-- Unconditional finite projection, including overflow, for the new endpoint. -/
theorem roundWithMode_even_projection (I : Interchange) [I.Valid] (x : ℚ) (zeroSign : Bool) :
    (Interchange.Datum.decode I (roundWithMode I .nearestEven x zeroSign).value).toRat? =
      roundNearest? I.format x := by
  rw [roundWithMode_even_eq]
  exact roundNearest_projection I x zeroSign

/-- Real-contract overflow equivalence on exact rational inputs. -/
theorem overflow_even_real_iff (F : Format) (x : ℚ) :
    Spec.OverflowWithMode F .nearestEven (x : ℝ) ↔ ¬ |(x : ℝ)| < F.overflowThreshold :=
  Spec.overflowWithMode_nearestEven_iff F (x : ℝ)

/-- The new word endpoint has exactly the original real finite projection. -/
theorem roundWithMode_even_cast (I : Interchange) [I.Valid] (x : ℚ) (zeroSign : Bool) :
    I.decode? (roundWithMode I .nearestEven x zeroSign).value = I.format.round? (x : ℝ) := by
  rw [roundWithMode_even_eq]
  exact (roundNearest_spec I x zeroSign).value

/-- The sharper nearest-even mixed bound transfers to actual result encodings. -/
theorem roundWithMode_even_mixed_error (I : Interchange) [I.Valid] (x : ℚ) (zeroSign : Bool)
    (ho : overflowWithMode I.format .nearestEven x = false) :
    ∃ y : ℝ, I.decode? (roundWithMode I .nearestEven x zeroSign).value = some y ∧
      |y - (x : ℝ)| ≤ I.format.unitRoundoff * |(x : ℝ)| + I.format.minSubnormal / 2 := by
  refine ⟨I.format.roundFinite (x : ℝ), ?_, I.format.roundFinite_mixed_error (x : ℝ)⟩
  exact (roundWithMode_spec I .nearestEven x zeroSign).finite
    (by simpa [← overflowWithMode_spec] using ho)

/-- The original pure relative model transfers under its original range condition. -/
theorem roundWithMode_even_relativeError (I : Interchange) [I.Valid] (x : ℚ) (zeroSign : Bool)
    (hx : I.format.Safe (x : ℝ)) :
    ∃ y : ℝ, I.decode? (roundWithMode I .nearestEven x zeroSign).value = some y ∧
      FP.RelativeError I.format.unitRoundoff (x : ℝ) y := by
  refine ⟨I.format.roundFinite (x : ℝ), ?_, I.format.roundFinite_relativeError hx⟩
  rw [roundWithMode_even_cast]
  exact I.format.round?_eq_of_safe hx

end FP.IEEE.Software

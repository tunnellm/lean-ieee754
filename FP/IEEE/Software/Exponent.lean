import FP.IEEE.Software.Scaling
import FP.IEEE.Software.NeighborSigns
import FP.IEEE.Spec.Exponent

/-! The associated Int32 logB and the separate floating-result extension. -/
namespace FP.IEEE.Software
open Interchange

/-- The inclusive scale-factor range required by the associated logB format. -/
def logBFormatBound (F : Format) : ℤ := 2 * (F.emax + F.precision)

theorem logBFormat_int32_range (I : Interchange) (hI : I = fp32 ∨ I = fp64)
    (n : ℤ) (hl : -logBFormatBound I.format ≤ n) (hu : n ≤ logBFormatBound I.format) :
    ∃ m : Int32, m.toInt = n := by
  have hb : logBFormatBound I.format ≤ 2147483647 := by
    rcases hI with rfl | rfl <;> decide +kernel
  exact ⟨Int32.ofInt n, Int32.toInt_ofInt_of_le (by omega) (by omega)⟩

theorem logBInt_sentinel_outside (I : Interchange) (hI : I = fp32 ∨ I = fp64) :
    Int32.minValue.toInt < -2 * (I.format.emax + I.format.precision - 1) := by
  rcases hI with rfl | rfl <;> decide +kernel

/-- A nonzero finite binary input lies between the least subnormal and the
next binade above the maximum finite magnitude. -/
theorem finite_abs_bounds (I : Interchange) [I.Valid] (a : I.Word) (q : ℚ)
    (ha : (Datum.decode I a).toRat? = some q) (hq : q ≠ 0) :
    (2 : ℚ)^(I.format.emin - I.format.fractionBits) ≤ |q| ∧
      |q| < (2 : ℚ)^(I.format.emax + 1) := by
  have hr := rat_representable_of_decode I a q ha
  obtain ⟨k, hk⟩ := representable_min_lattice I.format (q : ℝ) hr
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hq
    exact_mod_cast (show (q : ℝ) = 0 by simpa using hk)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |k| by have := abs_pos.mpr hk0; omega)
  have hp : 0 < I.format.minSubnormal := by unfold Format.minSubnormal; positivity
  have hl : I.format.minSubnormal ≤ |(q : ℝ)| := by
    rw [hk, abs_mul, abs_of_pos hp]
    simpa using mul_le_mul_of_nonneg_right hk1 hp.le
  have hle := representable_le_max I.format (q : ℝ) hr
  rw [← maxFinite_cast] at hle
  refine ⟨?_, (show |q| ≤ maxFinite I.format by exact_mod_cast hle).trans_lt
    (maxFinite_lt_next I.format)⟩
  apply (Rat.cast_le (K := ℝ)).mp
  simpa [Format.minSubnormal] using hl

theorem finiteExponent?_range (I : Interchange) [I.Valid] (a : I.Word) (e : ℤ)
    (he : finiteExponent? I a = some e) :
    I.format.emin - I.format.fractionBits ≤ e ∧ e ≤ I.format.emax := by
  cases ha : (Datum.decode I a).toRat? with
  | none => simp [finiteExponent?, ha] at he
  | some q =>
    by_cases hz : q = 0
    · simp [finiteExponent?, ha, hz] at he
    have hlog : Int.log 2 |q| = e := by simpa [finiteExponent?, ha, hz] using he
    obtain ⟨hl, hu⟩ := finite_abs_bounds I a q ha hz
    rw [← hlog]
    exact ⟨(Int.zpow_le_iff_le_log (by norm_num) (abs_pos.mpr hz)).mp hl,
      Int.le_of_lt_add_one ((Int.lt_zpow_iff_log_lt (by norm_num) (abs_pos.mpr hz)).mp hu)⟩

/-- IEEE associated integer logB for binary32 and binary64. The exceptional
result is the minimum Int32 and invalid is the only flag raised. -/
def logBInt (I : Interchange) (a : I.Word) : Result Int32 :=
  match finiteExponent? I a with
  | some e => Result.pure (Int32.ofInt e)
  | none => ⟨Int32.minValue, Flags.singleton .invalid⟩

theorem logBInt_spec (I : Interchange) [I.Valid] (hI : I = fp32 ∨ I = fp64) (a : I.Word) :
    Spec.LogBInt I a (logBInt I a) := by
  unfold Spec.LogBInt
  rw [← Datum.toRat?_decode]
  cases ha : (Datum.decode I a).toRat? with
  | none => simp [logBInt, finiteExponent?, ha]
  | some q =>
    by_cases hz : q = 0
    · simp [logBInt, finiteExponent?, ha, hz]
    let e := Int.log 2 |q|
    have he : finiteExponent? I a = some e := by simp [finiteExponent?, ha, hz, e]
    have hb := finiteExponent?_range I a e he
    have hr : -2^31 ≤ e ∧ e < 2^31 := by
      rcases hI with rfl | rfl <;> norm_num [fp32, fp64, binary32, binary64] at hb ⊢ <;> omega
    simpa [logBInt, he, Result.pure, (show (q : ℝ) ≠ 0 by exact_mod_cast hz),
      Int32.toInt_ofInt_of_le hr.1 hr.2, Spec.IsBinaryExponent]
      using finiteExponent?_bounds I a q e ha he

/-- Floating-result logB in the input format, with exact results for binary32
and binary64. Both zeros return negative infinity with divide-by-zero.
Either infinity returns positive infinity. -/
def logBFloat (I : Interchange) [I.Valid] (a : I.Word) : Result I.Word :=
  let d := Datum.decode I a
  if d.isNaN then
    ⟨convertNaN I I d, fun e => (e == .invalid) && d.isSignaling⟩
  else if d.isInfinite then Result.pure (Datum.infinity false).encode
  else match finiteExponent? I a with
    | some e => roundWithMode I .nearestEven (e : ℚ) false
    | none => ⟨(Datum.infinity true).encode, Flags.singleton .divideByZero⟩

private theorem exponent_representable (I : Interchange) (hI : I = fp32 ∨ I = fp64) (e : ℤ)
    (hl : I.format.emin - I.format.fractionBits ≤ e) (hu : e ≤ I.format.emax) :
    I.format.Representable (e : ℝ) := by
  refine ⟨e, 0, ?_, ?_, ?_, by simp⟩
  · rcases hI with rfl | rfl <;> decide +kernel
  · rcases hI with rfl | rfl <;> decide +kernel
  · have hb : |e| < (2 : ℤ)^I.format.precision := by
      rcases hI with rfl | rfl <;>
        norm_num [fp32, fp64, binary32, binary64, Format.precision, abs_lt] at hl hu ⊢ <;> omega
    exact_mod_cast hb

theorem logBFloat_spec (I : Interchange) [I.Valid] (hI : I = fp32 ∨ I = fp64) (a : I.Word) :
    Spec.LogBFloat I a (logBFloat I a) := by
  unfold Spec.LogBFloat logBFloat
  dsimp only
  split_ifs with hn hi hz
  · exact ⟨convertNaN_spec I I _, by simp, fun e he => by simp [he]⟩
  · rfl
  · have hd : (Datum.decode I a).toRat? = some 0 := by
      generalize Datum.decode I a = d at hz ⊢
      cases d <;> simp_all [Datum.isZero]
    simp [finiteExponent?, hd]
  · have hd : (Datum.decode I a).isFinite = true := by
      generalize Datum.decode I a = d at hn hi ⊢
      cases d <;> simp_all [Datum.isNaN, Datum.isInfinite, Datum.isFinite]
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((Datum.toRat?_isSome _).trans hd)
    have hqz : q ≠ 0 := by
      rintro rfl
      have hv := Datum.toRat?_decode I a
      have ha0 := zero_word_of_decode I a (by simpa [hq] using hv.symm)
      exact hz (by nth_rw 1 [ha0]; simp [Datum.isZero])
    let e := Int.log 2 |q|
    have he : finiteExponent? I a = some e := by simp [finiteExponent?, hq, hqz, e]
    obtain ⟨hl, hu⟩ := finiteExponent?_range I a e he
    have hr : I.format.Representable ((e : ℚ) : ℝ) := by
      simpa using exponent_representable I hI e hl hu
    have hx := roundWithMode_exact I .nearestEven (e : ℚ) false hr
    have hval : I.value a = (q : ℝ) := by
      have hv := Datum.toRat?_decode I a
      rw [hq] at hv
      unfold Interchange.decode? at hv
      split at hv <;> simp_all
    have hno : ¬ Spec.OverflowWithMode I.format .nearestEven ((e : ℚ) : ℝ) := by
      have hf := congrFun hx.2 Exception.overflow
      have hh : overflowWithMode I.format .nearestEven (e : ℚ) = false := by
        simpa [roundWithMode, roundingFlags, Flags.empty] using hf
      exact fun h => Bool.noConfusion (hh.symm.trans ((overflowWithMode_spec _ _ _).mpr h))
    have hs := (roundWithMode_spec I .nearestEven (e : ℚ) false).sign
    rw [if_neg hno] at hs
    have hround : Spec.roundWithMode I.format .nearestEven ((e : ℚ) : ℝ) = (e : ℝ) := by
      simpa using Option.some.inj
        (((roundWithMode_spec I .nearestEven (e : ℚ) false).finite hno).symm.trans hx.1)
    rw [hround] at hs
    refine ⟨e, ?_, ?_, ?_, by simpa [he] using hx.2⟩
    · rw [hval]
      exact finiteExponent?_bounds I a q e hq he
    · simpa [he] using hx.1
    · have hsign : Spec.realSign (e : ℝ) (Spec.realSign (e : ℝ) false) = decide (e < 0) := by
        by_cases ez : e = 0 <;> simp [Spec.realSign, ez]
      have hs' : I.negative (roundWithMode I .nearestEven (e : ℚ) false).value =
          Spec.realSign (e : ℝ) (Spec.realSign (e : ℝ) false) := by simpa only [Rat.cast_intCast] using hs
      simpa only [he, hsign] using hs'

/-- An input with exact value one produces the positive zero encoding. -/
theorem logBFloat_one (I : Interchange) [I.Valid] (a : I.Word)
    (ha : (Datum.decode I a).toRat? = some 1) :
    logBFloat I a = Result.pure (Datum.zero false).encode := by
  have hc : (Datum.decode I a).isNaN = false ∧ (Datum.decode I a).isInfinite = false := by
    generalize Datum.decode I a = d at ha ⊢
    cases d <;> simp_all [Datum.toRat?, Datum.isFinite, Datum.isNaN, Datum.isInfinite]
  have he : finiteExponent? I a = some 0 := by simp [finiteExponent?, ha]
  have hx := roundWithMode_exact I .nearestEven 0 false (by simpa using I.format.representable_zero)
  have hz : I.decode? (roundWithMode I .nearestEven 0 false).value = some 0 := by simpa using hx.1
  have hs : I.negative (roundWithMode I .nearestEven 0 false).value = false := by
    simpa [Spec.realSign] using rounded_zero_sign I .nearestEven 0 false hz
  have hw : (roundWithMode I .nearestEven 0 false).value = (Datum.zero (I := I) false).encode := by
    simpa only [hs] using zero_word_of_decode I _ hz
  simp only [logBFloat, hc.1, hc.2, Bool.false_eq_true, if_false, he, Int.cast_zero]
  exact congrArg₂ Result.mk hw hx.2

end FP.IEEE.Software

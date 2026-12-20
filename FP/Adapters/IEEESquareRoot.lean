import FP.Adapters.SquareRoot
import FP.Adapters.IEEEMultiplication
noncomputable section
namespace FP.Adapters.IEEESquareRoot
open FP.IEEE FP.IEEE.Interchange NumericalAdapters

def model (F : Format) (x : ℝ) : ℝ := F.roundFinite (Real.sqrt x)

theorem relative_profile (F : Format) :
    RelativeProfile Real.sqrt (model F) (SquareRoot.guard F.Safe)
      (fun _ => F.unitRoundoff) :=
  SquareRoot.relative_profile (IEEEMultiplication.rounding_relative F)

theorem strong_profile (F : Format) :
    RelativeProfile Real.sqrt (model F) (SquareRoot.guard (IEEECompletion.Strong F))
      (fun _ => F.unitRoundoff) :=
  SquareRoot.relative_profile (IEEEMultiplication.rounding_strong F)

theorem mixed_profile (F : Format) :
    MixedProfile Real.sqrt (model F)
      (SquareRoot.guard (fun z => ¬ Spec.OverflowWithMode F .nearestEven z))
      (fun _ => F.unitRoundoff) (fun _ => F.minSubnormal/2) :=
  SquareRoot.mixed_profile ⟨fun x _ => F.roundFinite_mixed_error x⟩

theorem exact_profile (F : Format) :
    ExactProfile Real.sqrt (model F) (SquareRoot.guard F.Representable) :=
  ⟨fun _ h => F.roundFinite_exact h.2⟩

theorem realizes (I : Interchange) [I.Valid] {a : I.Word} {x : ℝ}
    (ha : I.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode I.format .nearestEven (Real.sqrt x)) :
    I.decode? (Software.sqrt I .nearestEven a).value = some (model I.format x) := by
  have hqa := Datum.toRat?_decode I a
  rw [ha] at hqa
  obtain ⟨q,hq,hqx⟩ := Option.map_eq_some_iff.mp hqa
  have hf : (Datum.decode I a).isFinite = true := by
    rw [← Datum.toRat?_isSome,hq]
    rfl
  have hn : (Datum.decode I a).isNaN = false := by
    cases h : Datum.decode I a <;> simp_all [Datum.isFinite,Datum.isNaN]
  have hi : (Datum.decode I a).isInfinite = false := by
    cases h : Datum.decode I a <;> simp_all [Datum.isFinite,Datum.isInfinite]
  have hv : I.value a = x := by
    have h := hqx
    rw [Datum.toRat?] at hq
    simp only [hf,ite_true,Option.some.injEq] at hq
    rw [← hq,Fields.rationalValue_cast] at h
    change I.value (Datum.decode I a).encode = x at h
    simpa only [Datum.encode_decode] using h
  have hs := Software.sqrt_spec I .nearestEven a
  unfold Spec.Sqrt at hs
  simp only [hn,hi,Bool.false_eq_true,if_false] at hs
  by_cases hz : (Datum.decode I a).isZero = true
  · simp only [hz,if_true] at hs
    have hzero : x = 0 := by
      cases h : Datum.decode I a <;> simp_all [Datum.isZero,Datum.toRat?_zero]
    have hproj := Datum.toRat?_decode I (Software.sqrt I .nearestEven a).value
    rw [hs.1,Datum.toRat?_zero] at hproj
    simpa [hzero,model] using hproj.symm
  · simp only [hz,if_false,hv,not_lt.mpr hx,if_false] at hs
    simpa only [Spec.roundWithMode,Spec.roundInteger,Format.roundFinite,model] using hs.finite ho

theorem execution_relative (I : Interchange) [I.Valid] {a : I.Word} {x : ℝ}
    (ha : I.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode I.format .nearestEven (Real.sqrt x))
    (hg : IEEECompletion.Strong I.format (Real.sqrt x)) :
    ∃ z, I.decode? (Software.sqrt I .nearestEven a).value = some z ∧
      FP.RelativeError I.format.unitRoundoff (Real.sqrt x) z :=
  ⟨_,realizes I ha hx ho,(strong_profile I.format).bound x ⟨hx,hg⟩⟩

theorem execution_mixed (I : Interchange) [I.Valid] {a : I.Word} {x : ℝ}
    (ha : I.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode I.format .nearestEven (Real.sqrt x)) :
    ∃ z, I.decode? (Software.sqrt I .nearestEven a).value = some z ∧
      FP.MixedError I.format.unitRoundoff (I.format.minSubnormal/2) (Real.sqrt x) z :=
  ⟨_,realizes I ha hx ho,(mixed_profile I.format).bound x ⟨hx,ho⟩⟩

theorem execution_exact (I : Interchange) [I.Valid] {a : I.Word} {x : ℝ}
    (ha : I.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode I.format .nearestEven (Real.sqrt x))
    (hg : I.format.Representable (Real.sqrt x)) :
    I.decode? (Software.sqrt I .nearestEven a).value = some (Real.sqrt x) := by
  rw [realizes I ha hx ho]
  exact congrArg some (I.format.roundFinite_exact hg)

theorem execution_zero (I : Interchange) [I.Valid] {a : I.Word}
    (ha : I.decode? a = some 0) :
    I.decode? (Software.sqrt I .nearestEven a).value = some 0 := by
  have hb : 0 ≤ I.format.maxFinite := by
    simpa using Software.representable_le_max I.format 0 I.format.representable_zero
  have ho : ¬ Spec.OverflowWithMode I.format .nearestEven (Real.sqrt 0) := by
    simpa [Spec.OverflowWithMode,Spec.precisionRoundWithMode,Spec.roundInteger] using not_lt.mpr hb
  simpa only [Real.sqrt_zero] using
    execution_exact I ha le_rfl ho (by simpa only [Real.sqrt_zero] using I.format.representable_zero)

theorem execution_normalization (I : Interchange) [I.Valid] {a : I.Word} {x mu : ℝ}
    (ha : I.decode? a = some x) (hx : 0 ≤ x)
    (ho : ¬ Spec.OverflowWithMode I.format .nearestEven (Real.sqrt x))
    (hg : IEEECompletion.Strong I.format (Real.sqrt x))
    (hu : I.format.unitRoundoff < 1) (hmu : 0 < mu) (hl : mu^2 ≤ x)
    (hn : I.format.minNormal ≤ (1-I.format.unitRoundoff)*mu) :
    ∃ z, I.decode? (Software.sqrt I .nearestEven a).value = some z ∧
      I.format.minNormal ≤ z ∧ 0 < z := by
  obtain ⟨z,hz,he⟩ := execution_relative I ha hx ho hg
  exact ⟨z,hz,SquareRoot.normal_result_of_sq hu hmu hl he hn,
    (SquareRoot.normalization_denominator_of_sq hu hmu hl he).2⟩

end FP.Adapters.IEEESquareRoot

import FP.Adapters.Completion
import FP.Adapters.Parameters
import FP.IEEE.Software.Division
import FP.IEEE.Software.Sqrt
import FP.IEEE.Software.Exactness

/-! Concrete nearest-even suppliers for the guarded completion contract.
Normal-range or exactly representable results give the relative profile;
upper-range-only execution retains gradual-underflow allowances. Completed
operations are analysis functions; only the site agreement lemmas identify
them with decoded IEEE execution. Signed zero is projected to real zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FP.Adapters.IEEECompletion
open NumericalAdapters FP.IEEE FP.IEEE.Interchange

def Strong (F : Format) (x : ℝ) : Prop := F.Safe x ∨ F.Representable x

theorem strong_relative (F : Format) {x : ℝ} (h : Strong F x) :
    FP.RelativeError F.unitRoundoff x (F.roundFinite x) := by
  rcases h with h | h
  · exact F.roundFinite_relativeError h
  · exact exact_relative F.unitRoundoff_pos.le (F.roundFinite_exact h)

theorem strong_noOverflow (F : Format) {x : ℝ} (h : Strong F x) :
    |x| < F.overflowThreshold := by
  rcases h with h | h
  · rcases h with rfl | h
    · simpa using F.overflowThreshold_pos
    · exact h.2
  · have hb := Software.representable_le_max F x h
    have ht := (formatParameters F).maxFinite_lt_overflowThreshold
    rw [formatParameters_maxFinite,formatParameters_threshold] at ht
    exact hb.trans_lt ht

def round (F : Format) : ℝ → ℝ :=
  relativeCompletion id F.roundFinite (Strong F)

def binary (F : Format) (op : BinaryOp) : ℝ → ℝ → ℝ :=
  match op with
  | .add => zeroLeftAddition (fun x y => F.roundFinite (x+y)) (fun x y => Strong F (x+y))
  | .sub => fun x y => round F (x-y)
  | .mul => fun x y => round F (x*y)

def divide (F : Format) (x y : ℝ) : ℝ := round F (x/y)
def sqrt (F : Format) (x : ℝ) : ℝ := round F (Real.sqrt x)

theorem round_relative (F : Format) (x : ℝ) :
    FP.RelativeError F.unitRoundoff x (round F x) :=
  relativeCompletion_error ⟨fun _ h => strong_relative F h⟩ (fun _ => F.unitRoundoff_pos.le) x

theorem binary_relative (F : Format) (op : BinaryOp) (x y : ℝ) :
    FP.RelativeError F.unitRoundoff (Spec.binaryExact op x y) (binary F op x y) := by
  cases op with
  | add => exact zeroLeftAddition_error F.unitRoundoff_pos.le (fun _ _ h => strong_relative F h) x y
  | sub => exact round_relative F (x-y)
  | mul => exact round_relative F (x*y)

theorem divide_relative (F : Format) (x y : ℝ) :
    FP.RelativeError F.unitRoundoff (x/y) (divide F x y) := round_relative F _
theorem sqrt_relative (F : Format) (x : ℝ) :
    FP.RelativeError F.unitRoundoff (Real.sqrt x) (sqrt F x) := round_relative F _

theorem add_zero (F : Format) (y : ℝ) : binary F .add 0 y = y := by
  simpa only [binary] using zeroLeftAddition_zero
    (fun x y => F.roundFinite (x+y)) (fun x y => Strong F (x+y)) y

theorem round_agrees (F : Format) {x : ℝ} (h : Strong F x) :
    round F x = F.roundFinite x := relativeCompletion_agrees (Or.inl h)

theorem binary_agrees (F : Format) (op : BinaryOp) {x y : ℝ}
    (hz : op = .add → x = 0 → F.Representable y)
    (h : Strong F (Spec.binaryExact op x y)) :
    binary F op x y = F.roundFinite (Spec.binaryExact op x y) := by
  cases op with
  | add =>
      dsimp only [binary,Spec.binaryExact]
      apply zeroLeftAddition_agrees
      · intro hx
        simpa [hx] using F.roundFinite_exact (hz rfl hx)
      · exact Or.inl h
  | sub => exact round_agrees F h
  | mul => exact round_agrees F h

theorem decode_representable (I : Interchange) [I.Valid] {a : I.Word} {x : ℝ}
    (ha : I.decode? a = some x) : I.format.Representable x := by
  have hqa := Datum.toRat?_decode I a
  rw [ha] at hqa
  obtain ⟨q,haq,rfl⟩ := Option.map_eq_some_iff.mp hqa
  exact Software.rat_representable_of_decode I a q haq

/-- Public projection for all three binary operations; finite decoder
witnesses discharge the rational-input premises of the software refinement. -/
theorem binary_rounding (I : Interchange) [I.Valid] (op : BinaryOp)
    {a b : I.Word} {x y : ℝ} (ha : I.decode? a = some x) (hb : I.decode? b = some y) :
    I.decode? (Software.binary I op .nearestEven a b).value =
      I.format.round? (Spec.binaryExact op x y) := by
  have hqa := Datum.toRat?_decode I a
  have hqb := Datum.toRat?_decode I b
  rw [ha] at hqa
  rw [hb] at hqb
  obtain ⟨qa,haq,rfl⟩ := Option.map_eq_some_iff.mp hqa
  obtain ⟨qb,hbq,rfl⟩ := Option.map_eq_some_iff.mp hqb
  exact Software.binary_even_cast I op a b qa qb haq hbq

theorem binary_realizes (I : Interchange) [I.Valid] (op : BinaryOp)
    {a b : I.Word} {x y : ℝ} (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (h : Strong I.format (Spec.binaryExact op x y)) :
    I.decode? (Software.binary I op .nearestEven a b).value = some (binary I.format op x y) := by
  rw [binary_rounding I op ha hb,Format.round?,if_pos (strong_noOverflow I.format h)]
  exact congrArg some (binary_agrees I.format op (fun _ _ => decode_representable I hb) h).symm

theorem binary_mixed (I : Interchange) [I.Valid] (op : BinaryOp)
    {a b : I.Word} {x y : ℝ} (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (h : |Spec.binaryExact op x y| < I.format.overflowThreshold) :
    ∃ z, I.decode? (Software.binary I op .nearestEven a b).value = some z ∧
      FP.MixedError I.format.unitRoundoff (I.format.minSubnormal/2) (Spec.binaryExact op x y) z :=
  ⟨_,(binary_rounding I op ha hb).trans (if_pos h),I.format.roundFinite_mixed_error _⟩

theorem divide_rounding (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ} (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hy : y ≠ 0) :
    I.decode? (Software.div I .nearestEven a b).value = I.format.round? (x/y) := by
  have hqa := Datum.toRat?_decode I a
  have hqb := Datum.toRat?_decode I b
  rw [ha] at hqa
  rw [hb] at hqb
  obtain ⟨qa,haq,rfl⟩ := Option.map_eq_some_iff.mp hqa
  obtain ⟨qb,hbq,rfl⟩ := Option.map_eq_some_iff.mp hqb
  exact Software.mixedDiv_even_cast I I I a b qa qb haq hbq (by exact_mod_cast hy)

theorem divide_realizes (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ} (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hy : y ≠ 0) (h : Strong I.format (x/y)) :
    I.decode? (Software.div I .nearestEven a b).value = some (divide I.format x y) := by
  rw [divide_rounding I ha hb hy,Format.round?,if_pos (strong_noOverflow I.format h)]
  exact congrArg some (round_agrees I.format h).symm

theorem divide_mixed (I : Interchange) [I.Valid]
    {a b : I.Word} {x y : ℝ} (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hy : y ≠ 0) (h : |x/y| < I.format.overflowThreshold) :
    ∃ z, I.decode? (Software.div I .nearestEven a b).value = some z ∧
      FP.MixedError I.format.unitRoundoff (I.format.minSubnormal/2) (x/y) z :=
  ⟨_,(divide_rounding I ha hb hy).trans (if_pos h),I.format.roundFinite_mixed_error _⟩

theorem sqrt_positive_realizes (I : Interchange) [I.Valid]
    (a : I.Word) (q : ℚ) (ha : (Datum.decode I a).toRat? = some q) (hq : 0 < q)
    (ho : Software.sqrtOverflow I.format .nearestEven q = false)
    (h : Strong I.format (Real.sqrt (q:ℝ))) :
    I.decode? (Software.sqrt I .nearestEven a).value = some (sqrt I.format (q:ℝ)) := by
  rw [Software.sqrt,Software.mixedSqrt_positive I I .nearestEven a q ha hq]
  have hr := (Software.roundSqrt_spec I .nearestEven q hq.le).finite
    (by simpa [← Software.sqrtOverflow_spec I.format .nearestEven q hq.le] using ho)
  exact hr.trans (congrArg some (round_agrees I.format h).symm)

theorem sqrt_zero_realizes (I : Interchange) [I.Valid] (sign : Bool) :
    I.decode? (Software.sqrt I .nearestEven (Datum.zero sign).encode).value =
      some (sqrt I.format 0) := by
  rw [Software.sqrt,Software.mixedSqrt_zero I I .nearestEven sign,← Datum.toRat?_decode]
  simp [Result.pure,sqrt,round,relativeCompletion,Strong,Format.Safe]

theorem binary32_package :
    (∀ op x y, FP.RelativeError binary32.unitRoundoff
      (Spec.binaryExact op x y) (binary binary32 op x y)) ∧
    (∀ y, binary binary32 .add 0 y = y) ∧
    (∀ x y, FP.RelativeError binary32.unitRoundoff (x/y) (divide binary32 x y)) ∧
    (∀ x, FP.RelativeError binary32.unitRoundoff (Real.sqrt x) (sqrt binary32 x)) :=
  ⟨binary_relative binary32,add_zero binary32,divide_relative binary32,sqrt_relative binary32⟩

theorem binary64_package :
    (∀ op x y, FP.RelativeError binary64.unitRoundoff
      (Spec.binaryExact op x y) (binary binary64 op x y)) ∧
    (∀ y, binary binary64 .add 0 y = y) ∧
    (∀ x y, FP.RelativeError binary64.unitRoundoff (x/y) (divide binary64 x y)) ∧
    (∀ x, FP.RelativeError binary64.unitRoundoff (Real.sqrt x) (sqrt binary64 x)) :=
  ⟨binary_relative binary64,add_zero binary64,divide_relative binary64,sqrt_relative binary64⟩

end FP.Adapters.IEEECompletion

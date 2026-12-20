import FP.Adapters.IEEENearest
import NumericalAdapters.Modes

/-! Actual IEEE rounding providers for the four-mode numerical vocabulary.
The upper-range guard belongs to execution, independently of the real error law.
Zero is exact; gradual underflow keeps its additive term. -/
noncomputable section
namespace FP.Adapters.IEEEModes
open FP.IEEE NumericalAdapters

def toIEEE : FourMode → RoundingMode
  | .nearestEven => .nearestEven
  | .towardZero => .towardZero
  | .towardPositive => .towardPositive
  | .towardNegative => .towardNegative

theorem toIEEE_injective : Function.Injective toIEEE := by
  intro a b h
  cases a <;> cases b <;> simp_all [toIEEE]

theorem not_nearestAway (m : FourMode) : toIEEE m ≠ .nearestAway := by
  cases m <;> decide

def round (F : Format) (m : FourMode) (x : ℝ) : ℝ :=
  Spec.roundWithMode F (toIEEE m) x

@[simp] theorem round_zero (F : Format) (m : FourMode) : round F m 0 = 0 := by
  simp [round, Spec.roundWithMode]

/-- A positive budget quantum at zero, where the result is exact. Away from
zero it is the original format quantum, with no change of execution semantics. -/
def effectiveQuantum (F : Format) (x : ℝ) : ℝ :=
  if x = 0 then F.minSubnormal else F.quantum x

theorem half_envelope (F : Format) (x : ℝ) :
    effectiveQuantum F x / 2 ≤ F.unitRoundoff * |x| + F.minSubnormal / 2 := by
  by_cases hz : x = 0
  · simp [effectiveQuantum, hz]
  rw [effectiveQuantum, if_neg hz]
  by_cases hn : F.minNormal ≤ |x|
  · have h := F.half_quantum_le_relative hn
    have he : 0 ≤ F.minSubnormal := by unfold Format.minSubnormal; positivity
    linarith
  · have hl : Int.log 2 |x| < F.emin :=
      (Int.lt_zpow_iff_log_lt (by norm_num) (abs_pos.mpr hz)).mp (lt_of_not_ge hn)
    have hq : F.quantum x = F.minSubnormal := by
      simp [Format.quantum, Format.quantumExponent, max_eq_left hl.le, Format.minSubnormal]
    rw [hq]
    have hu := mul_nonneg F.unitRoundoff_pos.le (abs_nonneg x)
    linarith

theorem nearest_error (F : Format) (x : ℝ) :
    |round F .nearestEven x - x| ≤ effectiveQuantum F x / 2 := by
  by_cases hz : x = 0
  · subst x
    simpa [effectiveQuantum] using (show (0 : ℝ) ≤ F.minSubnormal / 2 by
      unfold Format.minSubnormal; positivity)
  · simpa [round, toIEEE, Spec.roundWithMode_even, effectiveQuantum, hz] using
      F.roundFinite_abs_error x

theorem mode_error_lt_quantum (F : Format) (m : FourMode) (x : ℝ) :
    |round F m x - x| < effectiveQuantum F x := by
  by_cases hz : x = 0
  · subst x
    simpa [effectiveQuantum] using (show (0 : ℝ) < F.minSubnormal by
      unfold Format.minSubnormal; positivity)
  · simpa [round, effectiveQuantum, hz] using
      Spec.roundWithMode_error_lt_quantum F (toIEEE m) x

theorem mixed_quantum {ι : Type*} (F : Format) (exact : ι → ℝ) (guard : ι → Prop) :
    ModeQuantumOn exact (fun m i => round F m (exact i)) guard
      (fun i => effectiveQuantum F (exact i)) F.unitRoundoff (F.minSubnormal / 2) where
  halfEnvelope := fun i _ => half_envelope F (exact i)
  nearest := fun i _ => nearest_error F (exact i)
  directed := fun m _ i _ => mode_error_lt_quantum F m (exact i)

theorem normal_quantum {ι : Type*} (F : Format) (exact : ι → ℝ) (guard : ι → Prop)
    (hn : ∀ i, guard i → F.minNormal ≤ |exact i|) :
    ModeQuantumOn exact (fun m i => round F m (exact i)) guard
      (fun i => F.quantum (exact i)) F.unitRoundoff 0 where
  halfEnvelope := fun i hi => by simpa using F.half_quantum_le_relative (hn i hi)
  nearest := fun i _ => F.roundFinite_abs_error (exact i)
  directed := fun m _ i _ => Spec.roundWithMode_error_lt_quantum F (toIEEE m) (exact i)

theorem relative_error (F : Format) (m : FourMode) (x : ℝ)
    (hx : x = 0 ∨ F.minNormal ≤ |x|) :
    |round F m x - x| ≤ (m.multiplier * F.unitRoundoff) * |x| := by
  rcases hx with rfl | hn
  · simp
  · exact (normal_quantum F id (fun z => F.minNormal ≤ |z|) (fun _ h => h)).relative_bound m hn

theorem realizes (I : Interchange) [I.Valid] (m : FourMode) (q : ℚ) (sign : Bool)
    (ho : ¬ Spec.OverflowWithMode I.format (toIEEE m) (q : ℝ)) :
    I.decode? (Software.roundWithMode I (toIEEE m) q sign).value =
      some (round I.format m (q : ℝ)) :=
  (Software.roundWithMode_spec I (toIEEE m) q sign).finite ho

theorem realizes_on (I : Interchange) [I.Valid] (sign : Bool) (m : FourMode) :
    OperationRealizesOn (fun q : ℚ => (Software.roundWithMode I (toIEEE m) q sign).value)
      I.decode? (fun q => round I.format m (q : ℝ))
      (fun q => |q| ≤ Software.maxFinite I.format) where
  value := fun q hq => realizes I m q sign (by
    intro ho
    have hb := Software.noOverflow_of_abs_le_max I.format (toIEEE m) q hq
    have ht := (Software.overflowWithMode_spec I.format (toIEEE m) q).mpr ho
    simp [hb] at ht)

theorem execution_mixed (I : Interchange) [I.Valid] (sign : Bool) (m : FourMode)
    (q : ℚ) (hq : |q| ≤ Software.maxFinite I.format) :
    ∃ y, I.decode? (Software.roundWithMode I (toIEEE m) q sign).value = some y ∧
      |y - (q : ℝ)| ≤ (m.multiplier * I.format.unitRoundoff) * |(q : ℝ)| +
        m.multiplier * (I.format.minSubnormal / 2) :=
  (mixed_quantum I.format (fun q : ℚ => (q : ℝ))
    (fun q => |q| ≤ Software.maxFinite I.format)).execution
    (execute := fun mode (q : ℚ) => (Software.roundWithMode I (toIEEE mode) q sign).value)
    (decode := I.decode?) m (realizes_on I sign m) hq

theorem execution_relative (I : Interchange) [I.Valid] (sign : Bool) (m : FourMode)
    (q : ℚ) (hq : |q| ≤ Software.maxFinite I.format)
    (hn : (q : ℝ) = 0 ∨ I.format.minNormal ≤ |(q : ℝ)|) :
    ∃ y, I.decode? (Software.roundWithMode I (toIEEE m) q sign).value = some y ∧
      |y - (q : ℝ)| ≤ (m.multiplier * I.format.unitRoundoff) * |(q : ℝ)| :=
  ⟨round I.format m (q : ℝ), (realizes_on I sign m).value q hq,
    relative_error I.format m (q : ℝ) hn⟩

theorem execution_directed_strict (I : Interchange) [I.Valid] (sign : Bool)
    {m : FourMode} (hm : m ≠ .nearestEven) (q : ℚ)
    (hq : |q| ≤ Software.maxFinite I.format) :
    ∃ y, I.decode? (Software.roundWithMode I (toIEEE m) q sign).value = some y ∧
      |y - (q : ℝ)| < (2 * I.format.unitRoundoff) * |(q : ℝ)| + I.format.minSubnormal := by
  refine ⟨round I.format m (q : ℝ), (realizes_on I sign m).value q hq, ?_⟩
  have h := (mixed_quantum I.format (fun q : ℚ => (q : ℝ))
    (fun q => |q| ≤ Software.maxFinite I.format)).directed_lt hm hq
  nlinarith

end FP.Adapters.IEEEModes

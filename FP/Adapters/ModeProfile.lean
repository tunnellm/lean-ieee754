import FP.Adapters.IEEEModes
import NumericalAdapters.ModeSelection

/-! All five deterministic choices. Budgets apply to the unbounded real
model. Using them on stored words additionally requires a range proof. -/
namespace FP.Adapters.ModeProfile
open FP.IEEE NumericalAdapters

def toIEEE : Mode → RoundingMode
  | .nearestEven => .nearestEven
  | .nearestAway => .nearestAway
  | .towardZero => .towardZero
  | .towardPositive => .towardPositive
  | .towardNegative => .towardNegative

theorem legacy (m : FourMode) : toIEEE m.promote = IEEEModes.toIEEE m := by cases m <;> rfl

theorem bijective : Function.Bijective toIEEE := by
  constructor
  · intro a b h
    cases a <;> cases b <;> simp_all [toIEEE]
  · intro m
    cases m
    all_goals first | exact ⟨.nearestEven, rfl⟩ | exact ⟨.nearestAway, rfl⟩ |
      exact ⟨.towardPositive, rfl⟩ | exact ⟨.towardNegative, rfl⟩ | exact ⟨.towardZero, rfl⟩

noncomputable section

def factor : Mode → ℝ
  | .nearestEven | .nearestAway => 1
  | _ => 2

def u (F : Format) (m : Mode) := factor m * F.unitRoundoff
def eta (F : Format) (m : Mode) := factor m * (F.minSubnormal / 2)
def round (F : Format) (m : Mode) := Spec.roundWithMode F (toIEEE m)
def InRange (F : Format) (m : Mode) (x : ℝ) := ¬ Spec.OverflowWithMode F (toIEEE m) x
def Strong (F : Format) (x : ℝ) := x = 0 ∨ F.minNormal ≤ |x|

theorem factor_pos (m : Mode) : 0 < factor m := by cases m <;> norm_num [factor]
theorem u_pos (F : Format) (m : Mode) : 0 < u F m := mul_pos (factor_pos m) F.unitRoundoff_pos
theorem eta_pos (F : Format) (m : Mode) : 0 < eta F m :=
  mul_pos (factor_pos m) (by unfold Format.minSubnormal; positivity)

@[simp] theorem zero (F : Format) (m : Mode) : round F m 0 = 0 := by
  simp [round, Spec.roundWithMode]

theorem nearestEven (F : Format) : round F .nearestEven = F.roundFinite := rfl

theorem exact_round (F : Format) (m : Mode) {x : ℝ} (h : F.Representable x) :
    round F m x = x := by
  have he : (Spec.roundInteger .nearestEven (x / F.quantum x) : ℝ) * F.quantum x = x :=
    F.roundFinite_exact h
  have hi := (eq_div_iff (F.quantum_pos x).ne').mpr he
  unfold round Spec.roundWithMode
  rw [← hi, Spec.roundInteger_intCast]
  exact he

theorem nearest_quantum (F : Format) (m : Mode) (x : ℝ)
    (hm : m = .nearestEven ∨ m = .nearestAway) :
    |round F m x - x| ≤ F.quantum x / 2 := by
  have hp := F.quantum_pos x
  have hi : |round F m x - x| =
      |(Spec.roundInteger (toIEEE m) (x / F.quantum x) : ℝ) - x / F.quantum x| * F.quantum x := by
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    unfold round Spec.roundWithMode
    congr 1
    field_simp
  rw [hi]
  have he := Spec.roundInteger_nearest_error (toIEEE m)
    (by rcases hm with rfl | rfl <;> simp [toIEEE]) (x / F.quantum x)
  exact (mul_le_mul_of_nonneg_right he hp.le).trans (by linarith)

theorem quantum (F : Format) (m : Mode) (x : ℝ) :
    |round F m x - x| ≤ factor m * (IEEEModes.effectiveQuantum F x / 2) := by
  by_cases hz : x = 0
  · subst x
    simpa [IEEEModes.effectiveQuantum, eta] using (eta_pos F m).le
  rw [IEEEModes.effectiveQuantum, if_neg hz]
  by_cases hn : m = .nearestEven ∨ m = .nearestAway
  · have hf : factor m = 1 := by rcases hn with rfl | rfl <;> rfl
    rw [hf, one_mul]
    exact nearest_quantum F m x hn
  · have hf : factor m = 2 := by cases m <;> simp_all [factor]
    rw [hf, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (Spec.roundWithMode_error_lt_quantum F (toIEEE m) x).le

theorem mixed (F : Format) (m : Mode) (x : ℝ) :
    Error.MixedError (u F m) (eta F m) x (round F m x) := by
  refine (quantum F m x).trans ?_
  simpa only [mul_add, ← mul_assoc, u, eta] using
    mul_le_mul_of_nonneg_left (IEEEModes.half_envelope F x) (factor_pos m).le

theorem relative (F : Format) (m : Mode) {x : ℝ} (h : Strong F x) :
    Error.RelativeError (u F m) x (round F m x) := by
  apply Error.relativeError_of_abs (u_pos F m).le
  by_cases hz : x = 0
  · simp [hz]
  refine (quantum F m x).trans ?_
  rw [IEEEModes.effectiveQuantum, if_neg hz, u, mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.half_quantum_le_relative (h.resolve_left hz)) (factor_pos m).le

theorem directed (F : Format) (x : ℝ) :
    round F .towardNegative x ≤ x ∧ x ≤ round F .towardPositive x ∧
    round F .towardZero x =
      if x < 0 then round F .towardPositive x else round F .towardNegative x := by
  refine ⟨Spec.roundWithMode_down F x, Spec.roundWithMode_up F x, ?_⟩
  simp only [round, toIEEE, Spec.roundWithMode, Spec.roundInteger,
    div_lt_iff₀ (F.quantum_pos x), zero_mul]
  split <;> rfl

end
end FP.Adapters.ModeProfile

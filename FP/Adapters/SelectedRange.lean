import FP.Adapters.Arithmetic
import FP.Range.Affine
import NumericalAdapters.FusedRange
import NumericalAdapters.HornerExecution

/-! Rational checks use the selected mode's budgets. The sufficient
threshold 2^emax is common to all modes. The resulting guard is the
actual mode-dependent overflow predicate. Rejection is inconclusive. -/
namespace FP.Adapters.Selected.Horner
open FP.IEEE FP.Range NumericalAdapters ModeProfile

def multiplier : Mode → ℚ
  | .nearestEven | .nearestAway => 1
  | _ => 2

def params (F : Format) (m : Mode) : Params :=
  ⟨multiplier m * (Params.ofFormat F).u, multiplier m * (Params.ofFormat F).ε, 2^F.emax⟩

theorem cast_factor (m : Mode) : (multiplier m : ℝ) = factor m := by
  cases m <;> norm_num [multiplier, factor]

@[simp] theorem cast_u (F : Format) (m : Mode) : ((params F m).u : ℝ) = u F m := by
  simp [params, cast_factor, u]

@[simp] theorem cast_eta (F : Format) (m : Mode) : ((params F m).ε : ℝ) = eta F m := by
  simp [params, cast_factor, eta]

theorem nonneg (F : Format) (m : Mode) : 0 ≤ (params F m).u := by
  exact_mod_cast (show (0 : ℝ) ≤ ((params F m).u : ℝ) by rw [cast_u]; exact (u_pos _ _).le)

theorem cover (F : Format) (m : Mode) {x : ℝ} (hx : |x| < ((params F m).threshold : ℝ)) :
    InRange F m x := by
  have hb : (2 : ℝ)^F.emax ≤ F.maxFinite := by
    rw [← Software.maxFinite_cast]
    have h : (((2 : ℚ)^F.emax : ℚ) : ℝ) ≤ (Software.maxFinite F : ℝ) :=
      Rat.cast_le.mpr (Software.pow_emax_le_maxFinite F)
    simpa using h
  simp only [params, Rat.cast_zpow, Rat.cast_ofNat] at hx
  apply not_lt.mpr
  by_cases hz : x = 0
  · subst x
    simp [Spec.precisionRoundWithMode]
    exact le_trans (by positivity) hb
  have hl := (Int.lt_zpow_iff_log_lt (by norm_num) (abs_pos.mpr hz)).mp hx
  let q := (2 : ℝ)^(Int.log 2 |x| - F.fractionBits)
  have hp : 0 < q := by unfold q; positivity
  have hs : (2 : ℝ)^(F.fractionBits + 1) * q = (2 : ℝ)^(Int.log 2 |x| + 1) := by
    unfold q
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  have hi : |x/q| < (2 : ℝ)^(F.fractionBits + 1) := by
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp, hs]
    exact Int.lt_zpow_succ_log_self (by norm_num) |x|
  have hm := Spec.roundInteger_abs_le (toIEEE m) (x/q) (2^(F.fractionBits + 1))
    (by exact_mod_cast hi)
  have hr : |(Spec.roundInteger (toIEEE m) (x/q) : ℝ)| ≤ (2 : ℝ)^(F.fractionBits + 1) := by
    exact_mod_cast hm
  change |(Spec.roundInteger (toIEEE m) (x/q) : ℝ) * q| ≤ _
  rw [abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right hr hp.le).trans ?_
  rw [hs]
  exact (zpow_le_zpow_right₀ (by norm_num) (Int.add_one_le_of_lt hl)).trans hb

theorem check (F : Format) (m : Mode) {A J : Interval} {x : ℝ}
    (hx : A.Contains x) (hc : checkRound (params F m) A = some J) :
    InRange F m x ∧ J.Contains (ModeProfile.round F m x) := by
  have h := checkRound_of_error (round := ModeProfile.round F m) (nonneg F m)
    (fun y _ => by rw [cast_u, cast_eta]; exact ModeProfile.mixed F m y) hx hc
  exact ⟨cover _ _ h.1, h.2⟩

end FP.Adapters.Selected.Horner

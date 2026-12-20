import NumericalAdapters.FusedRange

noncomputable section
namespace NumericalAdapters.FusedRangeTests
open FP.Range NumericalAdapters.Error NumericalAdapters.FusedRange NumericalAdapters.Providers
open NumericalAdapters.HornerAnalysis (majorant polynomial)

private def p : Params := ⟨1 / 8, 1 / 2, 10⟩

private def point (x : ℚ) : Interval := ⟨x, x⟩

/-- A toy provider that uses the full additive allowance at each site. -/
private def shifted : Ternary (some : ℝ → Option ℝ) where
  model := fun i => Spec.fma i + 1 / 2
  guard := fun i => |Spec.fma i| < 10
  run := fun i => Spec.fma i + 1 / 2
  realizes := by
    rintro ⟨a, b, c⟩ ⟨x, y, z⟩ h _
    simp only [TripleRep, PairRep, ScalarRep, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

private theorem nonneg_u : 0 ≤ p.u := by decide +kernel

private theorem shifted_mixed : Profiles.MixedProfile Spec.fma shifted.model shifted.guard
    (fun _ => (p.u : ℝ)) (fun _ => (p.ε : ℝ)) := by
  constructor
  intro i _
  change |Spec.fma i + 1 / 2 - Spec.fma i| ≤ (p.u : ℝ) * |Spec.fma i| + (p.ε : ℝ)
  rw [show Spec.fma i + 1 / 2 - Spec.fma i = 1 / 2 by ring]
  norm_num [p, abs_of_nonneg]

private theorem shifted_cover (i : ℝ × ℝ × ℝ) (hi : |Spec.fma i| < (p.threshold : ℝ)) :
    shifted.guard i := by
  simpa [p, shifted] using hi

-- No FMA site is visited, even when the leading coefficient exceeds the threshold.
example : checkFold p (point 2) (point 20) [] = some (point 20) := by decide +kernel

-- The first rounded enclosure is [5/4, 11/4]. The second site uses this enclosure.
private theorem two_steps_checked :
    checkFold p (point 2) (point 1) [point 0, point (-1)] = some ⟨7 / 16, 89 / 16⟩ := by
  decide +kernel

example : ∃ r, some (FusedHorner.execution shifted 2 1 [0, -1]) = some r ∧
    (⟨7 / 16, 89 / 16⟩ : Interval).Contains r ∧
    |r - Polynomial.eval 2 (polynomial 1 [0, -1])| ≤
      gamma (p.u : ℝ) 2 * majorant 2 1 [0, -1] +
        FusedHorner.residual (p.u : ℝ) (p.ε : ℝ) 2 2 := by
  have hcoeffs : List.Forall₂ Interval.Contains [point 0, point (-1)] [0, -1] :=
    .cons (by norm_num [Interval.Contains, point])
      (.cons (by norm_num [Interval.Contains, point]) .nil)
  have hrep : ListRep (some : ℝ → Option ℝ) [0, -1] [0, -1] := .cons rfl (.cons rfl .nil)
  exact checked_execution_gamma shifted nonneg_u shifted_mixed shifted_cover rfl rfl hrep
    (by norm_num [Interval.Contains, point]) (by norm_num [Interval.Contains, point])
    hcoeffs two_steps_checked (by norm_num [p])

-- The product alone exceeds the threshold. The exact fused expression cancels to zero.
private theorem cancellation_checked :
    checkStep p (point 8) (point 2) (point (-16)) = some ⟨-1 / 2, 1 / 2⟩ := by
  decide +kernel

example : p.threshold < ((point 8).mul (point 2)).radius := by decide +kernel

example : shifted.guard (8, 2, -16) ∧
    (⟨-1 / 2, 1 / 2⟩ : Interval).Contains (shifted.model (8, 2, -16)) :=
  checkStep_sound nonneg_u shifted_mixed shifted_cover
    (by norm_num [Interval.Contains, point]) (by norm_num [Interval.Contains, point])
    (by norm_num [Interval.Contains, point]) cancellation_checked

-- The exact fused expression equals the threshold, so this fold is rejected.
example : checkFold p (point 2) (point 5) [point 0] = none := by decide +kernel

end NumericalAdapters.FusedRangeTests

/-- info: 'NumericalAdapters.FusedRange.checkStep_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FusedRange.checkStep_sound

/-- info: 'NumericalAdapters.FusedRange.checkFold_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FusedRange.checkFold_sound

/-- info: 'NumericalAdapters.FusedRange.checked_execution_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FusedRange.checked_execution_gamma

import NumericalAdapters.FusedHorner

noncomputable section
namespace NumericalAdapters.FusedHornerTests
open NumericalAdapters.Error NumericalAdapters.FusedHorner NumericalAdapters.Providers
open NumericalAdapters.HornerAnalysis (majorant polynomial)

/-- A toy provider with a nonzero absolute error, for testing the fold contracts. -/
private def shifted : Ternary (some : ℝ → Option ℝ) where
  model := fun i => Spec.fma i + 1
  guard := fun i => 0 ≤ i.1
  run := fun i => Spec.fma i + 1
  realizes := by
    rintro ⟨a, b, c⟩ ⟨x, y, z⟩ h _
    simp only [TripleRep, PairRep, ScalarRep, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

private theorem shifted_mixed : Profiles.MixedProfile Spec.fma shifted.model shifted.guard
    (fun _ => (1 / 2 : ℝ)) (fun _ => 1) := by
  constructor
  intro i _
  change |Spec.fma i + 1 - Spec.fma i| ≤ (1 / 2) * |Spec.fma i| + 1
  rw [show Spec.fma i + 1 - Spec.fma i = 1 by ring, abs_one]
  exact le_add_of_nonneg_left (by positivity)

-- The negative leading coefficient would fail the provider guard at a visited site.
example (x : ℝ) : some (execution shifted x (-2) []) = some (-2) :=
  execution_refines shifted rfl rfl .nil trivial

-- Exact cancellation leaves the additive allowance. The budget 1/2 meets the
-- gamma size condition for this single site.
example : execution shifted 3 2 [-6] = 1 ∧
    |execution shifted 3 2 [-6] - Polynomial.eval 3 (polynomial 2 [-6])| ≤
      gamma (1 / 2) 1 * majorant 3 2 [-6] + 1 := by
  obtain ⟨r, hr, he⟩ := mixed_execution_gamma shifted (by norm_num) shifted_mixed
    (t := 3) (a := 2) (x := 3) (s := 2) (cs := [-6]) (bs := [-6]) rfl rfl
    (.cons rfl .nil) (by norm_num [sites, FoldGuards, shifted]) (by norm_num)
  injection hr with hr
  refine ⟨?_, ?_⟩
  · norm_num [execution, shifted, Spec.fma]
  · simpa [← hr, FusedHorner.residual, geomWeight_succ] using he

-- The exact first step would fail the second guard. Fused feedback is positive.
example : sites shifted.model shifted.guard 1 0 [-(1 / 2), 0] ∧
    ¬ shifted.guard (-(1 / 2), 1, 0) := by
  norm_num [sites, FoldGuards, shifted, Spec.fma]

end NumericalAdapters.FusedHornerTests

/-- info: 'NumericalAdapters.FusedHorner.execution_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FusedHorner.execution_refines

/-- info: 'NumericalAdapters.FusedHorner.mixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FusedHorner.mixed_bound

/-- info: 'NumericalAdapters.FusedHorner.mixed_execution_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FusedHorner.mixed_execution_gamma

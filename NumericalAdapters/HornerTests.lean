import NumericalAdapters.HornerExecution

noncomputable section
namespace NumericalAdapters.HornerTests
open NumericalAdapters.HornerAnalysis NumericalAdapters.Error

/-- Independent operation and representation suppliers use the same polynomial proof. -/
theorem mixed_consumer {α : Type*} {exec : ScalarExecution α}
    {m : ScalarModel} {g : ScalarGuards} {u etaAdd etaMul : ℝ}
    (hu : 0 ≤ u) (hr : RealizesOn exec m g)
    (he : MixedContracts m g u etaAdd u etaMul)
    {t a : α} {x s : ℝ} {cs : List α} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hg : sites m g x s bs)
    (hsize : ((2 * bs.length : ℕ) : ℝ) * u < 1) :
    ∃ r, exec.decode (execution exec t a cs) = some r ∧
      |r - Polynomial.eval x (polynomial s bs)| ≤
        gamma u (2 * bs.length) * majorant x s bs +
          residual u etaAdd etaMul x bs.length :=
  mixed_execution_gamma hu hr he ht ha hc hg hsize

theorem relative_consumer {α : Type*} {exec : ScalarExecution α}
    {m : ScalarModel} {g : ScalarGuards} {u : ℝ}
    (hu : 0 ≤ u) (hr : RealizesOn exec m g) (he : RelativeContracts m g u u)
    {t a : α} {x s : ℝ} {cs : List α} {bs : List ℝ}
    (ht : exec.decode t = some x) (ha : exec.decode a = some s)
    (hc : ListRep exec.decode cs bs) (hg : sites m g x s bs)
    (hsize : ((2 * bs.length : ℕ) : ℝ) * u < 1) :
    ∃ r, exec.decode (execution exec t a cs) = some r ∧
      |r - Polynomial.eval x (polynomial s bs)| ≤
        gamma u (2 * bs.length) * majorant x s bs :=
  relative_execution_gamma hu hr he ht ha hc hg hsize

end NumericalAdapters.HornerTests

/-- info: 'NumericalAdapters.HornerAnalysis.mixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HornerAnalysis.mixed_bound

/-- info: 'NumericalAdapters.HornerAnalysis.relative_gamma_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HornerAnalysis.relative_gamma_bound

/-- info: 'NumericalAdapters.HornerAnalysis.mixed_execution_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HornerAnalysis.mixed_execution_gamma

/-- info: 'NumericalAdapters.HornerAnalysis.relative_execution_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HornerAnalysis.relative_execution_gamma

/-- info: 'NumericalAdapters.HornerTests.mixed_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HornerTests.mixed_consumer

/-- info: 'NumericalAdapters.HornerTests.relative_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HornerTests.relative_consumer

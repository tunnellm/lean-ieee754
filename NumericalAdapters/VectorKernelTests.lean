import NumericalAdapters.VectorKernels

noncomputable section
namespace NumericalAdapters.VectorKernelTests
open VectorKernels Providers Profiles Error Reduction
open scoped BigOperators

/-- Compose dot, sqrt and the final divisions; no final vector error is assumed. -/
theorem normalized_vector {F : Type} {exec : ScalarExecution F} {model : ScalarModel}
    {guards : ScalarGuards} {ua ea um em ur er mu margin : ℝ}
    (hr : RealizesOn exec model guards) (he : MixedContracts model guards ua ea um em)
    (sqrt : Unary exec.decode)
    (hsqrt : MixedProfile Real.sqrt sqrt.model sqrt.guard (fun _ => ur) (fun _ => er))
    (div : Binary exec.decode) (ud ed : ℝ × ℝ → ℝ)
    (hdiv : MixedProfile Spec.div div.model div.guard ud ed)
    {zero : F} (hz : exec.decode zero = some 0) (n : ℕ) (a : Fin n → F) (x : Fin n → ℝ)
    (hx : FunctionRep exec.decode a x) (hg : DotGuards model guards n x x)
    (groot : sqrt.guard (sequentialDot 0 model.add model.mul n x x))
    (hmu : 0 < mu) (hs : mu^2 ≤ sequentialDot 0 model.add model.mul n x x)
    (hq : mu^2 ≤ ∑ i, x i*x i) (hm : 0 < margin)
    (hl : margin ≤ |sqrt.model (sequentialDot 0 model.add model.mul n x x)|)
    (gd : ∀ i, div.guard (x i,sqrt.model (sequentialDot 0 model.add model.mul n x x))) :
    let s := sequentialDot 0 model.add model.mul n x x
    let norm := Real.sqrt (∑ i, x i*x i)
    let e := ur*|Real.sqrt s| + er + dotBudget model ua ea um em n x x/(2*mu)
    ∃ z : Fin n → ℝ,
      FunctionRep exec.decode (fun i => div.run
        (a i,normRun zero exec.add exec.mul sqrt.run n a)) z ∧
      (∀ i, |z i-x i/norm| ≤ componentBudget ud ed (x i) norm (sqrt.model s) e margin) ∧
      ‖WithLp.toLp 2 (fun i => z i-x i/norm)‖ ≤
        Real.sqrt (∑ i, componentBudget ud ed (x i) norm (sqrt.model s) e margin ^ 2) := by
  dsimp only
  obtain ⟨hread,herror⟩ := norm_execution hr he sqrt hsqrt hz n a x hx hg groot hmu hs hq
  have positive : 0 < ∑ i, x i*x i := lt_of_lt_of_le (sq_pos_of_pos hmu) hq
  exact normalization_execution div ud ed hdiv n a x hx _ hread
    (Real.sqrt_pos.mpr positive).ne' hm hl herror gd

theorem relative_dot {F : Type} {exec : ScalarExecution F} {model : ScalarModel}
    {guards : ScalarGuards} {ua um : ℝ} (hr : RealizesOn exec model guards)
    (he : RelativeContracts model guards ua um) {zero : F} (hz : exec.decode zero = some 0)
    (n : ℕ) (a b : Fin n → F) (x y : Fin n → ℝ)
    (hx : FunctionRep exec.decode a x) (hy : FunctionRep exec.decode b y)
    (hg : DotGuards model guards n x y) :
    ∃ s, exec.decode (sequentialDot zero exec.add exec.mul n a b) = some s ∧
      |s-∑ i, x i*y i| ≤ dotBudget model ua 0 um 0 n x y :=
  dot_execution hr (relative_contracts he) hz n a b x y hx hy hg

/-- A uniform cap on the derived component budgets gives the dimension factor. -/
theorem dimension_factor {n : ℕ} (z x : Fin n → ℝ) (norm : ℝ)
    (ud ed : ℝ × ℝ → ℝ) (computedNorm normError margin radius : ℝ)
    (hr : 0 ≤ radius)
    (h : ∀ i, |z i-x i/norm| ≤ componentBudget ud ed (x i) norm computedNorm normError margin)
    (cap : ∀ i, componentBudget ud ed (x i) norm computedNorm normError margin ≤ radius) :
    ‖WithLp.toLp 2 (fun i => z i-x i/norm)‖ ≤ Real.sqrt (n : ℝ)*radius := by
  simpa using ComponentBudgets.norm_two_uniform (fun i => z i-x i/norm) hr
    (fun i => by simpa using (h i).trans (cap i))

example (model : ScalarModel) (ua ea um em : ℝ) (x y : Fin 0 → ℝ) :
    dotBudget model ua ea um em 0 x y = 0 := rfl

end NumericalAdapters.VectorKernelTests

/-- info: 'NumericalAdapters.VectorKernels.dot_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.VectorKernels.dot_error

/-- info: 'NumericalAdapters.VectorKernelTests.normalized_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.VectorKernelTests.normalized_vector

/-- info: 'NumericalAdapters.VectorKernelTests.relative_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.VectorKernelTests.relative_dot

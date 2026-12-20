import TriangularProof

open NumericalAdapters PortableTriangular
open scoped BigOperators

-- An empty solve makes no operation calls and needs no pivot hypothesis.
example (round : ℝ → ℝ) (P : ℝ → Prop) (A : Fin 0 → Fin 0 → ℝ) (b : Fin 0 → ℝ) :
    LoopGuards round P A b := by intro k hk; omega

-- One row retains its division; it is not replaced by an exact inverse multiply.
example (d b : ℝ) : solveModel id (fun _ _ : Fin 1 => d) (fun _ => b) 0 = b/d := by
  simp [solveModel,solve,trace,Schedule.recurrence,step,row,dot,entry,mask,model]

-- Exact arithmetic is a valid zero-budget instance of the abstract theorem.
example {n : ℕ} (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (upper : ∀ i j, j.val < i.val → A i j = 0) (guards : LoopGuards id (fun _ => True) A b) :
    ∀ i, (∑ j, A i j*solveModel id A b j) = b i := by
  have h := solve_relative_backward (u := 0) (by norm_num)
    (fun z _ => ⟨0,by norm_num,by simp⟩) A b upper guards (by simp)
  obtain ⟨dA,db,heq,hA,hb⟩ := h.zero
  intro i
  have hzA (j) : dA i j = 0 := abs_nonpos_iff.mp (by simpa [Error.gamma] using hA i j)
  have hzb : db i = 0 := abs_nonpos_iff.mp (by simpa [Error.gamma] using hb i)
  simpa only [hzA,hzb,add_zero] using heq i

-- Relative matrix perturbations preserve all structurally zero entries.
example {n : ℕ} {beta : ℝ} {B : Fin n → ℝ} {A : Fin n → Fin n → ℝ}
    {b x : Fin n → ℝ} (h : BackwardError beta B A b x) :
    ∃ dA : Fin n → Fin n → ℝ, ∀ i j, A i j = 0 → dA i j = 0 := by
  obtain ⟨dA,db,rho,heq,hA,hb,hr⟩ := h
  exact ⟨dA,fun i j hz => abs_nonpos_iff.mp (by simpa [hz] using hA i j)⟩

/-- info: 'PortableTriangular.native_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.native_execution
/-- info: 'PortableTriangular.solve_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.solve_residual
/-- info: 'PortableTriangular.backward_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.backward_of_residual
/-- info: 'PortableTriangular.solve_mixed_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.solve_mixed_backward
/-- info: 'PortableTriangular.solve_relative_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.solve_relative_backward
/-- info: 'PortableTriangular.native_mixed_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.native_mixed_backward
/-- info: 'PortableTriangular.native_relative_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.native_relative_backward
/-- info: 'NumericalAdapters.DotAnalysis.roundedDot_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.DotAnalysis.roundedDot_mixed_error
/-- info: 'NumericalAdapters.DotAnalysis.mixedBackwardStable_of_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.DotAnalysis.mixedBackwardStable_of_abs

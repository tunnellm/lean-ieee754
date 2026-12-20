import NumericalAdapters.ConditionedSystems
import NumericalAdapters.StateError

noncomputable section
namespace NumericalAdapters.ConditionedSystems.Tests
open scoped BigOperators InnerProductSpace

/-- A downstream action proof composes its local roundoff and input-propagation
budget with the general correction construction for an arbitrary inner product space. -/
theorem from_action_step {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : V → V) (computed ideal next : V) (gain residual : ℝ)
    (hlocal : ‖next-f computed‖≤residual)
    (hgain : ‖f computed-f ideal‖≤gain*‖computed-ideal‖)
    (rows : ι → V) (b scale : ι → ℝ) (z : ι → ℝ) (hz : z≠0)
    (hbase : ∀ i,⟪rows i,f ideal⟫_ℝ=b i) (hdual : (∑ i,z i • rows i)=f ideal)
    (mu eta : ℝ) (hmu : 0<mu) (hsep : mu≤‖next‖) (heta : 0≤eta) (hscale : ∀ i,0≤scale i)
    (hc1 : ∀ i,‖rows i‖*(gain*‖computed-ideal‖+residual)≤eta*scale i*mu)
    (hc2 : ∀ i,|z i| * (gain*‖computed-ideal‖+residual)≤eta*scale i*dualMass z) :
    ∃ D1 D2 : ι → V,
      (∀ i,⟪rows i+D1 i,next⟫_ℝ=b i) ∧ (∑ i,z i • (rows i+D2 i))=next ∧
      (∀ i,‖D1 i‖≤eta*scale i) ∧ (∀ i,‖D2 i‖≤eta*scale i) := by
  exact ⟨feasibility rows b next,rangeCorrection rows next z,
    conditioned rows b scale (f ideal) next z hbase hdual hz _ mu eta
      (StateError.local_step f computed ideal next hlocal hgain) hmu hsep heta hscale hc1 hc2⟩

-- Both corrections can be nonzero; they enforce different equations.
example : feasibility (fun _ : Fin 1 => (1:ℝ)) (fun _ => 4) 2 0=1 := by
  norm_num [feasibility,inner,Real.norm_eq_abs]
example : rangeCorrection (fun _ : Fin 1 => (1:ℝ)) 2 (fun _ => 4) 0=-(1/2:ℝ) := by
  norm_num [rangeCorrection,dualMass,Fin.sum_univ_succ]

example : ¬ ∃ D : Fin 1 → ℝ,∀ i,⟪(1:ℝ)+D i,(0:ℝ)⟫_ℝ=(1:ℝ) :=
  zero_output_impossible (fun _ => 1) (fun _ => 1) ⟨0,by norm_num⟩
end NumericalAdapters.ConditionedSystems.Tests

/-- info: 'NumericalAdapters.ConditionedSystems.conditioned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ConditionedSystems.conditioned

/-- info: 'NumericalAdapters.ConditionedSystems.Tests.from_action_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ConditionedSystems.Tests.from_action_step

/-- info: 'NumericalAdapters.ConditionedSystems.zero_output_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ConditionedSystems.zero_output_impossible

/-- info: 'NumericalAdapters.ConditionedSystems.qr_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ConditionedSystems.qr_actions

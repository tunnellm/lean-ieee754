import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Conditioned rank-one corrections for a computed vector near an exact
feasible vector in the transpose range. These are mathematical witnesses;
no floating operations, inverse or conditioning estimate is supplied here. -/
noncomputable section
namespace NumericalAdapters.ConditionedSystems
open scoped BigOperators InnerProductSpace
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def dualMass (z : ι → ℝ) : ℝ := ∑ i,z i ^ 2

theorem dualMass_pos {z : ι → ℝ} (hz : z≠0) : 0<dualMass z := by
  have he : ∃ i,z i≠0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i,hi⟩ := he
  exact Finset.sum_pos' (fun j _ => sq_nonneg (z j)) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

def feasibility (rows : ι → V) (b : ι → ℝ) (x : V) (i : ι) : V :=
  ((b i-⟪rows i,x⟫_ℝ)/‖x‖^2) • x

def rangeCorrection (rows : ι → V) (x : V) (z : ι → ℝ) (i : ι) : V :=
  (z i/dualMass z) • (x-∑ j,z j • rows j)

theorem feasibility_equation (rows : ι → V) (b : ι → ℝ) {x : V} (hx : x≠0) (i : ι) :
    ⟪rows i+feasibility rows b x i,x⟫_ℝ=b i := by
  rw [inner_add_left,feasibility,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hn : ‖x‖≠0 := norm_ne_zero_iff.mpr hx
  field_simp
  ring

theorem feasibility_norm (rows : ι → V) (b : ι → ℝ) {x : V} (hx : x≠0) (i : ι) :
    ‖feasibility rows b x i‖=|b i-⟪rows i,x⟫_ℝ|/‖x‖ := by
  rw [feasibility,norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg ‖x‖)]
  have hn : ‖x‖≠0 := norm_ne_zero_iff.mpr hx
  field_simp

theorem range_equation (rows : ι → V) (x : V) {z : ι → ℝ} (hz : z≠0) :
    (∑ i,z i • (rows i+rangeCorrection rows x z i))=x := by
  have hm := (dualMass_pos hz).ne'
  have hc : (∑ i,z i*(z i/dualMass z))=1 := by
    simp_rw [←mul_div_assoc,←sq]
    rw [←Finset.sum_div,←dualMass,div_self hm]
  simp only [rangeCorrection,smul_add,Finset.sum_add_distrib,smul_smul]
  rw [←Finset.sum_smul,hc,one_smul]
  abel

/-- A sufficient conditioning condition, expressed against an external row
scale. Exact feasibility/range are premises on x0; neither target equation
for the computed x is assumed. Local additive error is retained in E. -/
theorem conditioned (rows : ι → V) (b scale : ι → ℝ) (x0 x : V) (z : ι → ℝ)
    (hbase : ∀ i,⟪rows i,x0⟫_ℝ=b i) (hdual : (∑ i,z i • rows i)=x0)
    (hz : z≠0) (E mu eta : ℝ) (herror : ‖x-x0‖≤E) (hmu : 0<mu) (hsep : mu≤‖x‖)
    (heta : 0≤eta) (hscale : ∀ i,0≤scale i)
    (hc1 : ∀ i,‖rows i‖*E≤eta*scale i*mu)
    (hc2 : ∀ i,|z i| * E≤eta*scale i*dualMass z) :
    (∀ i,⟪rows i+feasibility rows b x i,x⟫_ℝ=b i) ∧
    (∑ i,z i • (rows i+rangeCorrection rows x z i))=x ∧
    (∀ i,‖feasibility rows b x i‖≤eta*scale i) ∧
    (∀ i,‖rangeCorrection rows x z i‖≤eta*scale i) := by
  have hxpos : 0<‖x‖ := hmu.trans_le hsep
  have hx : x≠0 := norm_pos_iff.mp hxpos
  have hm := dualMass_pos hz
  refine ⟨fun i => feasibility_equation rows b hx i,range_equation rows x hz,?_,?_⟩
  · intro i
    rw [feasibility_norm rows b hx i]
    apply (div_le_iff₀ hxpos).mpr
    have hr : |b i-⟪rows i,x⟫_ℝ|≤‖rows i‖*E := by
      rw [←hbase i,←inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using herror) (norm_nonneg _))
    exact hr.trans ((hc1 i).trans (mul_le_mul_of_nonneg_left hsep (mul_nonneg heta (hscale i))))
  · intro i
    rw [rangeCorrection,hdual,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hm]
    have hh := mul_le_mul_of_nonneg_left herror (div_nonneg (abs_nonneg (z i)) hm.le)
    apply hh.trans
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hm).mpr (hc2 i)

/-- Error separation is mathematical information, not a consequence of finite
input storage or a rounding contract. -/
theorem norm_lower {x x0 : V} {E : ℝ} (h : ‖x-x0‖≤E) : ‖x0‖-E≤‖x‖ := by
  have ht : ‖x0‖≤‖x0-x‖+‖x‖ := by simpa using norm_add_le (x0-x) x
  rw [norm_sub_rev] at ht
  linarith

theorem zero_output_impossible (rows : ι → V) (b : ι → ℝ)
    (hb : ∃ i,b i≠0) : ¬ ∃ D : ι → V,∀ i,⟪rows i+D i,(0:V)⟫_ℝ=b i := by
  rintro ⟨D,hd⟩
  obtain ⟨i,hi⟩ := hb
  apply hi
  simpa only [inner_zero_right] using (hd i).symm
/-- Exact QR-type factorization and a right inverse construct the baseline
feasible vector and dual. They are mathematical conditioning data, not rounded
arithmetic guarantees. -/
theorem qr_actions {κ : Type*} [Fintype κ] [DecidableEq ι]
    (B : Matrix ι κ ℝ) (Q : Matrix κ ι ℝ) (R J : Matrix ι ι ℝ) (b y : ι → ℝ)
    (hfactor : B=R.transpose*Q.transpose) (hQ : Q.transpose*Q=1)
    (hinverse : R*J=1) (hsolve : R.transpose.mulVec y=b) (hy : y≠0) :
    B.mulVec (Q.mulVec y)=b ∧ B.transpose.mulVec (J.mulVec y)=Q.mulVec y ∧ J.mulVec y≠0 := by
  have hcancel : R.mulVec (J.mulVec y)=y := by rw [Matrix.mulVec_mulVec,hinverse,Matrix.one_mulVec]
  refine ⟨?_,?_,?_⟩
  · rw [hfactor,Matrix.mulVec_mulVec,Matrix.mul_assoc,hQ,Matrix.mul_one]
    exact hsolve
  · rw [hfactor,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose,
      Matrix.mulVec_mulVec,Matrix.mul_assoc,hinverse,Matrix.mul_one]
  · intro hzero
    rw [hzero,Matrix.mulVec_zero] at hcancel
    exact hy hcancel.symm
end NumericalAdapters.ConditionedSystems

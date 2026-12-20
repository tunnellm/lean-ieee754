import NumericalAdapters.VectorDomain

noncomputable section
namespace NumericalAdapters.VectorDomainTests
open VectorDomain VectorKernels Providers Profiles Error Reduction Normality
open scoped BigOperators

/-- Input boxes and preservation discharge the native pipeline's intermediate guards. -/
theorem bounded_native {F : Type} {exec : ScalarExecution F} {model : ScalarModel}
    {g : ScalarGuards} {sqrt : Unary exec.decode} {div : Binary exec.decode} {u eta : ℝ}
    (small : Small u eta) (box : GuardBox g sqrt div) (hr : RealizesOn exec model g)
    (he : MixedContracts model g u eta u eta)
    (heRoot : MixedProfile Real.sqrt sqrt.model sqrt.guard (fun _ => u) (fun _ => eta))
    (heDiv : MixedProfile Spec.div div.model div.guard (fun _ => u) (fun _ => eta))
    {zero : F} (hz : exec.decode zero = some 0) {n : ℕ} (hn : n ≤ 4)
    (a : Fin (n+1) → F) (x : Fin (n+1) → ℝ) (hx : FunctionRep exec.decode a x)
    (domain : ∀ i, 1 ≤ x i ∧ x i ≤ 2) :
    ∃ z, FunctionRep exec.decode (fun i => div.run
        (a i,normRun zero exec.add exec.mul sqrt.run (n+1) a)) z ∧
      0 < sqrt.model (sequentialDot 0 model.add model.mul (n+1) x x) ∧
      ∀ i, NormalStorage (1/10) exec.decode
        (div.run (a i,normRun zero exec.add exec.mul sqrt.run (n+1) a)) := by
  obtain ⟨_hg,_s,groot,rbox,_normal,gd⟩ := pipeline_domain small box he heRoot heDiv
    (minimum := 1/8) (threshold := 65) (by norm_num) (by norm_num) hn x domain
  have dg := (dot_domain small box he hn x domain).1
  have ds := sequentialDot_transfer hr hz (n+1) a a x x hx hx dg
  have dr := sqrt.realizes _ _ ds groot
  let r := sqrt.model (sequentialDot 0 model.add model.mul (n+1) x x)
  let z := fun i => div.model (x i,r)
  have decoded : FunctionRep exec.decode
      (fun i => div.run (a i,normRun zero exec.add exec.mul sqrt.run (n+1) a)) z :=
    fun i => div.realizes (a i,normRun zero exec.add exec.mul sqrt.run (n+1) a)
      (x i,r) ⟨hx i,dr⟩ (gd i).1
  refine ⟨z,decoded,by linarith [rbox.1],?_⟩
  intro i
  have positive : 0 ≤ z i := by dsimp [z]; linarith [(gd i).2.2.1]
  exact ⟨z i,decoded i,Or.inr (by rw [abs_of_nonneg positive]; exact (gd i).2.2.1)⟩

/-- Separation changes the budget explicitly; it does not discard the additive floor. -/
theorem stronger_dot {F : Type} {exec : ScalarExecution F} {model : ScalarModel}
    {g : ScalarGuards} {sqrt : Unary exec.decode} {div : Binary exec.decode} {u eta : ℝ}
    (small : Small u eta) (box : GuardBox g sqrt div) (hr : RealizesOn exec model g)
    (he : MixedContracts model g u eta u eta) {zero : F} (hz : exec.decode zero = some 0)
    {n : ℕ} (hn : n ≤ 4) (a : Fin (n+1) → F) (x : Fin (n+1) → ℝ)
    (hx : FunctionRep exec.decode a x) (domain : ∀ i, 1 ≤ x i ∧ x i ≤ 2) :
    ∃ s, exec.decode (sequentialDot zero exec.add exec.mul (n+1) a a) = some s ∧
      |s-∑ i, x i*x i| ≤ dotBudget model (u+8*eta) 0 (u+8*eta) 0 (n+1) x x := by
  have hr' : RealizesOn exec model (separatedGuards g) :=
    ⟨fun a b x y ha hb hg => hr.add a b x y ha hb hg.1,
      fun a b x y ha hb hg => hr.mul a b x y ha hb hg.1⟩
  exact dot_execution hr' (relative_contracts (separated_contracts small he)) hz
    (n+1) a a x x hx hx
    (dot_domain small (separated_box box) (restricted_mixed he) hn x domain).1

/-- Representable exact results below the normal threshold retain an exact branch. -/
theorem exact_small_branch {F : Type*} {decode : F → Option ℝ} {minimum threshold u : ℝ}
    (hm : 0 < minimum) (hu : 0 ≤ u) (word : F) (hd : decode word = some (minimum/2)) :
    ¬ RoundingInput minimum threshold (minimum/2) ∧
      ∃ y, decode ((constant decode word (minimum/2) hd).run ()) = some y ∧
        RelativeError u (minimum/2) y := by
  constructor
  · intro h
    rcases h with hz | h
    · linarith
    · rw [abs_of_pos (by linarith)] at h
      linarith [h.1]
  · let c := constant decode word (minimum/2) hd
    have base := (constant_exact decode word (minimum/2) hd).relative (fun _ _ => hu)
    have normalPart : RelativeProfile (fun _ : Unit => minimum/2) c.model
        (fun i => c.guard i ∧ RoundingInput minimum threshold (minimum/2)) (fun _ => u) :=
      base.weaken (fun _ h => h.1) (fun _ _ _ h => h)
    have certified := RangeInvariants.profile_of_input_or_exact minimum threshold
      (fun _ _ => hu) normalPart (fun _ _ => Or.inr rfl)
    exact c.transfer certified (s := ()) (x := ()) trivial trivial

theorem cancellation {minimum : ℝ} (hm : 0 < minimum) :
    minimum ≤ |2*minimum| ∧ minimum ≤ |3*minimum/2| ∧
      0 < |2*minimum-3*minimum/2| ∧ |2*minimum-3*minimum/2| < minimum := by
  rw [abs_of_pos (by linarith : 0 < 2*minimum),
    abs_of_pos (by linarith : 0 < 3*minimum/2),
    abs_of_pos (by linarith : 0 < 2*minimum-3*minimum/2)]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end NumericalAdapters.VectorDomainTests

/-- info: 'NumericalAdapters.VectorDomainTests.bounded_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.VectorDomainTests.bounded_native

/-- info: 'NumericalAdapters.VectorDomainTests.stronger_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.VectorDomainTests.stronger_dot

/-- info: 'NumericalAdapters.VectorDomainTests.exact_small_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.VectorDomainTests.exact_small_branch

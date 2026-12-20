import NumericalAdapters.Heterogeneous
import NumericalAdapters.ScalarProfiles

/-! The same kernel/fold proof consumes uniform and heterogeneous suppliers.
These are contract-level consumers; IEEE providers supply the rounding laws. -/
noncomputable section
namespace NumericalAdapters.HeterogeneousTests
open Error Profiles Heterogeneous

def realExecution (m : ScalarModel) : ScalarExecution ℝ := ⟨some, m.add, m.mul⟩

theorem real_realizes (m : ScalarModel) (g : ScalarGuards) :
    RealizesOn (realExecution m) m g := by
  constructor <;> intro a b x y ha hb hg
  all_goals
    have hax := Option.some.inj ha
    have hby := Option.some.inj hb
    subst x; subst y
    rfl

theorem fold_from_evidence (model : ℕ → ScalarModel) (guard : ℕ → ScalarGuards)
    (uAdd etaAdd uMul etaMul : ℕ → ℝ → ℝ → ℝ)
    (hAdd : ∀ i p z, (guard i).add p z →
      Evidence (p + z) ((model i).add p z) (uAdd i p z) (etaAdd i p z))
    (hMul : ∀ i x y, (guard i).mul x y →
      Evidence (x * y) ((model i).mul x y) (uMul i x y) (etaMul i x y))
    (hu : ∀ i p z, (guard i).add p z → 0 ≤ uAdd i p z)
    (s : ℝ) (sites : List Site) (hg : FoldGuards (step model) (Guards model guard) s sites) :
    some (sites.foldl (execute (fun i => (model i).add) (fun i => (model i).mul)) s) =
        some (sites.foldl (step model) s) ∧
      FoldGuards (step model) (Audit model uAdd etaAdd uMul etaMul) s sites := by
  have aligned : ∀ xs : List Site, List.Forall₂
      (fun a b : Site => a.1 = b.1 ∧ some a.2.1 = some b.2.1 ∧ some a.2.2 = some b.2.2) xs xs := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons ⟨rfl, rfl, rfl⟩ ih
  exact fold_execution some (fun i => (model i).add) (fun i => (model i).mul)
    model guard uAdd etaAdd uMul etaMul (fun i => real_realizes _ _)
    hAdd hMul hu rfl (aligned sites) hg

theorem uniform_relative_fold (model : ℕ → ScalarModel) (guard : ℕ → ScalarGuards)
    (u : ℝ) (hu : 0 ≤ u) (he : ∀ i, RelativeContracts (model i) (guard i) u u)
    (s : ℝ) (sites : List Site) (hg : FoldGuards (step model) (Guards model guard) s sites) :
    some (sites.foldl (execute (fun i => (model i).add) (fun i => (model i).mul)) s) =
        some (sites.foldl (step model) s) ∧
      FoldGuards (step model)
        (Audit model (fun _ _ _ => u) (fun _ _ _ => 0)
          (fun _ _ _ => u) (fun _ _ _ => 0)) s sites :=
  fold_from_evidence model guard _ _ _ _
    (fun i p z h => .relative ((he i).add p z h))
    (fun i x y h => .relative ((he i).mul x y h)) (fun _ _ _ _ => hu) s sites hg

theorem uniform_mixed_fold (model : ℕ → ScalarModel) (guard : ℕ → ScalarGuards)
    (u etaAdd etaMul : ℝ) (hu : 0 ≤ u)
    (he : ∀ i, MixedContracts (model i) (guard i) u etaAdd u etaMul)
    (s : ℝ) (sites : List Site) (hg : FoldGuards (step model) (Guards model guard) s sites) :
    some (sites.foldl (execute (fun i => (model i).add) (fun i => (model i).mul)) s) =
        some (sites.foldl (step model) s) ∧
      FoldGuards (step model)
        (Audit model (fun _ _ _ => u) (fun _ _ _ => etaAdd)
          (fun _ _ _ => u) (fun _ _ _ => etaMul)) s sites :=
  fold_from_evidence model guard _ _ _ _
    (fun i p z h => .mixed ((he i).add p z h))
    (fun i x y h => .mixed ((he i).mul x y h)) (fun _ _ _ _ => hu) s sites hg

def exactModel : ScalarModel := ⟨(· + ·), (· * ·)⟩
def allGuards : ScalarGuards := ⟨fun _ _ => True, fun _ _ => True⟩

/-- One fold uses all three constructors; only its third labelled site carries
an additive allowance. Exact arithmetic is a valid supplier for each profile. -/
theorem heterogeneous_fold (s : ℝ) (sites : List Site) :
    some (sites.foldl (execute (fun _ => exactModel.add) (fun _ => exactModel.mul)) s) =
        some (sites.foldl (step (fun _ => exactModel)) s) ∧
      FoldGuards (step (fun _ => exactModel))
        (Audit (fun _ => exactModel) (fun _ _ _ => 0)
          (fun i _ _ => if i = 2 then 1/16 else 0)
          (fun _ _ _ => 0) (fun i _ _ => if i = 2 then 1/32 else 0)) s sites := by
  refine fold_from_evidence (fun _ => exactModel) (fun _ => allGuards) _ _ _ _ ?_ ?_ ?_
      s sites ?_
  · intro i p z _
    by_cases hzero : i = 0
    · subst i
      simp only [show (0 : ℕ) ≠ 2 by decide, if_false]
      exact .exact rfl
    · by_cases htwo : i = 2
      · subst i
        simp only [if_true]
        exact .mixed (relative_mixed (exact_relative le_rfl rfl) (by norm_num))
      · simp only [htwo, if_false]
        exact .relative (exact_relative le_rfl rfl)
  · intro i x y _
    by_cases hzero : i = 0
    · subst i
      simp only [show (0 : ℕ) ≠ 2 by decide, if_false]
      exact .exact rfl
    · by_cases htwo : i = 2
      · subst i
        simp only [if_true]
        exact .mixed (relative_mixed (exact_relative le_rfl rfl) (by norm_num))
      · simp only [htwo, if_false]
        exact .relative (exact_relative le_rfl rfl)
  · intro i p z _
    exact le_rfl
  · induction sites generalizing s with
    | nil => trivial
    | cons site sites ih => exact ⟨⟨trivial, trivial⟩, ih _⟩

theorem heterogeneous_kernel {α : Type*} {exec : ScalarExecution α}
    {model : ScalarModel} {guard : ScalarGuards} {u eta : ℝ}
    (hr : RealizesOn exec model guard) (hu : 0 ≤ u)
    {a b c : α} {x y z : ℝ}
    (ha : exec.decode a = some x) (hb : exec.decode b = some y)
    (hc : exec.decode c = some z) (gm : guard.mul x y)
    (ga : guard.add (model.mul x y) z)
    (hm : ExactError (x * y) (model.mul x y))
    (hs : MixedError u eta (model.mul x y + z) (model.mulAdd x y z)) :
    ∃ p r, exec.decode (exec.mul a b) = some p ∧
      exec.decode (exec.mulAdd a b c) = some r ∧
      Evidence (x * y) p 0 0 ∧ Evidence (p + z) r u eta ∧
      |r - (x * y + z)| ≤ kernelBudget u eta 0 0 x y z :=
  kernel_execution hr hu ha hb hc gm ga (.exact hm) (.mixed hs)


theorem uniform_relative_kernel {u x y z p r : ℝ} (hu : 0 ≤ u)
    (hm : RelativeError u (x * y) p) (ha : RelativeError u (p + z) r) :
    |r - (x * y + z)| ≤ kernelBudget u 0 u 0 x y z :=
  kernel_error hu (.relative hm) (.relative ha)

theorem uniform_mixed_kernel {u etaAdd etaMul x y z p r : ℝ} (hu : 0 ≤ u)
    (hm : MixedError u etaMul (x * y) p) (ha : MixedError u etaAdd (p + z) r) :
    |r - (x * y + z)| ≤ kernelBudget u etaAdd u etaMul x y z :=
  kernel_error hu (.mixed hm) (.mixed ha)

end NumericalAdapters.HeterogeneousTests

/-- info: 'NumericalAdapters.Heterogeneous.Evidence.toMixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Heterogeneous.Evidence.toMixed

/-- info: 'NumericalAdapters.Heterogeneous.kernel_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Heterogeneous.kernel_error

/-- info: 'NumericalAdapters.Heterogeneous.kernel_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Heterogeneous.kernel_execution

/-- info: 'NumericalAdapters.Heterogeneous.fold_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Heterogeneous.fold_execution

/-- info: 'NumericalAdapters.HeterogeneousTests.fold_from_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HeterogeneousTests.fold_from_evidence

/-- info: 'NumericalAdapters.HeterogeneousTests.uniform_relative_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HeterogeneousTests.uniform_relative_fold

/-- info: 'NumericalAdapters.HeterogeneousTests.uniform_mixed_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HeterogeneousTests.uniform_mixed_fold

/-- info: 'NumericalAdapters.HeterogeneousTests.heterogeneous_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HeterogeneousTests.heterogeneous_fold

/-- info: 'NumericalAdapters.HeterogeneousTests.heterogeneous_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HeterogeneousTests.heterogeneous_kernel

/-- info: 'NumericalAdapters.HeterogeneousTests.uniform_relative_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HeterogeneousTests.uniform_relative_kernel

/-- info: 'NumericalAdapters.HeterogeneousTests.uniform_mixed_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.HeterogeneousTests.uniform_mixed_kernel

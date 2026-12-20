import NumericalAdapters.ProfileStrengthening
import NumericalAdapters.Fold

/-! Per-site exact, relative and mixed evidence, retaining computed operands and
the individual additive allowances in a separate multiply/add schedule. -/
noncomputable section
namespace NumericalAdapters.Heterogeneous
open Error Profiles

/-- The original branch evidence is retained; conversion does not select new
relative or underflow witnesses or assert their independence. -/
inductive Evidence (x y : ℝ) : ℝ → ℝ → Prop
  | exact (h : ExactError x y) : Evidence x y 0 0
  | relative {u : ℝ} (h : RelativeError u x y) : Evidence x y u 0
  | mixed {u eta : ℝ} (h : MixedError u eta x y) : Evidence x y u eta

theorem Evidence.toMixed {u eta x y : ℝ} (h : Evidence x y u eta) :
    MixedError u eta x y := by
  cases h with
  | exact h => exact relative_mixed (exact_relative le_rfl h) le_rfl
  | relative h => exact relative_mixed h le_rfl
  | mixed h => exact h

def kernelBudget (uAdd etaAdd uMul etaMul x y z : ℝ) : ℝ :=
  (1 + uAdd) * (uMul * |x * y| + etaMul) + uAdd * |x * y + z| + etaAdd

theorem kernel_error {uAdd etaAdd uMul etaMul x y z p r : ℝ}
    (hu : 0 ≤ uAdd) (hm : Evidence (x * y) p uMul etaMul)
    (ha : Evidence (p + z) r uAdd etaAdd) :
    |r - (x * y + z)| ≤ kernelBudget uAdd etaAdd uMul etaMul x y z := by
  have h := MixedError.add hu hm.toMixed (show |z - z| ≤ (0 : ℝ) by simp) ha.toMixed
  simpa only [add_zero, kernelBudget] using h

theorem kernel_execution {α : Type*} {exec : ScalarExecution α}
    {model : ScalarModel} {guard : ScalarGuards} {uAdd etaAdd uMul etaMul : ℝ}
    (hr : RealizesOn exec model guard) (hu : 0 ≤ uAdd)
    {a b c : α} {x y z : ℝ}
    (ha : exec.decode a = some x) (hb : exec.decode b = some y)
    (hc : exec.decode c = some z) (hgMul : guard.mul x y)
    (hgAdd : guard.add (model.mul x y) z)
    (hm : Evidence (x * y) (model.mul x y) uMul etaMul)
    (hs : Evidence (model.mul x y + z) (model.mulAdd x y z) uAdd etaAdd) :
    ∃ p r, exec.decode (exec.mul a b) = some p ∧
      exec.decode (exec.mulAdd a b c) = some r ∧
      Evidence (x * y) p uMul etaMul ∧ Evidence (p + z) r uAdd etaAdd ∧
      |r - (x * y + z)| ≤ kernelBudget uAdd etaAdd uMul etaMul x y z :=
  ⟨model.mul x y, model.mulAdd x y z, hr.mul _ _ _ _ ha hb hgMul,
    hr.mulAdd ha hb hc hgMul hgAdd, hm, hs, kernel_error hu hm hs⟩

/-- Labels select operation suppliers and budgets, independently of storage.
The list order is the evaluation schedule. -/
abbrev Site := ℕ × ℝ × ℝ
abbrev StoredSite (α : Type*) := ℕ × α × α

def step (model : ℕ → ScalarModel) (s : ℝ) (site : Site) : ℝ :=
  (model site.1).mulAdd s site.2.1 site.2.2

def execute {α : Type*} (add mul : ℕ → α → α → α) (s : α) (site : StoredSite α) : α :=
  add site.1 (mul site.1 s site.2.1) site.2.2

def Guards (model : ℕ → ScalarModel) (guard : ℕ → ScalarGuards) (s : ℝ) (site : Site) : Prop :=
  (guard site.1).mul s site.2.1 ∧
    (guard site.1).add ((model site.1).mul s site.2.1) site.2.2

/-- Each branch and allowance is retained at its visited computed state. -/
def Audit (model : ℕ → ScalarModel) (uAdd etaAdd uMul etaMul : ℕ → ℝ → ℝ → ℝ)
    (s : ℝ) (site : Site) : Prop :=
  let i := site.1
  let y := site.2.1
  let z := site.2.2
  let p := (model i).mul s y
  Evidence (s * y) p (uMul i s y) (etaMul i s y) ∧
    Evidence (p + z) ((model i).mulAdd s y z) (uAdd i p z) (etaAdd i p z) ∧
    |(model i).mulAdd s y z - (s * y + z)| ≤
      kernelBudget (uAdd i p z) (etaAdd i p z) (uMul i s y) (etaMul i s y) s y z

theorem fold_execution {α : Type*}
    (decode : α → Option ℝ) (add mul : ℕ → α → α → α)
    (model : ℕ → ScalarModel) (guard : ℕ → ScalarGuards)
    (uAdd etaAdd uMul etaMul : ℕ → ℝ → ℝ → ℝ)
    (hr : ∀ i, RealizesOn ⟨decode, add i, mul i⟩ (model i) (guard i))
    (hAdd : ∀ i p z, (guard i).add p z →
      Evidence (p + z) ((model i).add p z) (uAdd i p z) (etaAdd i p z))
    (hMul : ∀ i x y, (guard i).mul x y →
      Evidence (x * y) ((model i).mul x y) (uMul i x y) (etaMul i x y))
    (hu : ∀ i p z, (guard i).add p z → 0 ≤ uAdd i p z)
    {initial : α} {s : ℝ} (hinit : decode initial = some s)
    {words : List (StoredSite α)} {sites : List Site}
    (hi : List.Forall₂ (fun a b => a.1 = b.1 ∧
      decode a.2.1 = some b.2.1 ∧ decode a.2.2 = some b.2.2) words sites)
    (hg : FoldGuards (step model) (Guards model guard) s sites) :
    decode (words.foldl (execute add mul) initial) =
        some (sites.foldl (step model) s) ∧
      FoldGuards (step model) (Audit model uAdd etaAdd uMul etaMul) s sites := by
  constructor
  · apply foldl_transfer (rep := fun a b => decode a = some b) _ hi hinit hg
    intro a b c d hab hcd hgd
    obtain ⟨hid, hfactor, hcoef⟩ := hcd
    cases c with
    | mk i yz =>
      cases d with
      | mk j wz =>
        dsimp at hid hfactor hcoef
        subst j
        exact (hr i).mulAdd hab hfactor hcoef hgd.1 hgd.2
  · apply foldGuards_implication (step model) (Guards model guard)
      (Audit model uAdd etaAdd uMul etaMul) _ s sites hg
    intro b site hs
    exact ⟨hMul _ _ _ hs.1, hAdd _ _ _ hs.2,
      kernel_error (hu _ _ _ hs.2) (hMul _ _ _ hs.1) (hAdd _ _ _ hs.2)⟩

end NumericalAdapters.Heterogeneous

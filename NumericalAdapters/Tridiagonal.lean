import NumericalAdapters.Providers
import NumericalAdapters.StateUpdates

/-! Guarded execution of the unpivoted tridiagonal LU recurrence. The initial
pivot copies the first diagonal entry. Each subsequent row divides by the
previous computed pivot, multiplies the computed multiplier by the previous
superdiagonal entry, and subtracts the computed product from the diagonal.

The recurrence follows the schedule in the repository's tridiagonal LU example.
Each provider supplies its own rounded model, guard, and execution agreement.
-/
noncomputable section
namespace NumericalAdapters.Tridiagonal
open Providers Profiles

structure Data (α : Type*) (n : ℕ) where
  lower : Fin n → α
  diag : Fin n → α
  upper : Fin n → α

def DataRep {α : Type*} {n : ℕ} (decode : α → Option ℝ)
    (stored : Data α n) (values : Data ℝ n) : Prop :=
  FunctionRep decode stored.lower values.lower ∧
  FunctionRep decode stored.diag values.diag ∧
  FunctionRep decode stored.upper values.upper

abbrev Factors (α : Type*) (n : ℕ) := (Fin n → α) × (Fin n → α)

def FactorRep {α : Type*} {n : ℕ} (decode : α → Option ℝ)
    (stored : Factors α n) (values : Factors ℝ n) : Prop :=
  FunctionRep decode stored.1 values.1 ∧ FunctionRep decode stored.2 values.2

/-- Return the new pivot and multiplier in that order. -/
def step {α : Type*} (divide multiply subtract : α × α → α)
    (a pivot d c : α) : α × α :=
  let multiplier := divide (a, pivot)
  let product := multiply (multiplier, c)
  (subtract (d, product), multiplier)

def StepGuard (divide multiply : ℝ × ℝ → ℝ)
    (divGuard mulGuard subGuard : ℝ × ℝ → Prop) (a pivot d c : ℝ) : Prop :=
  let multiplier := divide (a, pivot)
  let product := multiply (multiplier, c)
  pivot ≠ 0 ∧ divGuard (a, pivot) ∧ mulGuard (multiplier, c) ∧ subGuard (d, product)

theorem step_transfer {α : Type*} {decode : α → Option ℝ}
    (divide multiply subtract : Binary decode)
    {aa pp dd cc : α} {a pivot d c : ℝ}
    (ha : ScalarRep decode aa a) (hp : ScalarRep decode pp pivot)
    (hd : ScalarRep decode dd d) (hc : ScalarRep decode cc c)
    (hg : StepGuard divide.model multiply.model divide.guard multiply.guard subtract.guard
      a pivot d c) :
    PairRep decode (step divide.run multiply.run subtract.run aa pp dd cc)
      (step divide.model multiply.model subtract.model a pivot d c) := by
  have hl := divide.realizes (aa, pp) (a, pivot) ⟨ha, hp⟩ hg.2.1
  have hm := multiply.realizes (divide.run (aa, pp), cc) (divide.model (a, pivot), c)
    ⟨hl, hc⟩ hg.2.2.1
  exact ⟨subtract.realizes (dd, _) (d, _) ⟨hd, hm⟩ hg.2.2.2, hl⟩

/-- The prefix state holds pivots first and multipliers second. The initial
multiplier and slots beyond the computed prefix contain the supplied zero. -/
def aux {α : Type*} (zero : α) (divide multiply subtract : α × α → α)
    {n : ℕ} (data : Data α n) : (k : ℕ) → k ≤ n → Factors α n
  | 0, _ => (fun _ => zero, fun _ => zero)
  | 1, hk =>
    let first : Fin n := ⟨0, by omega⟩
    (Function.update (fun _ => zero) first (data.diag first), fun _ => zero)
  | k + 2, hk =>
    let (pivots, multipliers) := aux zero divide multiply subtract data (k + 1) (by omega)
    let i : Fin n := ⟨k + 1, by omega⟩
    let j : Fin n := ⟨k, by omega⟩
    let (pivot, multiplier) := step divide multiply subtract (data.lower i) (pivots j)
      (data.diag i) (data.upper j)
    (Function.update pivots i pivot, Function.update multipliers i multiplier)

/-- Each divide guard and its nonzero condition use the pivot stored by the
previous step of the rounded prefix. Copying the first diagonal needs no guard. -/
def Guards (divide multiply subtract : ℝ × ℝ → ℝ)
    (divGuard mulGuard subGuard : ℝ × ℝ → Prop) {n : ℕ} (data : Data ℝ n) :
    (k : ℕ) → k ≤ n → Prop
  | 0, _ => True
  | 1, _ => True
  | k + 2, hk =>
    let pivots := (aux 0 divide multiply subtract data (k + 1) (by omega)).1
    let i : Fin n := ⟨k + 1, by omega⟩
    let j : Fin n := ⟨k, by omega⟩
    Guards divide multiply subtract divGuard mulGuard subGuard data (k + 1) (by omega) ∧
      StepGuard divide multiply divGuard mulGuard subGuard (data.lower i) (pivots j)
        (data.diag i) (data.upper j)

theorem aux_transfer {α : Type*} {decode : α → Option ℝ}
    (zero : α) (hz : ScalarRep decode zero 0) (divide multiply subtract : Binary decode)
    {n : ℕ} {stored : Data α n} {values : Data ℝ n} (hdata : DataRep decode stored values)
    (k : ℕ) (hk : k ≤ n) (hg : Guards divide.model multiply.model subtract.model
      divide.guard multiply.guard subtract.guard values k hk) :
    FactorRep decode (aux zero divide.run multiply.run subtract.run stored k hk)
      (aux 0 divide.model multiply.model subtract.model values k hk) := by
  induction k with
  | zero => exact ⟨fun _ => hz, fun _ => hz⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨StateUpdates.update (fun _ => hz) _ (hdata.2.1 _), fun _ => hz⟩
    | succ k =>
      have hprev := ih (by omega) hg.1
      have hstep := step_transfer divide multiply subtract (hdata.1 _) (hprev.1 _)
        (hdata.2.1 _) (hdata.2.2 _) hg.2
      exact ⟨StateUpdates.update hprev.1 _ hstep.1, StateUpdates.update hprev.2 _ hstep.2⟩

/-- The full result gives lower multipliers first and upper pivots second. -/
def lu {α : Type*} (zero : α) (divide multiply subtract : α × α → α)
    {n : ℕ} (data : Data α n) : Factors α n :=
  let (pivots, multipliers) := aux zero divide multiply subtract data n (le_refl n)
  (multipliers, pivots)

theorem lu_transfer {α : Type*} {decode : α → Option ℝ}
    (zero : α) (hz : ScalarRep decode zero 0) (divide multiply subtract : Binary decode)
    {n : ℕ} {stored : Data α n} {values : Data ℝ n} (hdata : DataRep decode stored values)
    (hg : Guards divide.model multiply.model subtract.model
      divide.guard multiply.guard subtract.guard values n (le_refl n)) :
    FactorRep decode (lu zero divide.run multiply.run subtract.run stored)
      (lu 0 divide.model multiply.model subtract.model values) := by
  have h := aux_transfer zero hz divide multiply subtract hdata n (le_refl n) hg
  exact ⟨h.2, h.1⟩

/-- The local pivot defect compares with the exact update using the computed
multiplier. It retains the separate multiplication and subtraction floors. -/
theorem mixed_defect {uMul etaMul uSub etaSub l p z d c : ℝ}
    (hp : Error.MixedError uMul etaMul (l * c) p)
    (hz : Error.MixedError uSub etaSub (d - p) z) :
    |z - (d - l * c)| ≤ (uSub * |d - p| + etaSub) + (uMul * |l * c| + etaMul) := by
  have h := (abs_add_le (z - (d - p)) (l * c - p)).trans
    (add_le_add hz (by simpa only [Error.MixedError, abs_sub_comm] using hp))
  have he : z - (d - p) + (l * c - p) = z - (d - l * c) := by ring
  rwa [he] at h

/-- Transfer one guarded row and retain the mixed quotient error and the local
pivot defect. The division budget is measured against the computed input pivot,
and its error is tracked separately from the pivot defect. -/
theorem mixed_step_transfer {α : Type*} {decode : α → Option ℝ}
    (divide multiply subtract : Binary decode)
    {uDiv etaDiv uMul etaMul uSub etaSub : ℝ × ℝ → ℝ}
    (divLaw : MixedProfile Spec.div divide.model divide.guard uDiv etaDiv)
    (mulLaw : MixedProfile Spec.mul multiply.model multiply.guard uMul etaMul)
    (subLaw : MixedProfile Spec.sub subtract.model subtract.guard uSub etaSub)
    {aa pp dd cc : α} {a pivot d c : ℝ}
    (ha : ScalarRep decode aa a) (hp : ScalarRep decode pp pivot)
    (hd : ScalarRep decode dd d) (hc : ScalarRep decode cc c)
    (hg : StepGuard divide.model multiply.model divide.guard multiply.guard subtract.guard
      a pivot d c) :
    let l := divide.model (a, pivot)
    let p := multiply.model (l, c)
    PairRep decode (step divide.run multiply.run subtract.run aa pp dd cc)
      (step divide.model multiply.model subtract.model a pivot d c) ∧
    Error.MixedError (uDiv (a, pivot)) (etaDiv (a, pivot)) (a / pivot) l ∧
    |subtract.model (d, p) - (d - l * c)| ≤
      (uSub (d, p) * |d - p| + etaSub (d, p)) + (uMul (l, c) * |l * c| + etaMul (l, c)) :=
  ⟨step_transfer divide multiply subtract ha hp hd hc hg,
    divLaw.bound _ hg.2.1, mixed_defect (mulLaw.bound _ hg.2.2.1) (subLaw.bound _ hg.2.2.2)⟩

end NumericalAdapters.Tridiagonal

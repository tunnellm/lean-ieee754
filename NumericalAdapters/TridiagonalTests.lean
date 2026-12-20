import NumericalAdapters.Tridiagonal

noncomputable section
namespace NumericalAdapters.TridiagonalTests
open Tridiagonal Providers Profiles

example {α : Type*} {decode : α → Option ℝ} (zero : α) (hz : ScalarRep decode zero 0)
    (divide multiply subtract : Binary decode) (stored : Data α 0) (values : Data ℝ 0) :
    FactorRep decode (lu zero divide.run multiply.run subtract.run stored)
      (lu 0 divide.model multiply.model subtract.model values) :=
  lu_transfer zero hz divide multiply subtract
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ trivial

example : Guards Spec.div Spec.mul Spec.sub (fun _ => False) (fun _ => False) (fun _ => False)
    (⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ : Data ℝ 1) 1 (by decide +kernel) := trivial

private def threeRows : Data ℕ 3 :=
  ⟨fun i => 6 * i.val, fun i => 4 * (i.val + 1), fun _ => 2⟩

/-- Integer arithmetic makes the schedule executable. The second update divides
by the computed pivot 6. Using the original diagonal entry 8 would give 1. -/
theorem feedback_schedule :
    let (multipliers, pivots) :=
      lu 0 (fun x => x.1 / x.2) (fun x => x.1 * x.2) (fun x => x.1 - x.2) threeRows
    multipliers 0 = 0 ∧ pivots 0 = 4 ∧
    multipliers 1 = 1 ∧ pivots 1 = 6 ∧ multipliers 2 = 2 ∧ pivots 2 = 8 := by
  decide +kernel

private def ones : Data ℝ 3 := ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩

/-- All input diagonal entries are one. Cancellation produces a zero pivot
after the first update, which fails the next division's nonzero condition. -/
theorem cancellation_blocks_next_division :
    ¬ Guards Spec.div Spec.mul Spec.sub (fun _ => True) (fun _ => True) (fun _ => True)
      ones 3 (by decide +kernel) := by
  intro hg
  have hp : (aux 0 Spec.div Spec.mul Spec.sub ones 2 (by decide +kernel)).1 1 ≠ 0 := hg.2.1
  norm_num [aux, step, ones, Spec.div, Spec.mul, Spec.sub, Function.update] at hp

private def shifted (spec : ℝ × ℝ → ℝ) (offset : ℝ) :
    Binary (some : ℝ → Option ℝ) where
  model := fun x => spec x + offset
  guard := fun _ => True
  run := fun x => spec x + offset
  realizes := by
    rintro ⟨a, b⟩ ⟨x, y⟩ ⟨ha, hb⟩ _
    cases Option.some.inj ha
    cases Option.some.inj hb
    rfl

private theorem shifted_law (spec : ℝ × ℝ → ℝ) (offset : ℝ) :
    MixedProfile spec (shifted spec offset).model (shifted spec offset).guard
      (fun _ => 0) (fun _ => |offset|) := by
  constructor
  intro x _
  change |spec x + offset - spec x| ≤ 0 * |spec x| + |offset|
  rw [show spec x + offset - spec x = offset by ring, zero_mul, zero_add]

theorem shifted_execution (a pivot d c divOffset mulOffset subOffset : ℝ) (hp : pivot ≠ 0) :
    let l := a / pivot + divOffset
    let p := l * c + mulOffset
    Error.MixedError 0 |divOffset| (a / pivot) l ∧
    |d - p + subOffset - (d - l * c)| ≤ |subOffset| + |mulOffset| := by
  have h := mixed_step_transfer (shifted Spec.div divOffset) (shifted Spec.mul mulOffset)
    (shifted Spec.sub subOffset) (shifted_law Spec.div divOffset) (shifted_law Spec.mul mulOffset)
    (shifted_law Spec.sub subOffset) (aa := a) (pp := pivot) (dd := d) (cc := c)
    rfl rfl rfl rfl ⟨hp, trivial, trivial, trivial⟩
  exact by simpa only [shifted, Spec.div, Spec.mul, Spec.sub, zero_mul, zero_add] using h.2

/-- The product and subtraction offsets contribute with the same sign to this
defect, attaining the sum of their floors. -/
theorem additive_floors_sharp :
    let divide := shifted Spec.div 1
    let multiply := shifted Spec.mul 1
    let subtract := shifted Spec.sub (-2)
    let (z, l) := step divide.model multiply.model subtract.model 0 1 0 0
    |z - (0 - l * 0)| = 2 + 1 := by
  norm_num [step, shifted, Spec.div, Spec.mul, Spec.sub]

end NumericalAdapters.TridiagonalTests

/-- info: 'NumericalAdapters.Tridiagonal.step_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Tridiagonal.step_transfer

/-- info: 'NumericalAdapters.Tridiagonal.aux_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Tridiagonal.aux_transfer

/-- info: 'NumericalAdapters.Tridiagonal.lu_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Tridiagonal.lu_transfer

/-- info: 'NumericalAdapters.Tridiagonal.mixed_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Tridiagonal.mixed_defect

/-- info: 'NumericalAdapters.Tridiagonal.mixed_step_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Tridiagonal.mixed_step_transfer

/-- info: 'NumericalAdapters.TridiagonalTests.feedback_schedule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.TridiagonalTests.feedback_schedule

/-- info: 'NumericalAdapters.TridiagonalTests.cancellation_blocks_next_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.TridiagonalTests.cancellation_blocks_next_division

/-- info: 'NumericalAdapters.TridiagonalTests.shifted_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.TridiagonalTests.shifted_execution

/-- info: 'NumericalAdapters.TridiagonalTests.additive_floors_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.TridiagonalTests.additive_floors_sharp

import NumericalAdapters.Postprocess

noncomputable section

namespace NumericalAdapters.PostprocessTests

open Providers Profiles Postprocess Error

private inductive InputWord where
  | input

private inductive MiddleWord where
  | rounded

private inductive OutputWord where
  | square | affine

private def inputDecode : InputWord → Option ℝ := fun _ => some 2
private def middleDecode : MiddleWord → Option ℝ := fun _ => some 3
private def outputDecode : OutputWord → Option ℝ
  | .square => some 14
  | .affine => some (-7 / 2)

private def first : Binding (ScalarRep inputDecode) middleDecode where
  model x := x + 1
  guard x := x = 2
  run := fun _ => .rounded
  realizes := by
    intro _ x _ hx
    subst x
    norm_num [middleDecode]

private def squareNext : Binding (ScalarRep middleDecode) outputDecode where
  model y := y ^ 2 + 5
  guard y := y = 3
  run := fun _ => .square
  realizes := by
    intro _ y _ hy
    subst y
    norm_num [outputDecode]

private def affineNext : Binding (ScalarRep middleDecode) outputDecode where
  model y := -2 * y + 4 - 3 / 2
  guard y := y = 3
  run := fun _ => .affine
  realizes := by
    intro _ y _ hy
    subst y
    norm_num [outputDecode]

private def secondBudget (y : ℝ) : ℝ := y / 6

private theorem firstLaw : MixedProfile id first.model first.guard
    (fun _ => 1 / 4) (fun _ => 1 / 2) := by
  constructor
  intro x hx
  change x = 2 at hx
  subst x
  norm_num [MixedError, first]

private theorem squareLaw : MixedProfile (fun y => y ^ 2) squareNext.model squareNext.guard
    secondBudget secondBudget := by
  constructor
  intro y hy
  change y = 3 at hy
  subst y
  norm_num [MixedError, squareNext, secondBudget]

private theorem affineLaw : MixedProfile (fun y => -2 * y + 4) affineNext.model affineNext.guard
    secondBudget secondBudget := by
  constructor
  intro y hy
  change y = 3 at hy
  subst y
  norm_num [MixedError, affineNext, secondBudget]

/-- The visited guard succeeds at the decoded first result and rejects the
exact first result. -/
theorem computed_guard : (compose first squareNext).guard 2 ∧ ¬ squareNext.guard (id 2) := by
  norm_num [compose, first, squareNext]

/-- The exact composite is four and the stored result decodes to fourteen.
The Lipschitz gain is five for this pair, and both local floors contribute. -/
theorem square_transfer : ∃ y, outputDecode (squareNext.run (first.run .input)) = some y ∧
    |y - 4| ≤ 10 := by
  have h := bound first squareNext (gain := fun _ => 5) firstLaw squareLaw
    (fun y hy => by
      change y = 3 at hy
      subst y
      norm_num [secondBudget])
    (fun _ _ => by norm_num) (fun x hx => by
      have hx2 : x = 2 := hx.1
      subst x
      norm_num [first])
  obtain ⟨y, hdecode, herror⟩ := (compose first squareNext).transfer h
    (s := .input) (x := 2) rfl computed_guard.1
  refine ⟨y, hdecode, ?_⟩
  norm_num [first, Function.comp_def, secondBudget] at herror
  exact herror

/-- The exact affine composite cancels to zero. The translated floor permits
the entire nonzero error at the output. -/
theorem affine_transfer : ∃ y, outputDecode (affineNext.run (first.run .input)) = some y ∧
    MixedError (7 / 8) (7 / 2) 0 y := by
  have h := affine_mixed first affineNext (-2) 4 firstLaw affineLaw (fun _ _ => by norm_num)
    (fun y hy => by
      change y = 3 at hy
      subst y
      norm_num [secondBudget])
  have hg : (compose first affineNext).guard 2 := by norm_num [compose, first, affineNext]
  obtain ⟨y, hdecode, herror⟩ := (compose first affineNext).transfer h (s := .input) (x := 2) rfl hg
  refine ⟨y, hdecode, ?_⟩
  norm_num [first, secondBudget] at herror
  exact herror

end NumericalAdapters.PostprocessTests

/-- info: 'NumericalAdapters.Postprocess.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Postprocess.transfer

/-- info: 'NumericalAdapters.Postprocess.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Postprocess.bound

/-- info: 'NumericalAdapters.Postprocess.affine_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Postprocess.affine_mixed

/-- info: 'NumericalAdapters.PostprocessTests.square_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.PostprocessTests.square_transfer

/-- info: 'NumericalAdapters.PostprocessTests.affine_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.PostprocessTests.affine_transfer

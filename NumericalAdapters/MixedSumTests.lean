import NumericalAdapters.MixedSum

open NumericalAdapters NumericalAdapters.Providers

example {A B : Type*} {da : A → Option ℝ} {db : B → Option ℝ}
    (p : Cast da db) (add : Binary db) (b : B) :
    MixedSum.accumulate p add b [] = b := rfl

example {A B : Type*} {da : A → Option ℝ} {db : B → Option ℝ}
    (p : Cast da db) (add : Binary db) (b : B) (a : A) :
    MixedSum.accumulate p add b [a] = add.run (b, p.run a) := rfl

example (e f : ℝ) : MixedSum.budget 0 e 0 f 0 0 [0] = e + f := by
  simp [MixedSum.budget]

/-- info: 'NumericalAdapters.MixedSum.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.MixedSum.transfer

/-- info: 'NumericalAdapters.MixedSum.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.MixedSum.bound

/-- info: 'NumericalAdapters.MixedSum.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.MixedSum.mixed

/-- info: 'NumericalAdapters.Casts.RealizesOn.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Casts.RealizesOn.finish

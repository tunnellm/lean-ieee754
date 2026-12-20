import NumericalAdapters.Faithful

namespace NumericalAdapters.Bracket
private def binaryGrid (z : ℝ) := z = 0 ∨ z = 1

/-- Two correctly rounded additions of 2/5 to an initially zero
accumulator both return zero. Rounding their exact sum would choose one. -/
theorem local_not_global :
    Nearest binaryGrid (fun y => y = 0) (2/5) 0 1 0 ∧
    Nearest binaryGrid (fun y => y = 0) (0 + 2/5) 0 1 0 ∧
    ¬ Nearest binaryGrid (fun y => y = 0) (2/5 + 2/5) 0 1 0 := by
  have h : Nearest binaryGrid (fun y => y = 0) (2/5) 0 1 0 := by
    refine ⟨Or.inl rfl, ?_, fun _ _ => rfl⟩
    intro z hz
    rcases hz with rfl | rfl <;> norm_num
  refine ⟨h, by simpa using h, ?_⟩
  intro he
  have := he.best 1 (Or.inr rfl)
  norm_num at this

end NumericalAdapters.Bracket

/-- info: 'NumericalAdapters.Bracket.adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Bracket.adjacent

/-- info: 'NumericalAdapters.Bracket.faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Bracket.faithful

/-- info: 'NumericalAdapters.Bracket.nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Bracket.nearest

/-- info: 'NumericalAdapters.Bracket.ulp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Bracket.ulp

/-- info: 'NumericalAdapters.Bracket.half_ulp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Bracket.half_ulp

/-- info: 'NumericalAdapters.Bracket.local_not_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Bracket.local_not_global

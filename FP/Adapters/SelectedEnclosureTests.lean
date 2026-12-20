import FP.Adapters.SelectedEnclosure

namespace FP.Adapters.Directed.Tests
open FP.IEEE NumericalAdapters FP.Range
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

example : Enclosure.expression (supplier fp32) ⟨-1,2⟩ ⟨-2,1⟩ ⟨0,1⟩ ⟨1,2⟩ =
    some ⟨-4,3⟩ := by decide +kernel
example : (Enclosure.div (supplier fp64) ⟨-2,1⟩ ⟨-1,0⟩).isSome = false := by decide +kernel
example : (endpoint fp32 .towardNegative (2^128)).isSome = false ∧
    (endpoint fp32 .towardPositive (2^128)).isSome = false := by decide +kernel

end FP.Adapters.Directed.Tests

/-- info: 'FP.Adapters.Directed.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Directed.projection

/-- info: 'FP.Adapters.Directed.supplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Directed.supplier

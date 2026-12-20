import NumericalAdapters.Correlated

noncomputable section
namespace NumericalAdapters.CorrelatedTests
open Error

/-- Both conclusions use the original pair; weakening does not choose witnesses anew. -/
theorem shared_witness {x y d r u eta v theta : ℝ}
    (h : CorrelatedWitness (fun z => |z| ≤ u) (fun z => |z| ≤ eta) x y d r)
    (hu : u < v) (he : eta < theta) :
    MixedError u eta x y ∧ d*r = 0 ∧
      CorrelatedWitness (fun z => |z| < v) (fun z => |z| < theta) x y d r :=
  ⟨h.mixed, h.product_zero, h.strict_both_of_slack hu he⟩

/-- An ordinary mixed budget can need two nonzero errors; disjointness is additional. -/
theorem mixed_not_correlated : MixedError (1/2) (1/2) 1 2 ∧
    ¬ ∃ d r, CorrelatedWitness (fun z => |z| ≤ (1/2 : ℝ))
      (fun z => |z| ≤ (1/2 : ℝ)) 1 2 d r := by
  constructor
  · norm_num [MixedError]
  · rintro ⟨d,r,h⟩
    have hd := (abs_le.mp h.relative_bound).2
    have hr := (abs_le.mp h.additive_bound).2
    have eq := h.equation
    rcases h.disjoint with hz | hz
    · rw [hz] at eq
      nlinarith
    · rw [hz] at eq
      nlinarith

/-- A closed relative endpoint cannot be used at the same strict budget. -/
theorem closed_endpoint :
    CorrelatedWitness (fun z => |z| ≤ (1/2 : ℝ)) (fun z => |z| ≤ (0 : ℝ))
      1 (3/2) (1/2) 0 ∧
    ¬ ∃ d r, CorrelatedWitness (fun z => |z| < (1/2 : ℝ))
      (fun z => |z| ≤ (0 : ℝ)) 1 (3/2) d r := by
  constructor
  · exact ⟨by norm_num, by norm_num, by norm_num, Or.inr rfl⟩
  · rintro ⟨d,r,h⟩
    have hr : r = 0 := abs_nonpos_iff.mp h.additive_bound
    have hd := (abs_lt.mp h.relative_bound).2
    have eq := h.equation
    rw [hr] at eq
    nlinarith

end NumericalAdapters.CorrelatedTests

/-- info: 'NumericalAdapters.CorrelatedTests.shared_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.CorrelatedTests.shared_witness

/-- info: 'NumericalAdapters.CorrelatedTests.mixed_not_correlated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.CorrelatedTests.mixed_not_correlated

/-- info: 'NumericalAdapters.CorrelatedTests.closed_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.CorrelatedTests.closed_endpoint

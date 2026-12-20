import TriangularDomain

open NumericalAdapters PortableTriangular PortableTriangular.Domain

-- The weak input domain quantifies over arbitrarily tiny positive t.
example (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 1/4) :
    Inputs ![![1,-t],![0,1]] ![1,1] := by
  constructor
  · norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num; constructor <;> linarith

-- Small nonzero coefficients are deliberately excluded by the stronger domain.
example (t : ℝ) (ht : 0 < t) (htop : t < 1/16) :
    ¬ (-t = 0 ∨ -t ≤ -(1/16 : ℝ)) := by
  rintro (hz | hs) <;> linarith

-- Zero has its own exact branch; it is not forced above a positive margin.
example : Strong 0 := by norm_num [Strong,Box]

-- Every successful nonzero relative site is quantitatively separated.
example {z : ℝ} (hz : Strong z) (hn : z ≠ 0) : (1/256 : ℝ) ≤ |z| :=
  hz.2.resolve_left hn

/-- info: 'PortableTriangular.Domain.mixed_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.Domain.mixed_guards
/-- info: 'PortableTriangular.Domain.relative_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.Domain.relative_guards
/-- info: 'PortableTriangular.Domain.product_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.Domain.product_separated
/-- info: 'PortableTriangular.Domain.bounded_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.Domain.bounded_mixed
/-- info: 'PortableTriangular.Domain.bounded_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableTriangular.Domain.bounded_relative

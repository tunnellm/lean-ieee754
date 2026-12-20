import FP.IEEE.Software.Predicates

namespace FP.IEEE.Software.PredicateTests

example : (Predicate.equal.test .signaling fp64 fp32 0x8000000000000000 0).value = true ∧
    (Predicate.less.test .quiet fp32 fp64 0xff800000 0xffefffffffffffff).value = true ∧
    (Predicate.greater.test .quiet fp32 fp64 0x7f800000 0x7fefffffffffffff).value = true :=
  by decide +kernel

example : (Predicate.notGreater.test .quiet fp32 fp64 0x7fc00001 0).value = true ∧
    (Predicate.notGreater.test .quiet fp32 fp64 0x7fc00001 0).flags .invalid = false ∧
    (Predicate.notGreater.test .signaling fp32 fp64 0x7fc00001 0).flags .invalid = true ∧
    (Predicate.unordered.test .quiet fp64 fp32 0 0x7f800001).flags .invalid = true :=
  by decide +kernel

example : classify fp32 0x80000001 = .negativeSubnormal ∧
    classify fp64 0x8000000000000000 = .negativeZero ∧
    classify fp64 0x7ff0000000000001 = .signalingNaN ∧
    (copySign fp32 0x7f800001 0x80000000).value = 0xff800001 ∧
    (negate fp32 0xff800001).flags .invalid = false := by decide +kernel

end FP.IEEE.Software.PredicateTests

/-- info: 'FP.IEEE.Software.Predicate.table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.Predicate.table

/-- info: 'FP.IEEE.Software.Predicate.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.Predicate.result

/-- info: 'FP.IEEE.Software.compare_infinity_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.compare_infinity_finite

/-- info: 'FP.IEEE.Software.compare_infinities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.compare_infinities

/-- info: 'FP.IEEE.Software.classification' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.classification

/-- info: 'FP.IEEE.Software.queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.queries

/-- info: 'FP.IEEE.Software.sign_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.sign_words

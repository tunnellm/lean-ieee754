import FP.IEEE.Software.TotalOrder

/-! Boundary cases for both predicates. -/
namespace FP.IEEE.Software.OrderTests

example : totalOrder fp32 0x80000000 0 ∧ ¬ totalOrder fp32 0 0x80000000 ∧
    totalOrderMag fp32 0 0x80000000 ∧ totalOrderMag fp32 0x80000000 0 := by decide +kernel

example : totalOrder fp32 0xffc00002 0xffc00001 ∧ totalOrder fp32 0xffc00001 0xff800001 ∧
    totalOrder fp32 0xff800001 0xff800000 ∧ totalOrder fp32 0xff800000 0xff7fffff ∧
    totalOrder fp32 0x80800000 0x807fffff ∧ totalOrder fp32 0x007fffff 0x00800000 ∧
    totalOrder fp32 0x7f7fffff 0x7f800000 ∧ totalOrder fp32 0x7f800000 0x7f800001 ∧
    totalOrder fp32 0x7f800001 0x7fc00001 ∧ totalOrder fp32 0x7fc00001 0x7fc00002 := by
  decide +kernel

example : totalOrder fp64 0xfff8000000000000 0xfff7ffffffffffff ∧
    ¬ totalOrderMag fp64 0xfff8000000000000 0xfff7ffffffffffff ∧
    totalOrder fp64 0x7ff0000000000001 0x7ff0000000000001 ∧
    ¬ totalOrder fp64 0x7ff8000000000001 0x7ff0000000000001 ∧
    totalOrderMag fp64 0x8000000000000001 1 ∧ totalOrderMag fp64 1 0x8000000000000001 := by
  decide +kernel

end FP.IEEE.Software.OrderTests

/-- info: 'FP.IEEE.Software.totalOrder_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.totalOrder_total

/-- info: 'FP.IEEE.Software.totalOrder_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.totalOrder_trans

/-- info: 'FP.IEEE.Software.totalOrder_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.totalOrder_antisymm

/-- info: 'FP.IEEE.Software.totalOrderMag_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.totalOrderMag_abs

/-- info: 'FP.IEEE.Software.totalOrderMag_tie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.totalOrderMag_tie

/-- info: 'FP.IEEE.Software.totalOrder_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.totalOrder_finite

/-- info: 'FP.IEEE.Software.totalOrder_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.totalOrder_nan

/-- info: 'FP.IEEE.Software.totalOrder_nan_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.totalOrder_nan_number

/-- info: 'FP.IEEE.Software.totalOrder_infinity_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.totalOrder_infinity_finite

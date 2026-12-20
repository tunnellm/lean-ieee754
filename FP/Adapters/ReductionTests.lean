import NumericalAdapters.Reduction
import FP.Summation
import FP.IEEE.Software.Arithmetic
import Mathlib.Tactic.NormNum

set_option backward.isDefEq.respectTransparency false
namespace FP.Adapters.ReductionTests
open NumericalAdapters

private def values32 : ℕ → BitVec 32
  | 0 => 0x4c000000#32
  | 1 => 0xcc000000#32
  | _ => 0x3f800000#32

private def add32 (a b : BitVec 32) : BitVec 32 :=
  (IEEE.Software.add IEEE.fp32 .nearestEven a b).value

/-- Midpoint splitting and carrying an odd tail give different IEEE fp32
results on the same three finite inputs, although both have depth two. -/
theorem midpoint_and_carry32 :
    (pairwiseTree 0 3).eval 0#32 add32 values32 = 0#32 ∧
      (ReductionTree.add (.add (.input 0) (.input 1)) (.input 2)).eval
        0#32 add32 values32 = 0x3f800000#32 := by decide +kernel

/-- A first-product dot does not perform a zero addition. A biased operation
makes that extra site observable without invoking any associativity law. -/
theorem first_product_start :
    Reduction.sequentialDot (0 : ℕ) (fun a b => a + b + 1) (· * ·)
      1 (fun _ => 2) (fun _ => 3) = 6 ∧
      (fun a b : ℕ => a + b + 1) 0 (2 * 3) = 7 := by decide +kernel

/-- Three product/cast allowances and two addition allowances are paid
separately; the empty schedule pays neither. -/
theorem leaf_and_site_allowances :
    Reduction.budget (· + ·) (fun _ _ => (1 : ℝ) / 8)
      (fun _ => (1 : ℝ) / 16) (fun _ => 0)
      (.add (.add (.input 0) (.input 1)) (.input 2)) = 7 / 16 ∧
    Reduction.budget (· + ·) (fun _ _ => (1 : ℝ) / 8)
      (fun _ => (1 : ℝ) / 16) (fun _ => 0) .zero = 0 := by
  norm_num [Reduction.budget]

end FP.Adapters.ReductionTests

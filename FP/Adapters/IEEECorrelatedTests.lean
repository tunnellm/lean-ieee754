import FP.Adapters.IEEECorrelated
import FP.IEEE.Boundaries

noncomputable section
namespace FP.Adapters.IEEECorrelatedTests
open FP.IEEE

theorem closed32 :
    CorrelatedProfile id binary32.roundFinite (fun x => |x| < binary32.overflowThreshold)
      (fun _ d => |d| ≤ binary32.unitRoundoff) (fun _ r => |r| ≤ binary32.minSubnormal/2) :=
  IEEECorrelated.closed_profile binary32

theorem strict_slack32 (v theta : ℝ)
    (hv : binary32.unitRoundoff < v) (he : binary32.minSubnormal/2 < theta) :
    CorrelatedProfile id binary32.roundFinite (fun x => |x| < binary32.overflowThreshold)
      (fun _ d => |d| < v) (fun _ r => |r| < theta) :=
  IEEECorrelated.both_slack binary32 v theta hv he

theorem exact32 (x theta : ℝ) (hx : binary32.Representable x) (he : 0 < theta) :
    ∃ d r, CorrelatedWitness (fun d => |d| < binary32.unitRoundoff)
      (fun r => |r| < theta) x (binary32.roundFinite x) d r :=
  (IEEECorrelated.exact_profile binary32 _ theta binary32.unitRoundoff_pos he).bound x hx

theorem native32 (op : BinaryOp) {a b : fp32.Word} {x y : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y)
    (hu : |Spec.binaryExact op x y| < binary32.overflowThreshold) :
    ∃ z d r, fp32.decode? (Software.binary fp32 op .nearestEven a b).value = some z ∧
      CorrelatedWitness (fun d => |d| ≤ binary32.unitRoundoff)
        (fun r => |r| ≤ binary32.minSubnormal/2) (Spec.binaryExact op x y) z d r :=
  IEEECorrelated.binary_closed fp32 op ha hb hu

theorem closed64 :
    CorrelatedProfile id binary64.roundFinite (fun x => |x| < binary64.overflowThreshold)
      (fun _ d => |d| ≤ binary64.unitRoundoff) (fun _ r => |r| ≤ binary64.minSubnormal/2) :=
  IEEECorrelated.closed_profile binary64

theorem strict_slack64 (v theta : ℝ)
    (hv : binary64.unitRoundoff < v) (he : binary64.minSubnormal/2 < theta) :
    CorrelatedProfile id binary64.roundFinite (fun x => |x| < binary64.overflowThreshold)
      (fun _ d => |d| < v) (fun _ r => |r| < theta) :=
  IEEECorrelated.both_slack binary64 v theta hv he

theorem exact64 (x theta : ℝ) (hx : binary64.Representable x) (he : 0 < theta) :
    ∃ d r, CorrelatedWitness (fun d => |d| < binary64.unitRoundoff)
      (fun r => |r| < theta) x (binary64.roundFinite x) d r :=
  (IEEECorrelated.exact_profile binary64 _ theta binary64.unitRoundoff_pos he).bound x hx

theorem native64 (op : BinaryOp) {a b : fp64.Word} {x y : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y)
    (hu : |Spec.binaryExact op x y| < binary64.overflowThreshold) :
    ∃ z d r, fp64.decode? (Software.binary fp64 op .nearestEven a b).value = some z ∧
      CorrelatedWitness (fun d => |d| ≤ binary64.unitRoundoff)
        (fun r => |r| ≤ binary64.minSubnormal/2) (Spec.binaryExact op x y) z d r :=
  IEEECorrelated.binary_closed fp64 op ha hb hu

theorem half_grid_closed (F : Format) :
    CorrelatedWitness (fun d => |d| < F.unitRoundoff)
      (fun r => |r| ≤ F.minSubnormal/2) (F.minSubnormal/2)
      (F.roundFinite (F.minSubnormal/2)) 0 (-(F.minSubnormal/2)) := by
  rw [F.roundFinite_half_minSubnormal]
  constructor
  · ring
  · simpa using F.unitRoundoff_pos
  · rw [abs_neg,abs_of_nonneg (by unfold Format.minSubnormal; positivity)]
  · exact Or.inl rfl

theorem half_grid_strict_false (F : Format) (u : ℝ) (hu : u < 1) :
    ¬ ∃ d r, CorrelatedWitness (fun d => |d| < u)
      (fun r => |r| < F.minSubnormal/2) (F.minSubnormal/2)
      (F.roundFinite (F.minSubnormal/2)) d r := by
  rw [F.roundFinite_half_minSubnormal]
  exact CorrelatedWitness.half_grid_strict_impossible
    (by unfold Format.minSubnormal; positivity) hu

end FP.Adapters.IEEECorrelatedTests

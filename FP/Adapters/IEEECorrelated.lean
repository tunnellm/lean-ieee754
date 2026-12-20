import FP.Adapters.Correlated
import FP.Adapters.IEEENearest
import FP.IEEE.ProductRoundoff

/-! Correlated nearest-even error witnesses. The tiny-input branch uses
delta = 0, while the normal branch uses rho = 0. Closed nominal bounds,
strict slack bounds, and exact-input bounds remain separate profiles. -/
noncomputable section
namespace FP.Adapters.IEEECorrelated
open NumericalAdapters FP.IEEE

theorem closed_profile (F : Format) :
    CorrelatedProfile id F.roundFinite (fun x => |x| < F.overflowThreshold)
      (fun _ d => |d| ≤ F.unitRoundoff) (fun _ r => |r| ≤ F.minSubnormal/2) := by
  constructor
  intro x hu
  by_cases hn : F.minNormal ≤ |x|
  · obtain ⟨d,hd,he⟩ := F.roundFinite_relativeError (Or.inr ⟨hn,hu⟩)
    refine ⟨d,0,⟨by simpa using he,hd,?_,Or.inr rfl⟩⟩
    simp only [abs_zero]
    unfold Format.minSubnormal
    positivity
  · refine ⟨0,F.roundFinite x-x,⟨by dsimp; ring,?_,?_,Or.inl rfl⟩⟩
    · simpa using F.unitRoundoff_pos.le
    · exact F.roundFinite_small_error x (le_of_lt (lt_of_not_ge hn))

theorem relative_slack (F : Format) (v : ℝ) (hv : F.unitRoundoff < v) :
    CorrelatedProfile id F.roundFinite (fun x => |x| < F.overflowThreshold)
      (fun _ d => |d| < v) (fun _ r => |r| ≤ F.minSubnormal/2) := by
  constructor
  intro x hx
  obtain ⟨d,r,h⟩ := (closed_profile F).bound x hx
  exact ⟨d,r,h.strict_relative_of_slack hv le_rfl⟩

theorem both_slack (F : Format) (v theta : ℝ)
    (hv : F.unitRoundoff < v) (he : F.minSubnormal/2 < theta) :
    CorrelatedProfile id F.roundFinite (fun x => |x| < F.overflowThreshold)
      (fun _ d => |d| < v) (fun _ r => |r| < theta) := by
  constructor
  intro x hx
  obtain ⟨d,r,h⟩ := (closed_profile F).bound x hx
  exact ⟨d,r,h.strict_both_of_slack hv he⟩

theorem strong_profile (F : Format) (v theta : ℝ)
    (hv : F.unitRoundoff < v) (he : 0 < theta) :
    CorrelatedProfile id F.roundFinite (IEEECompletion.Strong F)
      (fun _ d => |d| < v) (fun _ r => |r| < theta) := by
  constructor
  intro x hx
  obtain ⟨d,hd,hy⟩ := IEEECompletion.strong_relative F hx
  exact ⟨d,0,⟨by simpa using hy,hd.trans_lt hv,by simpa using he,Or.inr rfl⟩⟩

theorem exact_profile (F : Format) (u theta : ℝ) (hu : 0 < u) (he : 0 < theta) :
    CorrelatedProfile id F.roundFinite F.Representable
      (fun _ d => |d| < u) (fun _ r => |r| < theta) := by
  constructor
  intro x hx
  refine ⟨0,0,⟨?_,by simpa using hu,by simpa using he,Or.inl rfl⟩⟩
  simpa using F.roundFinite_exact hx

theorem binary_closed (I : Interchange) [I.Valid] (op : BinaryOp)
    {a b : I.Word} {x y : ℝ} (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (hu : |Spec.binaryExact op x y| < I.format.overflowThreshold) :
    ∃ z d r, I.decode? (Software.binary I op .nearestEven a b).value = some z ∧
      CorrelatedWitness (fun d => |d| ≤ I.format.unitRoundoff)
        (fun r => |r| ≤ I.format.minSubnormal/2) (Spec.binaryExact op x y) z d r := by
  obtain ⟨d,r,h⟩ := (closed_profile I.format).bound _ hu
  exact ⟨_,d,r,(IEEECompletion.binary_rounding I op ha hb).trans (if_pos hu),h⟩

end FP.Adapters.IEEECorrelated

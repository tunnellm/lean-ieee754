import FP.Adapters.Scalar
import FP.IEEE.Software.Arithmetic

/-! Nearest-even IEEE word adapters. Mixed guards exclude overflow and permit
gradual underflow. Relative guards require each exact operation input to be zero
or in Format.Safe's normal range. These contracts concern decoded values. -/

noncomputable section
namespace FP.Adapters
open NumericalAdapters FP.IEEE

def nearestEvenModel (F : Format) : ScalarModel where
  add := fun x y => F.roundFinite (x + y)
  mul := fun x y => F.roundFinite (x * y)

def nearestEvenExecution (I : Interchange) [I.Valid] : ScalarExecution I.Word where
  decode := I.decode?
  add := fun a b => (Software.add I .nearestEven a b).value
  mul := fun a b => (Software.mul I .nearestEven a b).value

def noOverflowGuards (F : Format) : ScalarGuards where
  add := fun x y => |x + y| < F.overflowThreshold
  mul := fun x y => |x * y| < F.overflowThreshold

def safeGuards (F : Format) : ScalarGuards where
  add := fun x y => F.Safe (x + y)
  mul := fun x y => F.Safe (x * y)

/-- Reuse rational software refinement after extracting exact rational operands
from the existing finite decoder. -/
private theorem binary_from_real (I : Interchange) [I.Valid] (op : BinaryOp)
    (a b : I.Word) (x y : ℝ)
    (ha : I.decode? a = some x) (hb : I.decode? b = some y) :
    I.decode? (Software.binary I op .nearestEven a b).value =
      I.format.round? (Spec.binaryExact op x y) := by
  have hqa := Interchange.Datum.toRat?_decode I a
  have hqb := Interchange.Datum.toRat?_decode I b
  rw [ha] at hqa
  rw [hb] at hqb
  obtain ⟨qa, haq, rfl⟩ := Option.map_eq_some_iff.mp hqa
  obtain ⟨qb, hbq, rfl⟩ := Option.map_eq_some_iff.mp hqb
  exact Software.binary_even_cast I op a b qa qb haq hbq

theorem nearestEven_realizes (I : Interchange) [I.Valid] :
    RealizesOn (nearestEvenExecution I) (nearestEvenModel I.format)
      (noOverflowGuards I.format) := by
  constructor
  · intro a b x y ha hb hg
    have h := binary_from_real I .add a b x y ha hb
    change |x + y| < I.format.overflowThreshold at hg
    have hr : I.format.round? (x + y) = some (I.format.roundFinite (x + y)) := by
      exact if_pos hg
    exact h.trans hr
  · intro a b x y ha hb hg
    have h := binary_from_real I .mul a b x y ha hb
    change |x * y| < I.format.overflowThreshold at hg
    have hr : I.format.round? (x * y) = some (I.format.roundFinite (x * y)) := by
      exact if_pos hg
    exact h.trans hr

theorem nearestEven_relative_realizes (I : Interchange) [I.Valid] :
    RealizesOn (nearestEvenExecution I) (nearestEvenModel I.format)
      (safeGuards I.format) := by
  constructor
  · intro a b x y ha hb hg
    have h := (binary_from_real I .add a b x y ha hb).trans
      (I.format.round?_eq_of_safe hg)
    simpa only [nearestEvenExecution, nearestEvenModel, Software.add, Spec.binaryExact] using h
  · intro a b x y ha hb hg
    have h := (binary_from_real I .mul a b x y ha hb).trans
      (I.format.round?_eq_of_safe hg)
    simpa only [nearestEvenExecution, nearestEvenModel, Software.mul, Spec.binaryExact] using h

theorem nearestEven_mixed_contracts (F : Format) :
    MixedContracts (nearestEvenModel F) (noOverflowGuards F)
      F.unitRoundoff (F.minSubnormal / 2) F.unitRoundoff (F.minSubnormal / 2) := by
  exact ⟨fun x y _ => F.roundFinite_mixed_error (x + y),
    fun x y _ => F.roundFinite_mixed_error (x * y)⟩

theorem nearestEven_relative_contracts (F : Format) :
    RelativeContracts (nearestEvenModel F) (safeGuards F)
      F.unitRoundoff F.unitRoundoff := by
  exact ⟨fun _ _ hg => F.roundFinite_relativeError hg,
    fun _ _ hg => F.roundFinite_relativeError hg⟩

theorem binary32_mixed_adapter :
    RealizesOn (nearestEvenExecution fp32) (nearestEvenModel binary32) (noOverflowGuards binary32) ∧
    MixedContracts (nearestEvenModel binary32) (noOverflowGuards binary32)
      binary32.unitRoundoff (binary32.minSubnormal / 2)
      binary32.unitRoundoff (binary32.minSubnormal / 2) :=
  ⟨nearestEven_realizes fp32, nearestEven_mixed_contracts binary32⟩

theorem binary64_mixed_adapter :
    RealizesOn (nearestEvenExecution fp64) (nearestEvenModel binary64) (noOverflowGuards binary64) ∧
    MixedContracts (nearestEvenModel binary64) (noOverflowGuards binary64)
      binary64.unitRoundoff (binary64.minSubnormal / 2)
      binary64.unitRoundoff (binary64.minSubnormal / 2) :=
  ⟨nearestEven_realizes fp64, nearestEven_mixed_contracts binary64⟩

theorem binary32_relative_adapter :
    RealizesOn (nearestEvenExecution fp32) (nearestEvenModel binary32) (safeGuards binary32) ∧
    RelativeContracts (nearestEvenModel binary32) (safeGuards binary32)
      binary32.unitRoundoff binary32.unitRoundoff :=
  ⟨nearestEven_relative_realizes fp32, nearestEven_relative_contracts binary32⟩

theorem binary64_relative_adapter :
    RealizesOn (nearestEvenExecution fp64) (nearestEvenModel binary64) (safeGuards binary64) ∧
    RelativeContracts (nearestEvenModel binary64) (safeGuards binary64)
      binary64.unitRoundoff binary64.unitRoundoff :=
  ⟨nearestEven_relative_realizes fp64, nearestEven_relative_contracts binary64⟩

end FP.Adapters

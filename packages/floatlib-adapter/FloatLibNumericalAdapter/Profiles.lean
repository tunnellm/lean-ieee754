import FloatLibNumericalAdapter.Operations

/-! Profiles for FloatLib's specified nearest-even operations. Native
representability, normal-input conditions and finite execution are separate. -/
noncomputable section
namespace NumericalAdapters.FloatLibBackend
open FloatLib.Floats.Formats.BinaryInterchange Profiles

def Representable (fmt : FloatFormat) (x : ℝ) : Prop :=
  ∃ a : Model fmt, Model.isFinite a = true ∧ Model.toReal a = x

def Strong (fmt : FloatFormat) (x : ℝ) : Prop :=
  (x = 0 ∨ Model.minNormalAt fmt ≤ |x|) ∨ Representable fmt x

theorem round_exact (fmt : FloatFormat) {x : ℝ} (h : Representable fmt x) :
    Model.roundAt fmt x = x := by
  obtain ⟨a, hf, ha⟩ := h
  rw [← ha]
  exact Model.roundAt_toReal_eq a hf

theorem round_strong (fmt : FloatFormat) {x : ℝ} (h : Strong fmt x) :
    Error.RelativeError (Model.unitRoundoffAt fmt) x (Model.roundAt fmt x) :=
  h.elim (round_relative fmt x) (fun h => exact_relative (unit_nonneg fmt) (round_exact fmt h))

def binaryModel (fmt : FloatFormat) (op : BinaryOp) (i : ℝ × ℝ) : ℝ :=
  Model.roundAt fmt (op.exact i.1 i.2)

theorem binary_relative_profile (fmt : FloatFormat) (op : BinaryOp) :
    RelativeProfile (fun i : ℝ × ℝ => op.exact i.1 i.2) (binaryModel fmt op)
      (fun i => Site fmt op i.1 i.2 ∧ Strong fmt (op.exact i.1 i.2))
      (fun _ => Model.unitRoundoffAt fmt) :=
  ⟨fun _ h => round_strong fmt h.2⟩

theorem binary_mixed_profile (fmt : FloatFormat) (op : BinaryOp) :
    MixedProfile (fun i : ℝ × ℝ => op.exact i.1 i.2) (binaryModel fmt op)
      (fun i => Site fmt op i.1 i.2)
      (fun _ => Model.unitRoundoffAt fmt) (fun _ => Model.underflowErrorAt fmt) :=
  ⟨fun _ _ => round_mixed fmt _⟩

theorem binary_exact_profile (fmt : FloatFormat) (op : BinaryOp) :
    ExactProfile (fun i : ℝ × ℝ => op.exact i.1 i.2) (binaryModel fmt op)
      (fun i => Site fmt op i.1 i.2 ∧ Representable fmt (op.exact i.1 i.2)) :=
  ⟨fun _ h => round_exact fmt h.2⟩

namespace Add
abbrev model (fmt : FloatFormat) := binaryModel fmt .add
abbrev relative_profile (fmt : FloatFormat) := binary_relative_profile fmt .add
abbrev mixed_profile (fmt : FloatFormat) := binary_mixed_profile fmt .add
abbrev exact_profile (fmt : FloatFormat) := binary_exact_profile fmt .add
theorem realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    {a b : Model fmt} {x y : ℝ} (ha : finiteDecode fmt a = some x)
    (hb : finiteDecode fmt b = some y) (hu : |x+y| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    finiteDecode fmt (Model.add a b) = some (model fmt (x,y)) :=
  binary_realizes fmt hfmt .add ha hb ⟨(by intro h; cases h),hu⟩
end Add

namespace Sub
abbrev model (fmt : FloatFormat) := binaryModel fmt .sub
abbrev relative_profile (fmt : FloatFormat) := binary_relative_profile fmt .sub
abbrev mixed_profile (fmt : FloatFormat) := binary_mixed_profile fmt .sub
abbrev exact_profile (fmt : FloatFormat) := binary_exact_profile fmt .sub
theorem realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    {a b : Model fmt} {x y : ℝ} (ha : finiteDecode fmt a = some x)
    (hb : finiteDecode fmt b = some y) (hu : |x-y| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    finiteDecode fmt (Model.sub a b) = some (model fmt (x,y)) :=
  binary_realizes fmt hfmt .sub ha hb ⟨(by intro h; cases h),hu⟩
end Sub

namespace Mul
abbrev model (fmt : FloatFormat) := binaryModel fmt .mul
abbrev relative_profile (fmt : FloatFormat) := binary_relative_profile fmt .mul
abbrev mixed_profile (fmt : FloatFormat) := binary_mixed_profile fmt .mul
abbrev exact_profile (fmt : FloatFormat) := binary_exact_profile fmt .mul
theorem realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    {a b : Model fmt} {x y : ℝ} (ha : finiteDecode fmt a = some x)
    (hb : finiteDecode fmt b = some y) (hu : |x*y| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    finiteDecode fmt (Model.mul a b) = some (model fmt (x,y)) :=
  binary_realizes fmt hfmt .mul ha hb ⟨(by intro h; cases h),hu⟩
end Mul

namespace Div
abbrev model (fmt : FloatFormat) := binaryModel fmt .div
abbrev relative_profile (fmt : FloatFormat) := binary_relative_profile fmt .div
abbrev mixed_profile (fmt : FloatFormat) := binary_mixed_profile fmt .div
abbrev exact_profile (fmt : FloatFormat) := binary_exact_profile fmt .div
theorem realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    {a b : Model fmt} {x y : ℝ} (ha : finiteDecode fmt a = some x)
    (hb : finiteDecode fmt b = some y) (hy : y ≠ 0)
    (hu : |x/y| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    finiteDecode fmt (Model.div a b) = some (model fmt (x,y)) :=
  binary_realizes fmt hfmt .div ha hb ⟨fun _ => hy,hu⟩
end Div

namespace Sqrt
def model (fmt : FloatFormat) (x : ℝ) : ℝ := Model.roundAt fmt (Real.sqrt x)
theorem relative_profile (fmt : FloatFormat) :
    RelativeProfile Real.sqrt (model fmt)
      (fun x => 0 ≤ x ∧ Strong fmt (Real.sqrt x)) (fun _ => Model.unitRoundoffAt fmt) :=
  ⟨fun _ h => round_strong fmt h.2⟩
theorem mixed_profile (fmt : FloatFormat) :
    MixedProfile Real.sqrt (model fmt) (fun x => 0 ≤ x)
      (fun _ => Model.unitRoundoffAt fmt) (fun _ => Model.underflowErrorAt fmt) :=
  ⟨fun _ _ => round_mixed fmt _⟩
theorem exact_profile (fmt : FloatFormat) :
    ExactProfile Real.sqrt (model fmt) (fun x => 0 ≤ x ∧ Representable fmt (Real.sqrt x)) :=
  ⟨fun _ h => round_exact fmt h.2⟩
export NumericalAdapters.FloatLibBackend (sqrt_realizes)
theorem realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    {a : Model fmt} {x : ℝ} (ha : finiteDecode fmt a = some x) (hx : 0 ≤ x) :
    finiteDecode fmt (Model.sqrt a) = some (model fmt x) :=
  sqrt_realizes fmt hfmt ha hx
end Sqrt

namespace FMA
def exact (i : ℝ × ℝ × ℝ) : ℝ := i.1*i.2.1+i.2.2
def model (fmt : FloatFormat) (i : ℝ × ℝ × ℝ) : ℝ := Model.roundAt fmt (exact i)
theorem relative_profile (fmt : FloatFormat) :
    RelativeProfile exact (model fmt)
      (fun i => |exact i| ≤ Model.toReal (Model.posMaxFinite fmt) ∧ Strong fmt (exact i))
      (fun _ => Model.unitRoundoffAt fmt) :=
  ⟨fun _ h => round_strong fmt h.2⟩
theorem mixed_profile (fmt : FloatFormat) :
    MixedProfile exact (model fmt) (fun i => |exact i| ≤ Model.toReal (Model.posMaxFinite fmt))
      (fun _ => Model.unitRoundoffAt fmt) (fun _ => Model.underflowErrorAt fmt) :=
  ⟨fun _ _ => round_mixed fmt _⟩
theorem exact_profile (fmt : FloatFormat) :
    ExactProfile exact (model fmt)
      (fun i => |exact i| ≤ Model.toReal (Model.posMaxFinite fmt) ∧ Representable fmt (exact i)) :=
  ⟨fun _ h => round_exact fmt h.2⟩
export NumericalAdapters.FloatLibBackend (fmaRun fma_realizes)
def run {fmt : FloatFormat} (a b c : Model fmt) : Model fmt := fmaRun a b c
theorem realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    {a b c : Model fmt} {x y z : ℝ}
    (ha : finiteDecode fmt a = some x) (hb : finiteDecode fmt b = some y)
    (hc : finiteDecode fmt c = some z)
    (hu : |x*y+z| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    finiteDecode fmt (run a b c) = some (model fmt (x,y,z)) :=
  fma_realizes fmt hfmt ha hb hc hu
end FMA

abbrev binary32 := FloatFormat.binary32
abbrev binary64 := FloatFormat.binary64

end NumericalAdapters.FloatLibBackend

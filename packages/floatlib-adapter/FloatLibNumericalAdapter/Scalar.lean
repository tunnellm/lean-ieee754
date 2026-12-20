import NumericalAdapterCore
import FloatLibNumericalAdapter.Decode
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel

/-! FloatLib nearest-even add/multiply adapters for the portable scalar contracts.
The consumer imports the neutral core under FloatLib's own pin.
Finiteness is derived from explicit magnitude guards, rather than assumed of the output. -/

noncomputable section
namespace NumericalAdapters.FloatLibBackend
open NumericalAdapters FloatLib.Floats.Formats.BinaryInterchange


def execution (fmt : FloatFormat) : ScalarExecution (Model fmt) where
  decode := finiteDecode fmt
  add := Model.add
  mul := Model.mul

def model (fmt : FloatFormat) : ScalarModel where
  add := fun x y => Model.roundAt fmt (x + y)
  mul := fun x y => Model.roundAt fmt (x * y)

def rangeGuards (fmt : FloatFormat) : ScalarGuards where
  add := fun x y => |x| + |y| ≤ Model.toReal (Model.posMaxFinite fmt)
  mul := fun x y => |x| * |y| ≤ Model.toReal (Model.posMaxFinite fmt)

def relativeGuards (fmt : FloatFormat) : ScalarGuards where
  add := fun x y => (rangeGuards fmt).add x y ∧
    (x + y = 0 ∨ Model.minNormalAt fmt ≤ |x + y|)
  mul := fun x y => (rangeGuards fmt).mul x y ∧
    (x * y = 0 ∨ Model.minNormalAt fmt ≤ |x * y|)

theorem finiteDecode_some {fmt : FloatFormat} {a : Model fmt} {x : ℝ}
    (h : finiteDecode fmt a = some x) : Model.isFinite a = true ∧ Model.toReal a = x := by
  unfold finiteDecode at h
  split_ifs at h with hf
  exact ⟨hf, Option.some.inj h⟩

theorem realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    RealizesOn (execution fmt) (model fmt) (rangeGuards fmt) := by
  constructor
  · intro a b x y ha hb hg
    obtain ⟨hfa, hax⟩ := finiteDecode_some ha
    obtain ⟨hfb, hby⟩ := finiteDecode_some hb
    change |x| + |y| ≤ Model.toReal (Model.posMaxFinite fmt) at hg
    have hfin := Model.isFinite_add_of_abs_add_le_posMaxFinite a b hfmt hfa hfb
      (by simpa only [hax, hby] using hg)
    have hval := Model.toReal_add_eq_roundAt a b hfmt hfa hfb hfin
    change finiteDecode fmt (Model.add a b) = some (Model.roundAt fmt (x + y))
    rw [finiteDecode, ite_eq_left hfin, hval, hax, hby]
  · intro a b x y ha hb hg
    obtain ⟨hfa, hax⟩ := finiteDecode_some ha
    obtain ⟨hfb, hby⟩ := finiteDecode_some hb
    change |x| * |y| ≤ Model.toReal (Model.posMaxFinite fmt) at hg
    have hfin := Model.isFinite_mul_of_abs_mul_le_posMaxFinite a b hfmt hfa hfb
      (by simpa only [hax, hby] using hg)
    have hval := Model.toReal_mul_eq_roundAt a b hfmt hfa hfb hfin
    change finiteDecode fmt (Model.mul a b) = some (Model.roundAt fmt (x * y))
    rw [finiteDecode, ite_eq_left hfin, hval, hax, hby]

theorem relative_realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) :
    RealizesOn (execution fmt) (model fmt) (relativeGuards fmt) := by
  exact ⟨fun a b x y ha hb hg => (realizes fmt hfmt).add a b x y ha hb hg.1,
    fun a b x y ha hb hg => (realizes fmt hfmt).mul a b x y ha hb hg.1⟩

theorem unit_nonneg (fmt : FloatFormat) : 0 ≤ Model.unitRoundoffAt fmt := by
  rw [Model.unitRoundoffAt_eq]
  positivity

theorem underflow_nonneg (fmt : FloatFormat) : 0 ≤ Model.underflowErrorAt fmt := by
  rw [Model.underflowErrorAt_eq]
  positivity

theorem round_mixed (fmt : FloatFormat) (x : ℝ) :
    Error.MixedError (Model.unitRoundoffAt fmt) (Model.underflowErrorAt fmt)
      x (Model.roundAt fmt x) := by
  obtain ⟨delta, rho, hval, hd, hr, _⟩ := Model.roundAt_standardModel fmt x
  exact (Error.mixedError_decomposition (unit_nonneg fmt) (underflow_nonneg fmt)).mpr
    ⟨delta, rho, hd, hr, hval⟩

theorem round_relative (fmt : FloatFormat) (x : ℝ)
    (hx : x = 0 ∨ Model.minNormalAt fmt ≤ |x|) :
    Error.RelativeError (Model.unitRoundoffAt fmt) x (Model.roundAt fmt x) := by
  apply Error.relativeError_of_abs (unit_nonneg fmt)
  rcases hx with rfl | hn
  · simp only [Model.roundAt_zero, sub_self, abs_zero, mul_zero, le_refl]
  · have h := Model.abs_roundAt_sub_le fmt x
    have hu := Model.ulpAt_le_of_minNormalAt_le fmt hn
    rw [← Model.two_mul_unitRoundoffAt] at hu
    change |Model.roundAt fmt x - x| ≤ Model.ulpAt fmt x / 2 at h
    nlinarith

theorem mixed_contracts (fmt : FloatFormat) :
    MixedContracts (model fmt) (rangeGuards fmt)
      (Model.unitRoundoffAt fmt) (Model.underflowErrorAt fmt)
      (Model.unitRoundoffAt fmt) (Model.underflowErrorAt fmt) :=
  ⟨fun x y _ => round_mixed fmt (x + y), fun x y _ => round_mixed fmt (x * y)⟩

theorem relative_contracts (fmt : FloatFormat) :
    RelativeContracts (model fmt) (relativeGuards fmt)
      (Model.unitRoundoffAt fmt) (Model.unitRoundoffAt fmt) :=
  ⟨fun x y hg => round_relative fmt (x + y) hg.2,
    fun x y hg => round_relative fmt (x * y) hg.2⟩

theorem binary32_mixed_adapter :
    RealizesOn (execution FloatFormat.binary32) (model FloatFormat.binary32)
      (rangeGuards FloatFormat.binary32) ∧
    MixedContracts (model FloatFormat.binary32) (rangeGuards FloatFormat.binary32)
      (Model.unitRoundoffAt FloatFormat.binary32) (Model.underflowErrorAt FloatFormat.binary32)
      (Model.unitRoundoffAt FloatFormat.binary32) (Model.underflowErrorAt FloatFormat.binary32) :=
  ⟨realizes _ FloatFormat.isIEEE_binary32, mixed_contracts _⟩

theorem binary64_mixed_adapter :
    RealizesOn (execution FloatFormat.binary64) (model FloatFormat.binary64)
      (rangeGuards FloatFormat.binary64) ∧
    MixedContracts (model FloatFormat.binary64) (rangeGuards FloatFormat.binary64)
      (Model.unitRoundoffAt FloatFormat.binary64) (Model.underflowErrorAt FloatFormat.binary64)
      (Model.unitRoundoffAt FloatFormat.binary64) (Model.underflowErrorAt FloatFormat.binary64) :=
  ⟨realizes _ FloatFormat.isIEEE_binary64, mixed_contracts _⟩

theorem binary32_relative_adapter :
    RealizesOn (execution FloatFormat.binary32) (model FloatFormat.binary32)
      (relativeGuards FloatFormat.binary32) ∧
    RelativeContracts (model FloatFormat.binary32) (relativeGuards FloatFormat.binary32)
      (Model.unitRoundoffAt FloatFormat.binary32) (Model.unitRoundoffAt FloatFormat.binary32) :=
  ⟨relative_realizes _ FloatFormat.isIEEE_binary32, relative_contracts _⟩

theorem binary64_relative_adapter :
    RealizesOn (execution FloatFormat.binary64) (model FloatFormat.binary64)
      (relativeGuards FloatFormat.binary64) ∧
    RelativeContracts (model FloatFormat.binary64) (relativeGuards FloatFormat.binary64)
      (Model.unitRoundoffAt FloatFormat.binary64) (Model.unitRoundoffAt FloatFormat.binary64) :=
  ⟨relative_realizes _ FloatFormat.isIEEE_binary64, relative_contracts _⟩

end NumericalAdapters.FloatLibBackend

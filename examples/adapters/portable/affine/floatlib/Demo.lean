import AffineProof
import FloatLibNumericalAdapter
import FloatLibFormatBounds

noncomputable section
namespace PortableAffineFloatLib
open NumericalAdapters NumericalAdapters.Error NumericalAdapters.Profiles
open NumericalAdapters.Normality NumericalAdapters.Schedule
open FloatLib.Floats.Formats.BinaryInterchange FloatLibBackend

theorem realizes (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (half two : Model fmt)
    (hhalf : (finiteDecode fmt) half = some (1/2 : ℝ)) (htwo : (finiteDecode fmt) two = some (2 : ℝ))
    (hmax : 20 ≤ Model.toReal (Model.posMaxFinite fmt))
    {a : Model fmt} {s : ℝ} (ha : (finiteDecode fmt) a = some s)
    (hg : RoundingInput 1 20 (PortableAffine.exactStep s)) :
    (finiteDecode fmt) (FMA.run a half two) = some (Model.roundAt fmt (PortableAffine.exactStep s)) := by
  have heq : s*(1/2)+2 = PortableAffine.exactStep s := by dsimp [PortableAffine.exactStep];ring
  have hu : |PortableAffine.exactStep s| < 20 := by
    rcases hg with hz | hg
    · rw [hz,abs_zero];norm_num
    · exact hg.2
  simpa only [FMA.model,FMA.exact,heq] using FMA.realizes fmt hfmt ha hhalf htwo (by rw [heq];exact (hu.le.trans hmax))

theorem mixed (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (half two : Model fmt)
    (hhalf : (finiteDecode fmt) half = some (1/2 : ℝ)) (htwo : (finiteDecode fmt) two = some (2 : ℝ))
    (bounds : FloatLibFormatBounds.Bounds fmt)
    {initial : Model fmt} {s : ℝ} (hi : (finiteDecode fmt) initial = some s)
    (hs : PortableAffine.Invariant s) (n : ℕ) :
    (finiteDecode fmt) (recurrence (fun _ a => FMA.run a half two) initial n) =
        some (recurrence (fun _ s => Model.roundAt fmt (PortableAffine.exactStep s)) s n) ∧
    |recurrence (fun _ s => Model.roundAt fmt (PortableAffine.exactStep s)) s n -
      recurrence (fun _ s => PortableAffine.exactStep s) s n| ≤
        2*(5*Model.unitRoundoffAt fmt+Model.underflowErrorAt fmt) ∧
    PortableAffine.Invariant
      (recurrence (fun _ s => Model.roundAt fmt (PortableAffine.exactStep s)) s n) ∧
    (∀ k, k < n →
      RoundingInput 1 20
        (PortableAffine.exactStep (recurrence (fun _ s => Model.roundAt fmt (PortableAffine.exactStep s)) s k)) ∧
      NormalStorage 1 (finiteDecode fmt) (FMA.run (recurrence (fun _ a => FMA.run a half two) initial k) half two)) :=
  PortableAffine.mixed_execution (finiteDecode fmt) (fun _ a => FMA.run a half two)
    (fun _ => Model.roundAt fmt) (unit_nonneg fmt)
    (by linarith [bounds.unit]) (underflow_nonneg fmt)
    (by linarith [bounds.floor])
    (fun _ x _ => round_mixed fmt x)
    (fun _ a s ha hg => realizes fmt hfmt half two hhalf htwo bounds.maximum ha hg) hi hs n

theorem relative (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (half two : Model fmt)
    (hhalf : (finiteDecode fmt) half = some (1/2 : ℝ)) (htwo : (finiteDecode fmt) two = some (2 : ℝ))
    (bounds : FloatLibFormatBounds.Bounds fmt)
    {initial : Model fmt} {s : ℝ} (hi : (finiteDecode fmt) initial = some s)
    (hs : PortableAffine.Invariant s) (n : ℕ) :
    (finiteDecode fmt) (recurrence (fun _ a => FMA.run a half two) initial n) =
        some (recurrence (fun _ s => Model.roundAt fmt (PortableAffine.exactStep s)) s n) ∧
    |recurrence (fun _ s => Model.roundAt fmt (PortableAffine.exactStep s)) s n -
      recurrence (fun _ s => PortableAffine.exactStep s) s n| ≤ 10*Model.unitRoundoffAt fmt ∧
    PortableAffine.Invariant
      (recurrence (fun _ s => Model.roundAt fmt (PortableAffine.exactStep s)) s n) ∧
    (∀ k, k < n →
      RoundingInput 1 20
        (PortableAffine.exactStep (recurrence (fun _ s => Model.roundAt fmt (PortableAffine.exactStep s)) s k)) ∧
      NormalStorage 1 (finiteDecode fmt) (FMA.run (recurrence (fun _ a => FMA.run a half two) initial k) half two)) := by
  apply PortableAffine.relative_execution (finiteDecode fmt) (fun _ a => FMA.run a half two)
    (fun _ => Model.roundAt fmt) (unit_nonneg fmt) (by linarith [bounds.unit])
    _ (fun _ a s ha hg => realizes fmt hfmt half two hhalf htwo bounds.maximum ha hg) hi hs n
  intro k x hx
  apply round_relative fmt x
  rcases hx with hz | hx
  · exact Or.inl hz
  · exact Or.inr (by linarith [bounds.minimum,hx.1])

abbrev mixed32 {initial : Model FloatFormat.binary32} {s : ℝ} (half two : Model FloatFormat.binary32)
    (hhalf : (finiteDecode FloatFormat.binary32) half = some (1/2 : ℝ))
    (htwo : (finiteDecode FloatFormat.binary32) two = some (2 : ℝ)) :=
  mixed FloatFormat.binary32 FloatFormat.isIEEE_binary32 half two hhalf htwo FloatLibFormatBounds.bounds32 (initial := initial) (s := s)

abbrev relative32 {initial : Model FloatFormat.binary32} {s : ℝ} (half two : Model FloatFormat.binary32)
    (hhalf : (finiteDecode FloatFormat.binary32) half = some (1/2 : ℝ))
    (htwo : (finiteDecode FloatFormat.binary32) two = some (2 : ℝ)) :=
  relative FloatFormat.binary32 FloatFormat.isIEEE_binary32 half two hhalf htwo FloatLibFormatBounds.bounds32 (initial := initial) (s := s)

abbrev mixed64 {initial : Model FloatFormat.binary64} {s : ℝ} (half two : Model FloatFormat.binary64)
    (hhalf : (finiteDecode FloatFormat.binary64) half = some (1/2 : ℝ))
    (htwo : (finiteDecode FloatFormat.binary64) two = some (2 : ℝ)) :=
  mixed FloatFormat.binary64 FloatFormat.isIEEE_binary64 half two hhalf htwo FloatLibFormatBounds.bounds64 (initial := initial) (s := s)

abbrev relative64 {initial : Model FloatFormat.binary64} {s : ℝ} (half two : Model FloatFormat.binary64)
    (hhalf : (finiteDecode FloatFormat.binary64) half = some (1/2 : ℝ))
    (htwo : (finiteDecode FloatFormat.binary64) two = some (2 : ℝ)) :=
  relative FloatFormat.binary64 FloatFormat.isIEEE_binary64 half two hhalf htwo FloatLibFormatBounds.bounds64 (initial := initial) (s := s)


end PortableAffineFloatLib

/-- info: 'PortableAffineFloatLib.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffineFloatLib.mixed32

/-- info: 'PortableAffineFloatLib.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffineFloatLib.mixed64

/-- info: 'PortableAffineFloatLib.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffineFloatLib.relative32

/-- info: 'PortableAffineFloatLib.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffineFloatLib.relative64

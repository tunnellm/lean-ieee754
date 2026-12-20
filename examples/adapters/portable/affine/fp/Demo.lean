import AffineProof
import FPAdapter
import FPFormatBounds

noncomputable section
namespace PortableAffineFP
open NumericalAdapters NumericalAdapters.Error NumericalAdapters.Profiles
open NumericalAdapters.Normality NumericalAdapters.Schedule
open FP.IEEE FPBackend

theorem realizes (I : Interchange) [I.Valid] (half two : I.Word)
    (hhalf : I.decode? half = some (1/2 : ℝ)) (htwo : I.decode? two = some (2 : ℝ))
    (hmax : 20 < I.format.overflowThreshold)
    {a : I.Word} {s : ℝ} (ha : I.decode? a = some s)
    (hg : RoundingInput 1 20 (PortableAffine.exactStep s)) :
    I.decode? (FMA.run I a half two) = some (I.format.roundFinite (PortableAffine.exactStep s)) := by
  have heq : s*(1/2)+2 = PortableAffine.exactStep s := by dsimp [PortableAffine.exactStep];ring
  have hu : |PortableAffine.exactStep s| < 20 := by
    rcases hg with hz | hg
    · rw [hz,abs_zero];norm_num
    · exact hg.2
  simpa only [heq] using FMA.realizes I ha hhalf htwo (by rw [heq];exact hu.trans hmax)

theorem mixed (I : Interchange) [I.Valid] (half two : I.Word)
    (hhalf : I.decode? half = some (1/2 : ℝ)) (htwo : I.decode? two = some (2 : ℝ))
    (bounds : FPFormatBounds.Bounds I.format)
    {initial : I.Word} {s : ℝ} (hi : I.decode? initial = some s)
    (hs : PortableAffine.Invariant s) (n : ℕ) :
    I.decode? (recurrence (fun _ a => FMA.run I a half two) initial n) =
        some (recurrence (fun _ s => I.format.roundFinite (PortableAffine.exactStep s)) s n) ∧
    |recurrence (fun _ s => I.format.roundFinite (PortableAffine.exactStep s)) s n -
      recurrence (fun _ s => PortableAffine.exactStep s) s n| ≤
        2*(5*I.format.unitRoundoff+I.format.minSubnormal/2) ∧
    PortableAffine.Invariant
      (recurrence (fun _ s => I.format.roundFinite (PortableAffine.exactStep s)) s n) ∧
    (∀ k, k < n →
      RoundingInput 1 20
        (PortableAffine.exactStep (recurrence (fun _ s => I.format.roundFinite (PortableAffine.exactStep s)) s k)) ∧
      NormalStorage 1 I.decode? (FMA.run I (recurrence (fun _ a => FMA.run I a half two) initial k) half two)) :=
  PortableAffine.mixed_execution I.decode? (fun _ a => FMA.run I a half two)
    (fun _ => I.format.roundFinite) I.format.unitRoundoff_pos.le
    (by linarith [bounds.unit]) (by unfold Format.minSubnormal;positivity)
    (by linarith [bounds.floor])
    (fun _ x _ => I.format.roundFinite_mixed_error x)
    (fun _ a s ha hg => realizes I half two hhalf htwo bounds.maximum ha hg) hi hs n

theorem relative (I : Interchange) [I.Valid] (half two : I.Word)
    (hhalf : I.decode? half = some (1/2 : ℝ)) (htwo : I.decode? two = some (2 : ℝ))
    (bounds : FPFormatBounds.Bounds I.format)
    {initial : I.Word} {s : ℝ} (hi : I.decode? initial = some s)
    (hs : PortableAffine.Invariant s) (n : ℕ) :
    I.decode? (recurrence (fun _ a => FMA.run I a half two) initial n) =
        some (recurrence (fun _ s => I.format.roundFinite (PortableAffine.exactStep s)) s n) ∧
    |recurrence (fun _ s => I.format.roundFinite (PortableAffine.exactStep s)) s n -
      recurrence (fun _ s => PortableAffine.exactStep s) s n| ≤ 10*I.format.unitRoundoff ∧
    PortableAffine.Invariant
      (recurrence (fun _ s => I.format.roundFinite (PortableAffine.exactStep s)) s n) ∧
    (∀ k, k < n →
      RoundingInput 1 20
        (PortableAffine.exactStep (recurrence (fun _ s => I.format.roundFinite (PortableAffine.exactStep s)) s k)) ∧
      NormalStorage 1 I.decode? (FMA.run I (recurrence (fun _ a => FMA.run I a half two) initial k) half two)) := by
  apply PortableAffine.relative_execution I.decode? (fun _ a => FMA.run I a half two)
    (fun _ => I.format.roundFinite) I.format.unitRoundoff_pos.le (by linarith [bounds.unit])
    _ (fun _ a s ha hg => realizes I half two hhalf htwo bounds.maximum ha hg) hi hs n
  intro k x hx
  apply I.format.roundFinite_relativeError
  rcases hx with hz | hx
  · exact Or.inl hz
  · exact Or.inr ⟨by linarith [bounds.minimum,hx.1], hx.2.trans bounds.maximum⟩

abbrev mixed32 {initial : FPBackend.binary32.Word} {s : ℝ} (half two : FPBackend.binary32.Word)
    (hhalf : (FPBackend.binary32.decode?) half = some (1/2 : ℝ))
    (htwo : (FPBackend.binary32.decode?) two = some (2 : ℝ)) :=
  mixed FPBackend.binary32 half two hhalf htwo FPFormatBounds.bounds32 (initial := initial) (s := s)

abbrev relative32 {initial : FPBackend.binary32.Word} {s : ℝ} (half two : FPBackend.binary32.Word)
    (hhalf : (FPBackend.binary32.decode?) half = some (1/2 : ℝ))
    (htwo : (FPBackend.binary32.decode?) two = some (2 : ℝ)) :=
  relative FPBackend.binary32 half two hhalf htwo FPFormatBounds.bounds32 (initial := initial) (s := s)

abbrev mixed64 {initial : FPBackend.binary64.Word} {s : ℝ} (half two : FPBackend.binary64.Word)
    (hhalf : (FPBackend.binary64.decode?) half = some (1/2 : ℝ))
    (htwo : (FPBackend.binary64.decode?) two = some (2 : ℝ)) :=
  mixed FPBackend.binary64 half two hhalf htwo FPFormatBounds.bounds64 (initial := initial) (s := s)

abbrev relative64 {initial : FPBackend.binary64.Word} {s : ℝ} (half two : FPBackend.binary64.Word)
    (hhalf : (FPBackend.binary64.decode?) half = some (1/2 : ℝ))
    (htwo : (FPBackend.binary64.decode?) two = some (2 : ℝ)) :=
  relative FPBackend.binary64 half two hhalf htwo FPFormatBounds.bounds64 (initial := initial) (s := s)


end PortableAffineFP

/-- info: 'PortableAffineFP.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffineFP.mixed32

/-- info: 'PortableAffineFP.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffineFP.mixed64

/-- info: 'PortableAffineFP.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffineFP.relative32

/-- info: 'PortableAffineFP.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PortableAffineFP.relative64

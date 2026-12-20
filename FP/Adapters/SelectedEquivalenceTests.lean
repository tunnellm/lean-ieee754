import FP.Adapters.SelectedEquivalence

namespace FP.Adapters.Selected.EquivalenceTests
open FP.IEEE NumericalAdapters

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

example : let r := (add fp32 .nearestEven).rich
          let a := r.apply (0x3f800000#32, 0#32)
          let b := r.apply (0x3f800000#32, 0x33800000#32)
          a.word = b.word ∧ a.flags.map (· .inexact) = some false ∧
            b.flags.map (· .inexact) = some true := by decide +kernel

example : let r := (add fp32 .nearestEven).rich
          let a := r.apply (0x7fc00001#32,0#32)
          let b := r.apply (0x7fc00002#32,0#32)
          a.finiteOnly = none ∧ b.finiteOnly = none ∧
            a.observed ≠ b.observed := by
  refine ⟨rfl,rfl,?_⟩
  change Observation.nan false false 1#22 ≠ Observation.nan false false 2#22
  simp [Observation.nan_eq]

private def x : ℕ → fp32.Word
  | 0 => 0x4c000000#32
  | 1 => 0xcc000000#32
  | _ => 0x3f800000#32

example : ¬Outcome.Bitwise (RichIEEE.encoding fp32) (RichIEEE.encoding fp32)
    (sum fp32 .nearestEven x (sequentialTree 0 3)) (sum fp32 .nearestEven x (pairwiseTree 0 3)) := by
  intro h
  have he : (sum fp32 .nearestEven x (sequentialTree 0 3)).word =
      (sum fp32 .nearestEven x (pairwiseTree 0 3)).word :=
    (RichIEEE.encoding fp32).exact.injective h
  exact (by decide +kernel : (sum fp32 .nearestEven x (sequentialTree 0 3)).word.toNat ≠
    (sum fp32 .nearestEven x (pairwiseTree 0 3)).word.toNat) (congrArg BitVec.toNat he)

end FP.Adapters.Selected.EquivalenceTests

/-- info: 'FP.Adapters.Selected.same_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Selected.same_binary

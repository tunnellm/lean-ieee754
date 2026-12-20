import RichProof
import FloatLibNumericalAdapter

noncomputable section
namespace RichFloatLib
open NumericalAdapters NumericalAdapters.FloatLibBackend
open FloatLib.Floats.Formats.BinaryInterchange

def select {S : Type} {F : FloatFormat} (f : Rich.Family S F) :
    RichProof.Selection S (Model F) ℕ (finiteDecode F) :=
  ⟨f.rules, f.supplier, rfl⟩

abbrev backend : RichProof.Backend where
  W32 := Model .binary32
  W64 := Model .binary64
  P32 := ℕ
  P64 := ℕ
  decode32 := finiteDecode .binary32
  decode64 := finiteDecode .binary64
  zero32 := Model.posZero _
  zero64 := Model.posZero _
  zero32_finite := by simp [finiteDecode, Model.toReal_posZero .binary32 (by decide)]
  zero64_finite := by simp [finiteDecode, Model.toReal_posZero .binary64 (by decide)]
  u32 := Model.unitRoundoffAt .binary32
  eta32 := Model.underflowErrorAt .binary32
  u64 := Model.unitRoundoffAt .binary64
  eta64 := Model.underflowErrorAt .binary64
  u32_nonneg := by rw [Model.unitRoundoffAt_eq]; positivity
  eta32_nonneg := by rw [Model.underflowErrorAt_eq]; positivity
  u64_nonneg := by rw [Model.unitRoundoffAt_eq]; positivity
  add32 := ⟨select (Rich.binary .binary32 .add),
    Rich.binaryProfile .binary32 (by decide) .add, Bindings.add_mixed .binary32 (by decide)⟩
  mul32 := ⟨select (Rich.binary .binary32 .mul),
    Rich.binaryProfile .binary32 (by decide) .mul, Bindings.mul_mixed .binary32 (by decide)⟩
  sub32 := ⟨select (Rich.binary .binary32 .sub),
    Rich.binaryProfile .binary32 (by decide) .sub, Bindings.sub_mixed .binary32 (by decide)⟩
  div32 := ⟨select (Rich.binary .binary32 .div),
    Rich.binaryProfile .binary32 (by decide) .div, Bindings.div_mixed .binary32 (by decide)⟩
  fma32 := ⟨select (Rich.fma .binary32),
    Rich.fmaProfile .binary32 (by decide), Bindings.fma_mixed .binary32 (by decide)⟩
  add64 := ⟨select (Rich.binary .binary64 .add),
    Rich.binaryProfile .binary64 (by decide) .add, Bindings.add_mixed .binary64 (by decide)⟩
  widen := select (Rich.convert .binary32 .binary64)
  widen_exact := Rich.widen .nearestEven
  narrow := ⟨select (Rich.convert .binary64 .binary32),
    Rich.castProfile .binary32 (by decide) .binary64,
    Bindings.convert_mixed .binary64 .binary32 (by decide)⟩

-- All these proofs use the same certified numerical operations and their local reports.
abbrev sequential_sum := @RichProof.Backend.sequential_sum backend
abbrev tree_sum := @RichProof.Backend.tree_sum backend
abbrev separate_dot := @RichProof.Backend.separate_dot backend
abbrev fused_dot := @RichProof.Backend.fused_dot backend
abbrev tree_dot := @RichProof.Backend.tree_dot backend
abbrev separate_horner := @RichProof.Backend.separate_horner backend
abbrev fused_horner := @RichProof.Backend.fused_horner backend
abbrev mixed_sum := @RichProof.Backend.mixed_sum backend
abbrev triangular_backward := @RichProof.Backend.triangular_backward backend

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def w (n : ℕ) : Model .binary32 := Model.ofNatBits n
private def one := w 0x3f800000
private def halfUlp := w 0x33800000
private def incoming := FlagSet.single .divideByZero

-- The same inputs lose the two half ulps individually in the left fold.
private def a (i : ℕ) := if i = 0 then one else halfUlp

theorem grouping :
    let s := ReportedSum.sequential backend.add backend.zero32 a 0 3
    let t := ReportedSum.tree backend.add backend.zero32 a
      (.add (.input 0) (.add (.input 1) (.input 2)))
    s.log.value = one ∧ t.log.value = w 0x3f800001 ∧
    Logged.finish incoming s.log .inexact = true ∧
    Logged.finish incoming t.log .inexact = false ∧
    Logged.finish incoming t.log .divideByZero = true := by decide +kernel

theorem quieting :
    let r := ReportedSum.tree backend.add backend.zero32
      (fun i => if i = 0 then w 0xff800123 else one) (.add (.input 0) (.input 1))
    let o := Logged.observe r.log backend.add.val.reader incoming
    o.word = w 0xffc00123 ∧ o.flags.map (· .invalid) = some true ∧
      o.flags.map (· .divideByZero) = some true := by decide +kernel

theorem signed_zero :
    let r := ReportedSum.sequential backend.add backend.zero32 (fun _ => w 0x80000000) 0 1
    r.log.value = w 0x80000000 ∧ r.log.sites.length = 0 := by decide +kernel

-- One product rounds to 1. Fusing preserves its residual of -2^-46.
theorem fusion :
    let x := w 0x3f800001
    let y := w 0x3f7ffffe
    let z := w 0xbf800000
    let s := ReportedHorner.separate backend.mul backend.add x y [z]
    let t := ReportedHorner.fused backend.fma x y [z]
    s.log.value = w 0 ∧ t.log.value = w 0xa8800000 ∧
      Logged.finish incoming s.log .inexact = true ∧
      Logged.finish incoming t.log .inexact = false := by decide +kernel

theorem tiny_dot :
    let r := ReportedDot.separate backend.mul backend.add backend.zero32
      (fun _ => w 1) (fun _ => w 0x3f000000) 1
    r.log.value = w 0 ∧ Logged.finish incoming r.log .underflow = true ∧
      Logged.finish incoming r.log .inexact = true := by decide +kernel

theorem narrow_tie :
    let r := ReportedMixed.run backend.widen.chosen backend.addWide backend.narrowOp
      backend.zero64 [one, halfUlp]
    r.log.value = one ∧ Logged.finish incoming r.log .inexact = true ∧
      r.log.sites.length = 5 := by decide +kernel

private def solve (mask : ReportedTriangular.Masking) :=
  ReportedTriangular.run (backend.triangularOps 1) mask backend.zero32
    (fun _ _ => w 0x7f800000) (fun _ => one) (fun _ => w 0) 1

theorem masking :
    Logged.finish incoming (solve .evaluateZero).log .invalid = true ∧
    Logged.finish FlagSet.clear (solve .skip).log .invalid = false ∧
    Logged.finish FlagSet.clear (solve .skip).log .divideByZero = true ∧
    (solve .skip).log.value 0 = w 0x7f800000 := by decide +kernel

theorem unsupported : (Rich.binary .binary32 .add).supplier.lookup .nearestAway = none :=
  ((Rich.binary .binary32 .add).unsupported _).mpr rfl

theorem omitted (x y : Model .binary32) :
    (((Bindings.add .binary32 (by decide)).withReader (Rich.reader .binary32)).apply (x,y)).flags =
      none := rfl

private theorem decode_one : finiteDecode .binary32 one = some 1 := by
  have hf : Model.isFinite one = true := by decide +kernel
  have hd : Model.toDyadic? one = some ⟨false,8388608,-23⟩ := by decide +kernel
  simp [finiteDecode,hf, Model.toReal_eq, hd]
  norm_num [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.signedSignificand,
    Model.bpow, FloatLib.Floats.Formats.Flocq.bpow, FloatLib.Numerics.binaryRadix,
    FloatLib.Numerics.Radix.toReal]

theorem finite_pair_accuracy :
    RichProof.Accurate
      (ReportedSum.sequential backend.add backend.zero32 (fun _ => one) 0 2)
      backend.add.val.reader incoming (fun z => |z - 2| ≤ backend.u32 * 2 + backend.eta32) := by
  have hg : Reduction.Guards (Function.curry backend.add32.profile.model)
      (Function.curry backend.add32.profile.guard) 0 (fun _ => 1)
      (ReportedSum.sequentialShape 0 2) := by
    refine ⟨trivial, trivial, ?_⟩
    change Site .binary32 .add 1 1
    refine ⟨by simp, ?_⟩
    change |(1:ℝ) + 1| ≤ _
    rw [Model.toReal_posMaxFinite]
    norm_num [Model.pow2,Model.bpow,FloatFormat.binary32,FloatFormat.maxFiniteFracField,
      FloatFormat.fracMaskNat,FloatFormat.maxNormalExponent,FloatFormat.maxFiniteExpField,
      FloatFormat.Encoding.maxFiniteExponent,FloatLib.Floats.Formats.Flocq.bpow,
      FloatLib.Numerics.binaryRadix,FloatLib.Numerics.Radix.toReal]
  have h := sequential_sum (a := fun _ => one) (x := fun _ => 1) 0 2 incoming
    (fun _ _ => decode_one) hg
  norm_num [List.range', ReportedSum.sequentialShape, FP.ReductionTree.eval, Reduction.budget] at h
  exact h

end RichFloatLib

/-- info: 'RichFloatLib.finite_pair_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFloatLib.finite_pair_accuracy

/-- info: 'RichFloatLib.sequential_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFloatLib.sequential_sum

/-- info: 'RichFloatLib.tree_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFloatLib.tree_sum

/-- info: 'RichFloatLib.separate_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFloatLib.separate_dot

/-- info: 'RichFloatLib.fused_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFloatLib.fused_dot

/-- info: 'RichFloatLib.tree_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFloatLib.tree_dot

/-- info: 'RichFloatLib.separate_horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFloatLib.separate_horner

/-- info: 'RichFloatLib.fused_horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFloatLib.fused_horner

/-- info: 'RichFloatLib.mixed_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFloatLib.mixed_sum

/-- info: 'RichFloatLib.triangular_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFloatLib.triangular_backward

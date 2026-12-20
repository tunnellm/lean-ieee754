import FP.IEEE.Software.ToInteger

/-! Kernel regressions for both source formats and integer reporting profiles. -/
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace FP.IEEE.Software.Tests

private def observe {w : ℕ} (r : Result (BitVec w)) : BitVec w × List Bool :=
  (r.value, [.invalid, .divideByZero, .overflow, .underflow, .inexact].map r.flags)

private def quiet (I : Interchange) (kind : IntegerKind) (w : ℕ) (a : I.Word) :
    List (BitVec w × List Bool) :=
  [toBitsTiesToEven I kind w a, toBitsTiesToAway I kind w a, toBitsTowardZero I kind w a,
    toBitsTowardPositive I kind w a, toBitsTowardNegative I kind w a].map observe

private def exactReports (I : Interchange) (kind : IntegerKind) (w : ℕ) (a : I.Word) :
    List (BitVec w × List Bool) :=
  [toBitsExactTiesToEven I kind w a, toBitsExactTiesToAway I kind w a,
    toBitsExactTowardZero I kind w a, toBitsExactTowardPositive I kind w a,
    toBitsExactTowardNegative I kind w a].map observe

private def clear : List Bool := [false, false, false, false, false]
private def inexact : List Bool := [false, false, false, false, true]
private def invalid : List Bool := [true, false, false, false, false]

-- The two tie rules differ for both positive and negative 2.5.
example : quiet fp32 .signed 8 0x40200000 = [2, 3, 2, 3, 2].map (·, clear) ∧
    exactReports fp32 .signed 8 0x40200000 = [2, 3, 2, 3, 2].map (·, inexact) ∧
    quiet fp64 .signed 8 0xc004000000000000 = [0xfe, 0xfd, 0xfe, 0xfe, 0xfd].map (·, clear) ∧
    exactReports fp64 .signed 8 0xc004000000000000 =
      [0xfe, 0xfd, 0xfe, 0xfe, 0xfd].map (·, inexact) := by decide +kernel

-- Rounding a negative floating operand back to zero can make it valid for unsigned.
example : quiet fp64 .unsigned 8 0xbfe0000000000000 =
      [(0, clear), (0, invalid), (0, clear), (0, clear), (0, invalid)] ∧
    exactReports fp64 .unsigned 8 0xbfe0000000000000 =
      [(0, inexact), (0, invalid), (0, inexact), (0, inexact), (0, invalid)] ∧
    observe (toBitsExactTowardPositive fp32 .unsigned 8 0x80000001) = (0, inexact) ∧
    observe (toBitsExactTowardNegative fp32 .unsigned 8 0x80000001) = (0, invalid) := by
  decide +kernel

-- A valid rounded endpoint and an invalid clamped endpoint can have the same word.
example : exactReports fp32 .signed 8 0x42ff0000 =
      [(0x7f, invalid), (0x7f, invalid), (0x7f, inexact), (0x7f, invalid), (0x7f, inexact)] ∧
    exactReports fp32 .signed 8 0xc3008000 =
      [(0x80, inexact), (0x80, invalid), (0x80, inexact), (0x80, inexact), (0x80, invalid)] ∧
    exactReports fp64 .unsigned 8 0x406ff00000000000 =
      [(0xff, invalid), (0xff, invalid), (0xff, inexact), (0xff, invalid), (0xff, inexact)] := by
  decide +kernel

example : exactReports fp32 .signed 8 0x42fe0000 = List.replicate 5 (0x7f, clear) ∧
    exactReports fp32 .signed 8 0xc3000000 = List.replicate 5 (0x80, clear) ∧
    exactReports fp64 .unsigned 8 0x406fe00000000000 = List.replicate 5 (0xff, clear) ∧
    observe (toBitsExactTiesToEven fp64 .signed 64 0xc3e0000000000000) =
      (0x8000000000000000, clear) ∧
    observe (toBitsExactTiesToEven fp64 .signed 64 0x43dfffffffffffff) =
      (0x7ffffffffffffc00, clear) ∧
    observe (toBitsExactTiesToEven fp64 .unsigned 64 0x43f0000000000000) =
      (0xffffffffffffffff, invalid) := by decide +kernel

-- Both signs of zero, and destinations of width zero and one.
example : exactReports fp32 .signed 0 0x80000000 = List.replicate 5 (0, clear) ∧
    exactReports fp64 .unsigned 0 0 = List.replicate 5 (0, clear) ∧
    exactReports fp32 .signed 0 0x3f000000 =
      [(0, inexact), (0, invalid), (0, inexact), (0, invalid), (0, inexact)] ∧
    exactReports fp64 .unsigned 0 0xbff0000000000000 = List.replicate 5 (0, invalid) ∧
    exactReports fp32 .signed 1 0xbf800000 = List.replicate 5 (1, clear) ∧
    exactReports fp32 .signed 1 0x3f800000 = List.replicate 5 (0, invalid) := by decide +kernel

-- Infinities clamp by sign, and either NaN class yields zero with invalid.
example : quiet fp32 .signed 8 0x7f800000 = List.replicate 5 (0x7f, invalid) ∧
    exactReports fp32 .signed 8 0xff800000 = List.replicate 5 (0x80, invalid) ∧
    exactReports fp32 .signed 8 0xffc01234 = List.replicate 5 (0, invalid) ∧
    quiet fp32 .unsigned 8 0x7f801234 = List.replicate 5 (0, invalid) ∧
    exactReports fp64 .unsigned 8 0x7ff0000000000000 = List.replicate 5 (0xff, invalid) ∧
    quiet fp64 .unsigned 8 0xfff0000000000000 = List.replicate 5 (0, invalid) ∧
    quiet fp64 .unsigned 8 0x7ff8000000001234 = List.replicate 5 (0, invalid) ∧
    exactReports fp64 .signed 8 0xfff0000000001234 = List.replicate 5 (0, invalid) := by
  decide +kernel

-- Named operations preserve the environment mode and accumulate local flags.
example :
    let r := (Env.mk .towardPositive (Flags.singleton .overflow)).run
      (fun _ => toBitsExactTiesToAway fp32 .signed 8 0xc3008000)
    observe ⟨r.1, r.2.flags⟩ = (0x80, [true, false, true, false, false]) ∧
      r.2.mode = .towardPositive := by decide +kernel

end FP.IEEE.Software.Tests

/-- info: 'FP.IEEE.IntegerKind.value_ofInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.IntegerKind.value_ofInt

/-- info: 'FP.IEEE.Spec.ToInteger.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.ToInteger.unique

/-- info: 'FP.IEEE.Spec.ToInteger.invalid_excludes_inexact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.ToInteger.invalid_excludes_inexact

/-- info: 'FP.IEEE.Spec.ToInteger.unsigned_roundsToZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.ToInteger.unsigned_roundsToZero

/-- info: 'FP.IEEE.Software.toBits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.toBits_iff

/-- info: 'FP.IEEE.Software.toBitsExact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.toBitsExact_iff

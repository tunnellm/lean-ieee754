import FP.Adapters.Evaluation

namespace FP.Adapters.Evaluation.Tests
open FP.IEEE Interchange

example : let s := store fp32 0x7f800001
    let c := cast fp32 fp32 .nearestEven 0x7f800001
    s.run.value = 0x7f800001 ∧ s.run.flags .invalid = false ∧
    c.run.value = 0x7fc00001 ∧ c.run.flags .invalid = true := by decide +kernel

-- The unrounded wider operand retains a residual that is absent after storage.
example : let m := RoundingMode.nearestEven
    let x : fp64.Word := 0x3ff0000000400000
    let r := call fp32 fp32 fp64 (cast fp64 fp32 m x)
      (fun a => binary fp32 fp32 fp32 .add m a 0xbf800000) (cast fp32 fp64 m)
    let wider := binary fp64 fp32 fp64 .add m x 0xbf800000
    r.run.value = 0 ∧ r.run.flags .inexact = true ∧
      wider.run.value = 0x3e10000000000000 ∧ wider.run.flags .inexact = false := by decide +kernel

theorem fusion_changes_result :
    let s := separate fp32 fp32 fp32 fp32 fp32 .nearestEven .nearestEven
      0x3f800001 0x3f7ffffe 0xbf800000
    let f := fused fp32 fp32 fp32 fp32 .nearestEven 0x3f800001 0x3f7ffffe 0xbf800000
    s.run.value = 0 ∧ s.run.flags .inexact = true ∧
    f.run.value = 0xa8800000 ∧ f.run.flags .inexact = false := by decide +kernel

theorem reassociation_changes_result :
    let x : ℕ → fp32.Word := fun i => if i = 0 then 0x3f800000 else 0x33800000
    let s := Software.sumTree fp32 .nearestEven x (.add (.add (.input 0) (.input 1)) (.input 2))
    let t := Software.sumTree fp32 .nearestEven x (.add (.input 0) (.add (.input 1) (.input 2)))
    s.value = 0x3f800000 ∧ s.flags .inexact = true ∧
    t.value = 0x3f800001 ∧ t.flags .inexact = false := by decide +kernel

example : let env : Env := ⟨.towardZero, Flags.singleton .invalid⟩
    let b := block env (some .towardPositive)
      (fun m => binary fp32 fp32 fp32 .add m 0x3f800000 0x33800000)
    b.1 = 0x3f800001 ∧ b.2.mode = .towardZero ∧
    b.2.flags .invalid = true ∧ b.2.flags .inexact = true := by decide +kernel

end FP.Adapters.Evaluation.Tests

/-- info: 'FP.Adapters.Evaluation.block_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Evaluation.block_spec

/-- info: 'FP.Adapters.Evaluation.replay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Evaluation.replay

/-- info: 'FP.Adapters.Evaluation.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Evaluation.step

/-- info: 'FP.Adapters.Evaluation.sticky' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Evaluation.sticky

/-- info: 'FP.Adapters.Evaluation.reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Evaluation.reuse

/-- info: 'FP.Adapters.Evaluation.call_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Evaluation.call_result

/-- info: 'FP.Adapters.Evaluation.sum_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Evaluation.sum_unique

/-- info: 'FP.Adapters.Evaluation.dot_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Evaluation.dot_unique

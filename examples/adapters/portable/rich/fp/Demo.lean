import RichProof
import FPAdapter

/-! Instantiate the shared proofs using FP's total software operations and their
nearest-even finite profiles. The visited guards are the selected operation's
domain and no-overflow condition. -/
namespace RichFP
open FP FP.IEEE FP.IEEE.Interchange FP.Adapters NumericalAdapters Providers

private def selection {S : Type} {D : Interchange} [D.Valid] (f : ReportedIEEE.Family S D) :
    RichProof.Selection S D.Word (BitVec (D.format.fractionBits - 1)) D.decode? :=
  ⟨f.rules, f.supplier, trivial⟩

private noncomputable def operation {S X : Type} {D : Interchange} [D.Valid]
    {rep : S → X → Prop} {v : X → ℝ} {domain : X → Prop} {spec : S → Result D.Word → Prop}
    (f : ReportedIEEE.Family S D) (site : Selected.Site D .nearestEven rep v domain spec)
    (same : site.run = f.run (ModeProfile.toIEEE .nearestEven)) :
    RichProof.Operation (P := BitVec (D.format.fractionBits - 1)) (decode := D.decode?) rep v
      (ModeProfile.u D.format .nearestEven) (ModeProfile.eta D.format .nearestEven) where
  toSelection := selection f
  profile := f.profile .nearestEven site same
  mixed := ⟨fun x _ => ModeProfile.mixed D.format .nearestEven (v x)⟩

noncomputable abbrev backend : RichProof.Backend where
  W32 := fp32.Word
  W64 := fp64.Word
  P32 := BitVec (fp32.format.fractionBits - 1)
  P64 := BitVec (fp64.format.fractionBits - 1)
  decode32 := fp32.decode?
  decode64 := fp64.decode?
  zero32 := Selected.positiveZero fp32
  zero64 := Selected.positiveZero fp64
  zero32_finite := Selected.decode_zero fp32
  zero64_finite := Selected.decode_zero fp64
  u32 := ModeProfile.u fp32.format .nearestEven
  eta32 := ModeProfile.eta fp32.format .nearestEven
  u64 := ModeProfile.u fp64.format .nearestEven
  eta64 := ModeProfile.eta fp64.format .nearestEven
  u32_nonneg := (ModeProfile.u_pos _ _).le
  eta32_nonneg := (ModeProfile.eta_pos _ _).le
  u64_nonneg := (ModeProfile.u_pos _ _).le
  add32 := operation (ReportedIEEE.binary fp32 .add) (Selected.add fp32 .nearestEven) rfl
  mul32 := operation (ReportedIEEE.binary fp32 .mul) (Selected.mul fp32 .nearestEven) rfl
  sub32 := operation (ReportedIEEE.binary fp32 .sub) (Selected.sub fp32 .nearestEven) rfl
  div32 := operation (ReportedIEEE.div fp32 fp32 fp32) (Selected.div fp32 .nearestEven) rfl
  fma32 := operation (ReportedIEEE.fma fp32 fp32 fp32 fp32) (Selected.fma fp32 .nearestEven) rfl
  add64 := operation (ReportedIEEE.binary fp64 .add) (Selected.add fp64 .nearestEven) rfl
  widen := selection (ReportedIEEE.convert fp32 fp64)
  widen_exact := ReportedIEEE.widen .nearestEven
  narrow := operation (ReportedIEEE.convert fp64 fp32) (Selected.convert fp64 fp32 .nearestEven) rfl

abbrev sequential_sum := @RichProof.Backend.sequential_sum backend
abbrev tree_sum := @RichProof.Backend.tree_sum backend
abbrev separate_dot := @RichProof.Backend.separate_dot backend
abbrev fused_dot := @RichProof.Backend.fused_dot backend
abbrev tree_dot := @RichProof.Backend.tree_dot backend
abbrev separate_horner := @RichProof.Backend.separate_horner backend
abbrev fused_horner := @RichProof.Backend.fused_horner backend
abbrev mixed_sum := @RichProof.Backend.mixed_sum backend
abbrev triangular_backward := @RichProof.Backend.triangular_backward backend

section Regression
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def incoming : FlagSet := fun e => decide (e = .divideByZero)

/-- A singleton copies the negative zero, preserving the incoming flag. -/
theorem singleton_signed_zero :
    let r := ReportedSum.sequential backend.add backend.zero32 (fun _ => 0x80000000#32) 0 1
    let o := Logged.observe r.log backend.add.val.reader incoming
    (o.word : fp32.Word).toNat = 0x80000000 ∧ o.flags.map (· .divideByZero) = some true ∧
      o.flags.map (· .invalid) = some false ∧ r.log.sites.length = 0 := by
  decide +kernel

/-- Overflow occurs before the incompatible infinity is added. -/
theorem sequential_sticky :
    let r := ReportedSum.sequential backend.add backend.zero32
      (fun i => if i < 2 then 0x7f7fffff#32 else 0xff800000#32) 0 3
    let o := Logged.observe r.log backend.add.val.reader incoming
    (o.word : fp32.Word).toNat = 0x7fc00000 ∧ o.finiteOnly = none ∧
      o.flags.map (· .overflow) = some true ∧ o.flags.map (· .inexact) = some true ∧
      o.flags.map (· .invalid) = some true ∧ o.flags.map (· .divideByZero) = some true := by
  have hw : ((ReportedSum.sequential backend.add backend.zero32
      (fun i => if i < 2 then 0x7f7fffff#32 else 0xff800000#32) 0 3).log.value : fp32.Word).toNat =
      0x7fc00000 := by decide +kernel
  refine ⟨hw, ?_, ?_⟩
  · rw [Logged.observe_finite, BitVec.eq_of_toNat_eq (y := 0x7fc00000#32) hw]
    rfl
  · decide +kernel

/-- Tree addition quiets a signaling NaN and retains its sign and payload. -/
theorem tree_nan :
    let r := ReportedSum.tree backend.add backend.zero32
      (fun i => if i = 0 then 0xff800123#32 else 0x3f800000#32) (.add (.input 0) (.input 1))
    let o := Logged.observe r.log backend.add.val.reader FlagSet.clear
    (o.word : fp32.Word).toNat = 0xffc00123 ∧ o.flags.map (· .invalid) = some true := by
  decide +kernel

theorem tree_nan_payload :
    let r := ReportedSum.tree backend.add backend.zero32
      (fun i => if i = 0 then 0xff800123#32 else 0x3f800000#32) (.add (.input 0) (.input 1))
    (Logged.observe r.log backend.add.val.reader FlagSet.clear).observed =
      .nan true false 0x123#22 := by
  have hw := BitVec.eq_of_toNat_eq (y := 0xffc00123#32) tree_nan.1
  exact congrArg backend.add.val.reader.read hw

/-- A tiny product's flags survive the subsequent exact addition. The tree
also visits an explicit zero node. The fused schedule uses a single site. -/
theorem dot_underflow :
    let a : ℕ → fp32.Word := fun _ => 1#32
    let c : ℕ → fp32.Word := fun _ => 0x3f000000#32
    let s := ReportedDot.separate backend.mul backend.add backend.zero32 a c 1
    let f := ReportedDot.fused backend.fma backend.zero32 a c 1
    let t := ReportedDot.tree backend.mul backend.add backend.zero32 a c (.add (.input 0) .zero)
    (s.log.value : fp32.Word).toNat = 0 ∧ (f.log.value : fp32.Word).toNat = 0 ∧
      (t.log.value : fp32.Word).toNat = 0 ∧
      (Logged.finish incoming s.log) .underflow = true ∧
      (Logged.finish incoming f.log) .underflow = true ∧
      (Logged.finish incoming t.log) .underflow = true ∧
      (Logged.finish incoming t.log) .divideByZero = true ∧
      s.log.sites.map FlagEvent.site = [.product 0, .accumulate 0] ∧
      f.log.sites.map FlagEvent.site = [.fused 0] ∧
      t.log.sites.map FlagEvent.site = [.product 0, .add] := by
  decide +kernel

/-- Fusing the step removes the intermediate product rounding. -/
theorem horner_cancellation :
    let t : fp32.Word := 0x3f7ffffe#32
    let a : fp32.Word := 0x3f800001#32
    let cs : List fp32.Word := [0xbf800000#32]
    let s := ReportedHorner.separate backend.mul backend.add t a cs
    let f := ReportedHorner.fused backend.fma t a cs
    (s.log.value : fp32.Word).toNat = 0 ∧ (f.log.value : fp32.Word).toNat = 0xa8800000 ∧
      (Logged.finish incoming s.log) .inexact = true ∧
      (Logged.finish incoming f.log) .inexact = false ∧
      (Logged.finish incoming f.log) .divideByZero = true := by
  decide +kernel

/-- Both widened inputs are finite and exact. Only the final cast overflows. -/
theorem narrowing_overflow :
    let r := ReportedMixed.run backend.widen.chosen backend.addWide backend.narrowOp backend.zero64
      [0x7f7fffff#32, 0x7f7fffff#32]
    (r.log.value : fp32.Word).toNat = 0x7f800000 ∧
      r.log.sites.map (fun e => (e.site, e.raised .overflow)) =
        [(.widen, false), (.add, false), (.widen, false), (.add, false), (.narrow, true)] ∧
      (Logged.finish incoming r.log) .overflow = true ∧
      (Logged.finish incoming r.log) .divideByZero = true := by
  decide +kernel

theorem widening_subnormal :
    let r := backend.widen.chosen.val.run 1#32
    (r.1 : fp64.Word).toNat = 0x36a0000000000000 ∧ r.2 .inexact = false ∧
      r.2 .underflow = false := by
  decide +kernel

/-- The raw solve reports division by signed zero even though the numerical
theorem requires a nonzero pivot at the visited division. -/
theorem triangular_zero_pivot :
    let r := ReportedTriangular.run (backend.triangularOps 1) .skip backend.zero32
      (fun _ _ => 0x3f800000#32) (fun _ => 0x3f800000#32) (fun _ => 0x80000000#32) 1
    let o := ReportedTriangular.outcome r backend.add.val.reader FlagSet.clear 0
    (o.word : fp32.Word).toNat = 0xff800000 ∧ o.flags.map (· .divideByZero) = some true ∧
      r.log.sites.map (fun e => e.site.site.2) = [.subtract, .divide] := by
  decide +kernel

/-- A client exposing just one of FP's modes still rejects an unsupported
request explicitly. The available operation remains certified. -/
private def nearestAdd : ReportedOp.Supplier (fp32.Word × fp32.Word) fp32.Word
    (BitVec (fp32.format.fractionBits - 1)) fp32.decode? (ReportedIEEE.binary fp32 .add).rules where
  supports m := m = .nearestEven
  available _ := inferInstance
  supply m _ := (ReportedIEEE.binary fp32 .add).supplier.supply m trivial

theorem unsupported_selection : nearestAdd.lookup .nearestAway = none ∧
    (nearestAdd.lookup .nearestEven).isSome = true := by
  constructor
  · apply (nearestAdd.lookup_none _).2
    change Mode.nearestAway ≠ .nearestEven
    decide +kernel
  · decide +kernel

theorem missing_flags {expected : Signal → Prop} : ¬ Reports none expected :=
  fun h => h.known rfl

private theorem decode_one : fp32.decode? 0x3f800000#32 = some 1 := by
  have hr : (Datum.decode fp32 0x3f800000#32).toRat? = some 1 := by decide +kernel
  exact (Datum.toRat?_decode fp32 (0x3f800000#32 : fp32.Word)).symm.trans (by simp [hr])

/-- Exact widening preserves the finite value, while a missing incoming
report prevents a certified sticky report. -/
theorem widening_with_missing_flags (expected : Signal → Prop) :
    let a : Outcome backend.W32 backend.P32 :=
      ⟨0x3f800000#32, backend.add.val.reader.read 0x3f800000#32, none⟩
    let o := backend.widen.chosen.val.rich.resume a
    o.finiteOnly = some 1 ∧ o.flags = none ∧ ¬ Reports o.flags expected := by
  have hv := (backend.widen.chosen.val.rich.projection 0x3f800000#32).trans
    (backend.widen_exact 0x3f800000#32 1 decode_one).1
  exact ⟨hv, rfl, missing_flags⟩

theorem zero_divisor_missing_evidence : ¬ backend.div32.profile.guard (1, 0) := by
  intro h
  exact h.1 rfl

/-- Both finite input decodes and the visited addition guard can be discharged
for a concrete two-term run. -/
theorem finite_pair_accuracy :
    RichProof.Accurate
      (ReportedSum.sequential backend.add backend.zero32 (fun _ => 0x3f800000#32) 0 2)
      backend.add.val.reader incoming (fun z => |z - 2| ≤ backend.u32 * 2 + backend.eta32) := by
  have hg : Reduction.Guards (Function.curry backend.add32.profile.model)
      (Function.curry backend.add32.profile.guard) 0 (fun _ => 1)
      (ReportedSum.sequentialShape 0 2) := by
    refine ⟨trivial, trivial, trivial, ?_⟩
    change ModeProfile.InRange binary32 .nearestEven (1 + 1)
    rw [ModeProfile.InRange, ModeProfile.toIEEE, IEEE.Spec.noOverflowWithMode_iff]
    norm_num [Format.overflowThreshold, binary32]
  have h := sequential_sum (a := fun _ => 0x3f800000#32) (x := fun _ => 1) 0 2 incoming
    (fun _ _ => decode_one) hg
  norm_num [List.range', ReportedSum.sequentialShape, ReductionTree.eval, Reduction.budget] at h
  exact h

end Regression
end RichFP

/-- info: 'RichFP.backend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.backend

/-- info: 'RichFP.sequential_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.sequential_sum

/-- info: 'RichFP.tree_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.tree_sum

/-- info: 'RichFP.separate_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.separate_dot

/-- info: 'RichFP.fused_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.fused_dot

/-- info: 'RichFP.tree_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.tree_dot

/-- info: 'RichFP.separate_horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.separate_horner

/-- info: 'RichFP.fused_horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.fused_horner

/-- info: 'RichFP.mixed_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.mixed_sum

/-- info: 'RichFP.triangular_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.triangular_backward

/-- info: 'RichFP.singleton_signed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.singleton_signed_zero

/-- info: 'RichFP.sequential_sticky' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.sequential_sticky

/-- info: 'RichFP.tree_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.tree_nan

/-- info: 'RichFP.tree_nan_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.tree_nan_payload

/-- info: 'RichFP.dot_underflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.dot_underflow

/-- info: 'RichFP.horner_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.horner_cancellation

/-- info: 'RichFP.narrowing_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.narrowing_overflow

/-- info: 'RichFP.widening_subnormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.widening_subnormal

/-- info: 'RichFP.triangular_zero_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.triangular_zero_pivot

/-- info: 'RichFP.unsupported_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.unsupported_selection

/-- info: 'RichFP.missing_flags' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.missing_flags

/-- info: 'RichFP.widening_with_missing_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.widening_with_missing_flags

/-- info: 'RichFP.zero_divisor_missing_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.zero_divisor_missing_evidence

/-- info: 'RichFP.finite_pair_accuracy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RichFP.finite_pair_accuracy

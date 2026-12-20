import NumericalAdapters.ReportedDot

namespace NumericalAdapters.ReportedDotTests
open FP ReportedDot Providers Profiles

private def decode (w : ℕ) : Option ℝ := some w

private def reader : Observation.Reader ℕ Unit decode :=
  ⟨fun w => if w = 0 then .zero false else .normal w,
   fun w => by split <;> simp_all [decode, Observation.toReal?]⟩

private def mulRules : SiteSpec (ℕ × ℕ) ℕ :=
  ⟨fun s w => w = s.1 * s.2 + 1, fun s _ e => e = .underflow ∧ s.1 = 2⟩

private def addRules : SiteSpec (ℕ × ℕ) ℕ :=
  ⟨fun s w => w = s.1 + s.2 + 2, fun s _ e => e = .inexact ∧ s.2 = 0⟩

private def fmaRules : SiteSpec (ℕ × ℕ × ℕ) ℕ :=
  ⟨fun s w => w = s.1 * s.2.1 + s.2.2 + 4, fun s _ e => e = .invalid ∧ s.2.2 = 0⟩

private def mul : { op : ReportedOp (ℕ × ℕ) ℕ Unit decode // op.Refines mulRules } :=
  ⟨⟨fun s => (s.1 * s.2 + 1, fun e => decide (e = .underflow ∧ s.1 = 2)), reader⟩,
   fun _ => rfl, fun _ _ => by simp [mulRules]⟩

private def add : { op : ReportedOp (ℕ × ℕ) ℕ Unit decode // op.Refines addRules } :=
  ⟨⟨fun s => (s.1 + s.2 + 2, fun e => decide (e = .inexact ∧ s.2 = 0)), reader⟩,
   fun _ => rfl, fun _ _ => by simp [addRules]⟩

private def fma : { op : ReportedOp (ℕ × ℕ × ℕ) ℕ Unit decode // op.Refines fmaRules } :=
  ⟨⟨fun s => (s.1 * s.2.1 + s.2.2 + 4, fun e => decide (e = .invalid ∧ s.2.2 = 0)), reader⟩,
   fun _ => rfl, fun _ _ => by simp [fmaRules]⟩

private def xs (_ : ℕ) : ℕ := 2
private def ys (_ : ℕ) : ℕ := 3
private def shape : ReductionTree := .add (.input 0) (.add (.input 0) .zero)
private def ts := tree mul add 0 xs ys shape
private def ss := separate mul add 0 xs ys 2
private def fs := fused fma 0 xs ys 2

example : ts.log.sites.map FlagEvent.site = [.product 0, .product 0, .add, .add] := rfl

example : ts.expected = [(.product 0, mulRules.raised (2,3) 7),
    (.product 0, mulRules.raised (2,3) 7), (.add, addRules.raised (7,0) 9),
    (.add, addRules.raised (7,9) 18)] := rfl

example : ss.log.sites.map FlagEvent.site =
    [.product 0, .accumulate 0, .product 1, .accumulate 1] ∧
    fs.log.sites.map FlagEvent.site = [.fused 0, .fused 1] ∧
    ts.log.value = 18 ∧ ss.log.value = 18 ∧ fs.log.value = 20 := by decide +kernel

example : (fused fma 0 xs ys 0).log.value = 0 ∧
    (fused fma 0 xs ys 0).log.sites = [] ∧ (separate mul add 0 xs ys 0).log.sites = [] :=
  ⟨rfl, rfl, rfl⟩

example : let f := Logged.finish (FlagSet.single .overflow) ts.log
    f .overflow = true ∧ f .underflow = true ∧ f .inexact = true ∧ f .invalid = false :=
  by decide +kernel

example : let f := Logged.finish (FlagSet.single .overflow) fs.log
    f .overflow = true ∧ f .invalid = true ∧ f .underflow = false := by decide +kernel

example : fs.expected = [(.fused 0, fmaRules.raised (2,3,0) 10),
    (.fused 1, fmaRules.raised (2,3,10) 20)] := rfl

private def pm : mul.val.Profile (PairRep decode) :=
  ⟨fun s => Spec.mul s + 1, fun _ => True, fun s x h _ => by
    simp only [Spec.mul]
    rw [← Option.some.inj h.1, ← Option.some.inj h.2]
    simp [decode, mul]⟩

private def pa : add.val.Profile (PairRep decode) :=
  ⟨fun s => Spec.add s + 2, fun _ => True, fun s x h _ => by
    simp only [Spec.add]
    rw [← Option.some.inj h.1, ← Option.some.inj h.2]
    simp [decode, add]⟩

private def pf : fma.val.Profile (TripleRep decode) :=
  ⟨fun s => Spec.fma s + 4, fun _ => True, fun s x h _ => by
    simp only [Spec.fma]
    rw [← Option.some.inj h.1, ← Option.some.inj h.2.1, ← Option.some.inj h.2.2]
    simp [decode, fma]⟩

private theorem mixedMul : MixedProfile Spec.mul pm.model pm.guard (fun _ => 0) (fun _ => 1) :=
  ⟨fun _ _ => by norm_num [pm, Error.MixedError]⟩

private theorem mixedAdd : MixedProfile Spec.add pa.model pa.guard (fun _ => 0) (fun _ => 2) :=
  ⟨fun _ _ => by norm_num [pa, Error.MixedError]⟩

private theorem mixedFma : MixedProfile Spec.fma pf.model pf.guard (fun _ => 0) (fun _ => 4) :=
  ⟨fun _ _ => by norm_num [pf, Error.MixedError]⟩

private def zeroAccumulator : fma.val.Profile (TripleRep decode) :=
  ⟨pf.model, fun s => s.2.2 = 0, fun s x h _ => pf.realizes s x h trivial⟩

example : ¬ fusedGuards fma zeroAccumulator (fun _ => 2) (fun _ => 3) 2 := by
  intro h
  have hnext := h 1 (by decide)
  norm_num [zeroAccumulator, pf, fusedModel, Spec.fma] at hnext

example : ∃ z, (Logged.observe ts.log reader).finiteOnly = some z ∧ |z - 12| ≤ 6 := by
  have h := (tree_bound mul add pm pa (zero := 0) (a := xs) (b := ys)
    (x := fun _ => 2) (y := fun _ => 3) shape FlagSet.clear (by norm_num [decode])
    (fun _ _ => by norm_num [xs, decode]) (fun _ _ => by norm_num [ys, decode]) mixedMul mixedAdd
    ⟨fun _ _ => trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩⟩).2
  norm_num [shape, ReductionTree.leaves, Reduction.budget] at h
  exact h

example : ∃ z, (Logged.observe ss.log reader).finiteOnly = some z ∧ |z - 12| ≤ 6 := by
  have h := (separate_gamma mul add pm pa (zero := 0) (a := xs) (b := ys)
    (x := fun _ => 2) (y := fun _ => 3) (n := 2) FlagSet.clear le_rfl (by norm_num [decode])
    (fun _ _ => by norm_num [xs, decode]) (fun _ _ => by norm_num [ys, decode]) mixedMul mixedAdd
    (fun _ _ => ⟨trivial, trivial⟩) (by norm_num)).2
  norm_num [Error.gamma, Error.geomWeight, separateResidual, DotAnalysis.dotMass,
    Finset.sum_range_succ] at h
  exact h

example : ∃ z, (Logged.observe fs.log reader).finiteOnly = some z ∧ |z - 12| ≤ 8 := by
  have h := (fused_bound fma pf (zero := 0) (a := xs) (b := ys)
    (x := fun _ => 2) (y := fun _ => 3) (n := 2) FlagSet.clear le_rfl (by norm_num [decode])
    (fun _ _ => by norm_num [xs, decode]) (fun _ _ => by norm_num [ys, decode])
    mixedFma (fun _ _ => trivial) (by norm_num)).2
  norm_num [Error.gamma, Error.geomWeight, DotAnalysis.dotMass, Finset.sum_range_succ] at h
  exact h

end NumericalAdapters.ReportedDotTests

/-- info: 'NumericalAdapters.ReportedDot.separate_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.separate_log

/-- info: 'NumericalAdapters.ReportedDot.fused_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.fused_log

/-- info: 'NumericalAdapters.ReportedDot.tree_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.tree_log

/-- info: 'NumericalAdapters.ReportedDot.separateResidual_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.separateResidual_same

/-- info: 'NumericalAdapters.ReportedDot.separate_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.separate_order

/-- info: 'NumericalAdapters.ReportedDot.fused_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.fused_order

/-- info: 'NumericalAdapters.ReportedDot.tree_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.tree_order

/-- info: 'NumericalAdapters.ReportedDot.separate_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.separate_word

/-- info: 'NumericalAdapters.ReportedDot.fused_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.fused_word

/-- info: 'NumericalAdapters.ReportedDot.tree_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.tree_word

/-- info: 'NumericalAdapters.ReportedDot.separate_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.separate_transfer

/-- info: 'NumericalAdapters.ReportedDot.fused_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.fused_transfer

/-- info: 'NumericalAdapters.ReportedDot.tree_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.tree_bound

/-- info: 'NumericalAdapters.ReportedDot.separate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.separate_bound

/-- info: 'NumericalAdapters.ReportedDot.separate_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.separate_gamma

/-- info: 'NumericalAdapters.ReportedDot.fused_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.fused_bound

/-- info: 'NumericalAdapters.ReportedDot.fused_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ReportedDot.fused_local_bound

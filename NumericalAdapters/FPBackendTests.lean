import NumericalAdapters.FPBackend

/-! FP suppliers instantiate the neutral kernel and labelled fold rules. -/
noncomputable section
namespace NumericalAdapters.FPBackendTests
open FP.IEEE Heterogeneous

theorem kernel_mixed (I : Interchange) [I.Valid]
    {a b c : I.Word} {x y z : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y) (hc : I.decode? c = some z)
    (hm : |x*y| < I.format.overflowThreshold)
    (hs : |I.format.roundFinite (x*y)+z| < I.format.overflowThreshold) :
    ∃ p r, I.decode? ((Software.mul I .nearestEven a b).value) = some p ∧
      I.decode? ((Software.add I .nearestEven (Software.mul I .nearestEven a b).value c).value) =
        some r ∧
      Evidence (x*y) p I.format.unitRoundoff (I.format.minSubnormal/2) ∧
      Evidence (p+z) r I.format.unitRoundoff (I.format.minSubnormal/2) ∧
      |r-(x*y+z)| ≤ kernelBudget I.format.unitRoundoff (I.format.minSubnormal/2)
        I.format.unitRoundoff (I.format.minSubnormal/2) x y z :=
  kernel_execution (FPBackend.nearestEven_realizes I) I.format.unitRoundoff_pos.le
    ha hb hc hm hs
    (.mixed ((FPBackend.nearestEven_mixed_contracts I.format).mul x y hm))
    (.mixed ((FPBackend.nearestEven_mixed_contracts I.format).add _ z hs))

theorem fold_mixed (I : Interchange) [I.Valid]
    {initial : I.Word} {s : ℝ} (hinit : I.decode? initial = some s)
    {words : List (StoredSite I.Word)} {sites : List Site}
    (hi : List.Forall₂ (fun a b => a.1 = b.1 ∧
      I.decode? a.2.1 = some b.2.1 ∧ I.decode? a.2.2 = some b.2.2) words sites)
    (hg : FoldGuards (step (fun _ => FPBackend.nearestEvenModel I.format))
      (Guards (fun _ => FPBackend.nearestEvenModel I.format)
        (fun _ => FPBackend.noOverflowGuards I.format)) s sites) :
    I.decode? (words.foldl
      (execute (fun _ a b => (Software.add I .nearestEven a b).value)
        (fun _ a b => (Software.mul I .nearestEven a b).value)) initial) =
      some (sites.foldl (step (fun _ => FPBackend.nearestEvenModel I.format)) s) ∧
    FoldGuards (step (fun _ => FPBackend.nearestEvenModel I.format))
      (Audit (fun _ => FPBackend.nearestEvenModel I.format)
        (fun _ _ _ => I.format.unitRoundoff) (fun _ _ _ => I.format.minSubnormal/2)
        (fun _ _ _ => I.format.unitRoundoff) (fun _ _ _ => I.format.minSubnormal/2)) s sites :=
  fold_execution I.decode? (fun _ a b => (Software.add I .nearestEven a b).value)
    (fun _ a b => (Software.mul I .nearestEven a b).value)
    (fun _ => FPBackend.nearestEvenModel I.format) (fun _ => FPBackend.noOverflowGuards I.format)
    _ _ _ _ (fun _ => FPBackend.nearestEven_realizes I)
    (fun _ p z h => .mixed ((FPBackend.nearestEven_mixed_contracts I.format).add p z h))
    (fun _ x y h => .mixed ((FPBackend.nearestEven_mixed_contracts I.format).mul x y h))
    (fun _ _ _ _ => I.format.unitRoundoff_pos.le) hinit hi hg

end NumericalAdapters.FPBackendTests

/-- info: 'FP.Adapters.IEEEFMA.relative_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEFMA.relative_profile

/-- info: 'FP.Adapters.IEEEFMA.mixed_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEFMA.mixed_profile

/-- info: 'FP.Adapters.IEEEFMA.exact_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEFMA.exact_profile

/-- info: 'FP.Adapters.IEEEFMA.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEFMA.realizes

/-- info: 'NumericalAdapters.FPBackend.Add.exact_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBackend.Add.exact_profile

/-- info: 'NumericalAdapters.FPBackend.Sub.exact_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBackend.Sub.exact_profile

/-- info: 'NumericalAdapters.FPBackendTests.kernel_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBackendTests.kernel_mixed

/-- info: 'NumericalAdapters.FPBackendTests.fold_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBackendTests.fold_mixed

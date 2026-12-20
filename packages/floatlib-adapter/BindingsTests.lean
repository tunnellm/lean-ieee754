import NumericalAdapters.Casts
import FloatLibNumericalAdapter

/-! These consumers apply the same canonical neutral operation proofs as FP. -/
noncomputable section
namespace NumericalAdapters.FloatLibBindingTests
open FloatLib.Floats.Formats.BinaryInterchange Providers FloatLibBackend FloatLibBackend.Bindings

theorem narrow {a : Model FloatFormat.binary64} {x : ℝ}
    (ha : finiteDecode FloatFormat.binary64 a = some x)
    (hg : (convert FloatFormat.binary64 FloatFormat.binary32 FloatFormat.isIEEE_binary32).guard x) :
    ∃ y, finiteDecode FloatFormat.binary32 ((convert FloatFormat.binary64 FloatFormat.binary32 FloatFormat.isIEEE_binary32).run a) = some y ∧
      Error.MixedError (Model.unitRoundoffAt FloatFormat.binary32) (Model.underflowErrorAt FloatFormat.binary32) x y :=
  (Casts.ofProvider (convert FloatFormat.binary64 FloatFormat.binary32 FloatFormat.isIEEE_binary32)).mixed
    (convert_mixed FloatFormat.binary64 FloatFormat.binary32 FloatFormat.isIEEE_binary32) ha hg

theorem sqrt_fma (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    {a b c : Model fmt} {x y z : ℝ}
    (ha : finiteDecode fmt a = some x) (hb : finiteDecode fmt b = some y)
    (hc : finiteDecode fmt c = some z) (gs : (sqrt fmt hfmt).guard x)
    (gf : (fma fmt hfmt).guard ((sqrt fmt hfmt).model x,y,z)) :
    ∃ s r, finiteDecode fmt ((sqrt fmt hfmt).run a) = some s ∧
      finiteDecode fmt ((fma fmt hfmt).run ((sqrt fmt hfmt).run a,b,c)) = some r ∧
      Error.MixedError (Model.unitRoundoffAt fmt) (Model.underflowErrorAt fmt) (Real.sqrt x) s ∧
      Error.MixedError (Model.unitRoundoffAt fmt) (Model.underflowErrorAt fmt) (s*y+z) r :=
  SiteComposition.unary_ternary_transfer (sqrt fmt hfmt) (fma fmt hfmt)
    (sqrt_mixed fmt hfmt) (fma_mixed fmt hfmt) ha hb hc gs gf

theorem exact_div_relative_sqrt (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    {a b : Model fmt} {x y : ℝ}
    (ha : finiteDecode fmt a = some x) (hb : finiteDecode fmt b = some y)
    (gd : (exact (div fmt hfmt) fmt Spec.div).guard (x,y))
    (gs : (relative (sqrt fmt hfmt) fmt Spec.sqrt).guard (x/y)) :
    ∃ r, finiteDecode fmt ((sqrt fmt hfmt).run ((div fmt hfmt).run (a,b))) = some r ∧
      Error.RelativeError (Model.unitRoundoffAt fmt) (Real.sqrt (x/y)) r :=
  SiteComposition.exact_binary_unary_transfer (exact (div fmt hfmt) fmt Spec.div)
    (relative (sqrt fmt hfmt) fmt Spec.sqrt) (div_exact fmt hfmt) (sqrt_relative fmt hfmt)
    ha hb gd gs

abbrev binary32_sqrt_fma := @sqrt_fma FloatFormat.binary32 FloatFormat.isIEEE_binary32
abbrev binary64_sqrt_fma := @sqrt_fma FloatFormat.binary64 FloatFormat.isIEEE_binary64
abbrev binary32_exact_div_relative_sqrt :=
  @exact_div_relative_sqrt FloatFormat.binary32 FloatFormat.isIEEE_binary32
abbrev binary64_exact_div_relative_sqrt :=
  @exact_div_relative_sqrt FloatFormat.binary64 FloatFormat.isIEEE_binary64

end NumericalAdapters.FloatLibBindingTests

/-- info: 'NumericalAdapters.FloatLibBackend.binary_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.binary_realizes

/-- info: 'NumericalAdapters.FloatLibBackend.sqrt_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.sqrt_realizes

/-- info: 'NumericalAdapters.FloatLibBackend.fma_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.fma_realizes

/-- info: 'NumericalAdapters.FloatLibBackend.Bindings.mixed_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Bindings.mixed_law

/-- info: 'NumericalAdapters.FloatLibBackend.Bindings.relative_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Bindings.relative_law

/-- info: 'NumericalAdapters.FloatLibBackend.Bindings.exact_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Bindings.exact_law

/-- info: 'NumericalAdapters.FloatLibBindingTests.sqrt_fma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBindingTests.sqrt_fma

/-- info: 'NumericalAdapters.FloatLibBindingTests.exact_div_relative_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBindingTests.exact_div_relative_sqrt

/-- info: 'NumericalAdapters.FloatLibBindingTests.narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBindingTests.narrow

/-- info: 'NumericalAdapters.FloatLibBackend.Bindings.convert_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Bindings.convert_mixed

/-- info: 'NumericalAdapters.FloatLibBackend.Bindings.convert_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Bindings.convert_relative

/-- info: 'NumericalAdapters.FloatLibBackend.Bindings.convert_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FloatLibBackend.Bindings.convert_exact

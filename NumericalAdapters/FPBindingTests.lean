import NumericalAdapters.Casts
import NumericalAdapters.FPBindings
import NumericalAdapters.SiteComposition

noncomputable section
namespace NumericalAdapters.FPBindingTests
open FP.IEEE Providers FPBackend.Bindings

theorem narrow {a : fp64.Word} {x : ℝ}
    (ha : fp64.decode? a = some x)
    (hg : (convert fp64 fp32).guard x) :
    ∃ y, fp32.decode? ((convert fp64 fp32).run a) = some y ∧
      Error.MixedError fp32.format.unitRoundoff (fp32.format.minSubnormal / 2) x y :=
  (Casts.ofProvider (convert fp64 fp32)).mixed
    (convert_mixed fp64 fp32) ha hg

/-- A shared stored sqrt result feeds one native single-rounding FMA. -/
theorem sqrt_fma (I : Interchange) [I.Valid] {a b c : I.Word} {x y z : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y) (hc : I.decode? c = some z)
    (gs : (sqrt I).guard x)
    (gf : (fma I).guard ((sqrt I).model x,y,z)) :
    ∃ s r, I.decode? ((sqrt I).run a) = some s ∧
      I.decode? ((fma I).run ((sqrt I).run a,b,c)) = some r ∧
      Error.MixedError I.format.unitRoundoff (I.format.minSubnormal/2) (Real.sqrt x) s ∧
      Error.MixedError I.format.unitRoundoff (I.format.minSubnormal/2) (s*y+z) r :=
  SiteComposition.unary_ternary_transfer (sqrt I) (fma I)
    (sqrt_mixed I) (fma_mixed I) ha hb hc gs gf

theorem binary32_sqrt_fma {a b c : fp32.Word} {x y z : ℝ}
    (ha : fp32.decode? a = some x) (hb : fp32.decode? b = some y) (hc : fp32.decode? c = some z)
    (gs : (sqrt fp32).guard x) (gf : (fma fp32).guard ((sqrt fp32).model x,y,z)) :
    ∃ s r, fp32.decode? ((sqrt fp32).run a) = some s ∧
      fp32.decode? ((fma fp32).run ((sqrt fp32).run a,b,c)) = some r ∧
      Error.MixedError fp32.format.unitRoundoff (fp32.format.minSubnormal/2) (Real.sqrt x) s ∧
      Error.MixedError fp32.format.unitRoundoff (fp32.format.minSubnormal/2) (s*y+z) r :=
  sqrt_fma fp32 ha hb hc gs gf

theorem binary64_sqrt_fma {a b c : fp64.Word} {x y z : ℝ}
    (ha : fp64.decode? a = some x) (hb : fp64.decode? b = some y) (hc : fp64.decode? c = some z)
    (gs : (sqrt fp64).guard x) (gf : (fma fp64).guard ((sqrt fp64).model x,y,z)) :
    ∃ s r, fp64.decode? ((sqrt fp64).run a) = some s ∧
      fp64.decode? ((fma fp64).run ((sqrt fp64).run a,b,c)) = some r ∧
      Error.MixedError fp64.format.unitRoundoff (fp64.format.minSubnormal/2) (Real.sqrt x) s ∧
      Error.MixedError fp64.format.unitRoundoff (fp64.format.minSubnormal/2) (s*y+z) r :=
  sqrt_fma fp64 ha hb hc gs gf

/-- Exact division is composed with a justified relative sqrt profile. -/
theorem exact_div_relative_sqrt (I : Interchange) [I.Valid] {a b : I.Word} {x y : ℝ}
    (ha : I.decode? a = some x) (hb : I.decode? b = some y)
    (gd : (exact (div I) I.format Spec.div).guard (x,y))
    (gs : (relative (sqrt I) I.format Spec.sqrt).guard (x/y)) :
    ∃ r, I.decode? ((sqrt I).run ((div I).run (a,b))) = some r ∧
      Error.RelativeError I.format.unitRoundoff (Real.sqrt (x/y)) r :=
  SiteComposition.exact_binary_unary_transfer (exact (div I) I.format Spec.div)
    (relative (sqrt I) I.format Spec.sqrt) (div_exact I) (sqrt_relative I) ha hb gd gs

abbrev binary32_exact_div_relative_sqrt := @exact_div_relative_sqrt fp32 inferInstance
abbrev binary64_exact_div_relative_sqrt := @exact_div_relative_sqrt fp64 inferInstance

end NumericalAdapters.FPBindingTests

/-- info: 'NumericalAdapters.FPBackend.Bindings.mixed_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBackend.Bindings.mixed_law

/-- info: 'NumericalAdapters.FPBackend.Bindings.relative_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBackend.Bindings.relative_law

/-- info: 'NumericalAdapters.FPBackend.Bindings.exact_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBackend.Bindings.exact_law

/-- info: 'NumericalAdapters.FPBindingTests.sqrt_fma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBindingTests.sqrt_fma

/-- info: 'NumericalAdapters.FPBindingTests.exact_div_relative_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBindingTests.exact_div_relative_sqrt

/-- info: 'NumericalAdapters.FPBindingTests.narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBindingTests.narrow

/-- info: 'NumericalAdapters.FPBackend.Bindings.convert_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBackend.Bindings.convert_mixed

/-- info: 'NumericalAdapters.FPBackend.Bindings.convert_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBackend.Bindings.convert_relative

/-- info: 'NumericalAdapters.FPBackend.Bindings.convert_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FPBackend.Bindings.convert_exact

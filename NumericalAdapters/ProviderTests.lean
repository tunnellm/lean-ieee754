import NumericalAdapters.Providers

namespace NumericalAdapters.ProviderTests
open Providers Profiles Error
universe u v

/-- Site selection and the budget/floor are supplied explicitly by the caller. -/
theorem selected_binary {F : Type u} {ι : Type v} {decode : F → Option ℝ}
    (provider : ι → Binary decode) (spec : ι → ℝ × ℝ → ℝ)
    (budget floor : ι → ℝ × ℝ → ℝ)
    (laws : ∀ i, MixedProfile (spec i) (provider i).model (provider i).guard
      (budget i) (floor i)) (i : ι) {s : F × F} {x : ℝ × ℝ}
    (hr : PairRep decode s x) (hg : (provider i).guard x) :
    ∃ y, decode ((provider i).run s) = some y ∧
      MixedError (budget i x) (floor i x) (spec i x) y :=
  (provider i).transfer (laws i) hr hg

/-- Only the two requested binary operations are needed, at computed operands. -/
theorem mul_add {F : Type u} {decode : F → Option ℝ}
    (mul add : Binary decode) (um em ua ea : ℝ × ℝ → ℝ)
    (hm : MixedProfile Spec.mul mul.model mul.guard um em)
    (ha : MixedProfile Spec.add add.model add.guard ua ea)
    {a b c : F} {x y z : ℝ} (hx : ScalarRep decode a x)
    (hy : ScalarRep decode b y) (hz : ScalarRep decode c z)
    (gm : mul.guard (x,y)) (ga : add.guard (mul.model (x,y),z)) :
    ∃ p r, decode (mul.run (a,b)) = some p ∧
      decode (add.run (mul.run (a,b),c)) = some r ∧
      MixedError (um (x,y)) (em (x,y)) (x*y) p ∧
      MixedError (ua (p,z)) (ea (p,z)) (p+z) r := by
  obtain ⟨p, hp, he⟩ := mul.transfer hm (s := (a,b)) (x := (x,y)) ⟨hx,hy⟩ gm
  have hpm : p = mul.model (x,y) := Option.some.inj
    (hp.symm.trans (mul.realizes _ _ ⟨hx,hy⟩ gm))
  obtain ⟨r, hr, her⟩ := add.transfer ha (s := (mul.run (a,b),c))
    (x := (p,z)) ⟨hp,hz⟩ (by simpa only [hpm] using ga)
  exact ⟨p,r,hp,hr,he,her⟩

theorem square_root {F : Type u} {decode : F → Option ℝ}
    (p : Unary decode) (u eta : ℝ → ℝ)
    (law : MixedProfile Spec.sqrt p.model p.guard u eta)
    {a : F} {x : ℝ} (hr : ScalarRep decode a x) (hg : p.guard x) :
    ∃ y, decode (p.run a) = some y ∧ MixedError (u x) (eta x) (Real.sqrt x) y :=
  p.transfer law hr hg

theorem fused {F : Type u} {decode : F → Option ℝ}
    (p : Ternary decode) (u eta : ℝ × ℝ × ℝ → ℝ)
    (law : MixedProfile Spec.fma p.model p.guard u eta)
    {a : F × F × F} {x : ℝ × ℝ × ℝ}
    (hr : TripleRep decode a x) (hg : p.guard x) :
    ∃ y, decode (p.run a) = some y ∧
      MixedError (u x) (eta x) (x.1*x.2.1+x.2.2) y :=
  p.transfer law hr hg

theorem typed_cast {S : Type u} {F : Type v}
    {source : S → Option ℝ} {destination : F → Option ℝ}
    (p : Cast source destination) (u eta : ℝ → ℝ)
    (law : MixedProfile id p.model p.guard u eta)
    {a : S} {x : ℝ} (hr : ScalarRep source a x) (hg : p.guard x) :
    ∃ y, destination (p.run a) = some y ∧ MixedError (u x) (eta x) x y :=
  p.transfer law hr hg

example {F : Type u} {decode : F → Option ℝ} (zero : F)
    (hz : decode zero = some 0) :
    decode ((constant decode zero 0 hz).run ()) = some 0 := hz

end NumericalAdapters.ProviderTests

/-- info: 'NumericalAdapters.Providers.Binding.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Providers.Binding.transfer

/-- info: 'NumericalAdapters.ProviderTests.mul_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProviderTests.mul_add

/-- info: 'NumericalAdapters.ProviderTests.typed_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProviderTests.typed_cast

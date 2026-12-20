import NumericalAdapters.Expression

noncomputable section
namespace NumericalAdapters.ExpressionTests
open Expression

inductive Op where
  | product
  | addition

def exact : Op → ℝ → ℝ → ℝ
  | .product => (· * ·)
  | .addition => (· + ·)

def term : Term Op (Fin 3) :=
  .bin .addition (.bin .product (.input 0) (.input 1)) (.input 2)

theorem exact_value (env : Fin 3 → ℝ) :
    eval exact env term=env 0*env 1+env 2 := rfl

theorem mixed_execution {α : Type*} (decode : α → Option ℝ)
    (run : Op → α → α → α) (round : Op → ℝ → ℝ → ℝ) (g : Op → ℝ → ℝ → Prop)
    (hr : ∀ op a b x y, decode a=some x → decode b=some y → g op x y →
      decode (run op a b)=some (round op x y))
    (u eta : ℝ) (hb : ∀ op x y, g op x y → Error.MixedError u eta (exact op x y) (round op x y))
    (words : Fin 3 → α) (env : Fin 3 → ℝ) (he : ∀ i, decode (words i)=some (env i))
    (hm : g .product (env 0) (env 1))
    (ha : g .addition (round .product (env 0) (env 1)) (env 2)) :
    decode (eval run words term)=some (round .addition (round .product (env 0) (env 1)) (env 2)) ∧
      Audit exact round (fun _ => Error.MixedError u eta) env term :=
  mixed exact decode run round g hr u eta hb words env he term ⟨⟨trivial,trivial,hm⟩,trivial,ha⟩

theorem vector_affine {W : Type*} (decode : W → Option ℝ) (n : ℕ)
    (op : Op → W → W → W) (round : Op → ℝ → ℝ → ℝ) (g : Op → ℝ → ℝ → Prop)
    (hr : ∀ p a b x y, decode a=some x → decode b=some y → g p x y → decode (op p a b)=some (round p x y))
    (words : Fin 3 → Fin n → W) (env : Fin 3 → Fin n → ℝ)
    (he : ∀ i j, decode (words i j)=some (env i j))
    (hm : ∀ j,g .product (env 0 j) (env 1 j))
    (ha : ∀ j,g .addition (round .product (env 0 j) (env 1 j)) (env 2 j)) :
    ∀ j,decode (eval (fun p a b j => op p (a j) (b j)) words term j)=
      some (round .addition (round .product (env 0 j) (env 1 j)) (env 2 j)) := by
  exact relational_transfer (W:=Fin n → W) (V:=Fin n → ℝ) (fun a x => ∀ j,decode (a j)=some (x j))
    (fun p a b j => op p (a j) (b j)) (fun p x y j => round p (x j) (y j))
    (fun p x y => ∀ j,g p (x j) (y j))
    (fun p a b x y hax hby hg j => hr p (a j) (b j) (x j) (y j) (hax j) (hby j) (hg j))
    words env he term ⟨⟨trivial,trivial,hm⟩,trivial,ha⟩

end NumericalAdapters.ExpressionTests

/-- info: 'NumericalAdapters.ExpressionTests.exact_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ExpressionTests.exact_value

/-- info: 'NumericalAdapters.ExpressionTests.mixed_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ExpressionTests.mixed_execution

/-- info: 'NumericalAdapters.Expression.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Expression.transfer

/-- info: 'NumericalAdapters.Expression.audit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Expression.audit

/-- info: 'NumericalAdapters.Expression.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Expression.mixed

/-- info: 'NumericalAdapters.Expression.relational_transfer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Expression.relational_transfer
/-- info: 'NumericalAdapters.ExpressionTests.vector_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ExpressionTests.vector_affine

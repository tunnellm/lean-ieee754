import NumericalAdapters.Representation
import FP.IEEE.Software.FiniteEncoding

/-! Concrete FP storage reuses the existing exact encoder. Only representable
rationals are accepted; no input conversion rounding is hidden in the relation.
The real projection identifies signed zeros and does not assert bit equality. -/
noncomputable section
namespace FP.Adapters
open NumericalAdapters FP.IEEE

theorem encoded_scalar_rep (I : Interchange) [I.Valid] (q : ℚ) (sign : Bool)
    (hq : I.format.Representable (q : ℝ)) :
    ScalarRep I.decode? (Software.encodeFinite I q sign hq) (q : ℝ) :=
  (Software.encodeFinite_spec I q sign hq).1

theorem encoded_function_rep {ι : Type*} (I : Interchange) [I.Valid]
    (q : ι → ℚ) (sign : ι → Bool)
    (hq : ∀ i, I.format.Representable (q i : ℝ)) :
    FunctionRep I.decode? (fun i => Software.encodeFinite I (q i) (sign i) (hq i))
      (fun i => (q i : ℝ)) := fun i => encoded_scalar_rep I (q i) (sign i) (hq i)

theorem encoded_matrix_rep {ι κ : Type*} (I : Interchange) [I.Valid]
    (q : ι → κ → ℚ) (sign : ι → κ → Bool)
    (hq : ∀ i j, I.format.Representable (q i j : ℝ)) :
    MatrixRep I.decode? (fun i j => Software.encodeFinite I (q i j) (sign i j) (hq i j))
      (fun i j => (q i j : ℝ)) := fun i j => encoded_scalar_rep I _ _ (hq i j)

theorem finite_value_rep (I : Interchange) (a : I.Word) (h : I.IsFinite a) :
    ScalarRep I.decode? a (I.value a) := I.decode?_eq a h

end FP.Adapters

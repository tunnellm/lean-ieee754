import FP.Adapters.Representation
namespace FP.Adapters.RepresentationTests
open NumericalAdapters FP.IEEE

/-- Already stored finite inputs need no conversion-error hypothesis. -/
theorem finite_list_initial (I : Interchange) (xs : List I.Word)
    (h : ∀ a ∈ xs, I.IsFinite a) :
    ListRep I.decode? xs (xs.map I.value) := by
  simpa using listRep_map xs id I.value (fun a ha => finite_value_rep I a (h a ha))

theorem finite_complex_initial (I : Interchange) (a b : I.Word)
    (ha : I.IsFinite a) (hb : I.IsFinite b) :
    ComplexRep I.decode? (a, b) ⟨I.value a, I.value b⟩ :=
  ⟨finite_value_rep I a ha, finite_value_rep I b hb⟩

/-- The same storage relation excludes exceptional values for either precision. -/
example (x : ℝ) : ¬ ScalarRep fp32.decode? 0x7f800000#32 x := by
  have h : ¬ fp32.IsFinite 0x7f800000#32 := by
    unfold Interchange.IsFinite
    decide +kernel
  simp [ScalarRep, Interchange.decode?, h]
example (x : ℝ) : ¬ ScalarRep fp64.decode? 0x7ff8000000000000#64 x := by
  have h : ¬ fp64.IsFinite 0x7ff8000000000000#64 := by
    unfold Interchange.IsFinite
    decide +kernel
  simp [ScalarRep, Interchange.decode?, h]

/-- A vector index can be changed without changing any stored values. -/
example {α : Type*} {decode : α → Option ℝ} {n : ℕ}
    {a : Fin n → α} {x : Fin n → ℝ} (h : FunctionRep decode a x)
    (i : Fin n) : ScalarRep decode (a i) (x i) := h i

end FP.Adapters.RepresentationTests

import NumericalAdapters.Completion
import NumericalAdapters.Operation

/-! Apply an existing analysis theorem after supplying its contracts and a
proved execution interpretation. The conclusion is established by the analysis
theorem; it is not an assumed operation-provider law. Models and outputs need
not be scalars, and global premises are not automatically localized. -/
namespace NumericalAdapters.Instantiation

theorem transfer_theorem {M I A X : Type*}
    (algorithm : M → I → X) (run : I → A) (rep : A → X → Prop)
    (contract : M → Prop) (domain : M → I → Prop) (conclusion : I → X → Prop)
    (analysis : ∀ m, contract m → ∀ i, domain m i → conclusion i (algorithm m i))
    (model : M) (laws : contract model)
    (execution : ∀ i, domain model i → rep (run i) (algorithm model i))
    (i : I) (hi : domain model i) :
    ∃ x, rep (run i) x ∧ conclusion i x :=
  ⟨algorithm model i,execution i hi,analysis model laws i hi⟩

/-- A completed analysis function gives a total relative law, plus agreement
only where the guarded operation agrees. A fixed external selector needs the
separate `selected` equality; this theorem does not manufacture that premise. -/
theorem selected_completion {spec rounded selected : ℝ → ℝ} {guard : ℝ → Prop} {u : ℝ}
    (law : Profiles.RelativeProfile spec rounded guard (fun _ => u)) (hu : 0 ≤ u)
    (selection : selected = Completion.relativeCompletion spec rounded guard) :
    (∀ x, Error.RelativeError u (spec x) (selected x)) ∧
      (∀ x, guard x ∨ rounded x = spec x → selected x = rounded x) := by
  subst selected
  exact ⟨Completion.relativeCompletion_error law (fun _ => hu),
    fun _ h => Completion.relativeCompletion_agrees h⟩

end NumericalAdapters.Instantiation

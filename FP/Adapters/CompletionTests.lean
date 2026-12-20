import FP.Adapters.Completion
namespace FP.Adapters.CompletionTests
open NumericalAdapters
universe u

/-- One unchanged rounded execution can consume the completed model's pure-relative
contract once its trace guard proves agreement; the output gets both magnitude bounds. -/
theorem completed_execution_two_sided {ι : Type u} {α : Type*}
    {spec rounded : ι → ℝ} {guard traceGuard : ι → Prop} {budget : ι → ℝ}
    {execute : ι → α} {decode : α → Option ℝ}
    (h : RelativeProfile spec rounded guard budget) (hb : ∀ i, 0 ≤ budget i)
    (hr : NumericalAdapters.OperationRealizesOn execute decode rounded traceGuard)
    (hc : ∀ i, traceGuard i → guard i ∨ rounded i = spec i)
    (i : ι) (hi : traceGuard i) :
    ∃ r, decode (execute i) = some r ∧
      (1 - budget i) * |spec i| ≤ |r| ∧ |r| ≤ (1 + budget i) * |spec i| := by
  have hreal := FP.Adapters.OperationRealizesOn.relativeCompletion hr hc
  refine ⟨relativeCompletion spec rounded guard i, hreal.value i hi, ?_⟩
  exact relative_two_sided (relativeCompletion_error h hb i)

/-- Completion outside the analysis domain need not equal the supplied rounded
operation. Consequently no execution transfer is available there automatically. -/
example :
    relativeCompletion (fun _ : Unit => (1 : ℝ) / 2) (fun _ => (0 : ℝ))
      (fun _ => False) () ≠ (0 : ℝ) := by
  norm_num [relativeCompletion]

end FP.Adapters.CompletionTests

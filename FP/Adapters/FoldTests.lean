import NumericalAdapters.Fold
import FP.Adapters.IEEE

namespace FP.Adapters.FoldTests
open NumericalAdapters
universe u

/-- A concrete recurrence reuses the generic transfer rule. The product is rounded
before the addition and every guard is checked at the current rounded state. -/
theorem guarded_horner_transfer {α : Type u} {exec : ScalarExecution α}
    {model : ScalarModel} {guards : ScalarGuards} (hreal : RealizesOn exec model guards)
    {a t : α} {s x : ℝ} {cs : List α} {bs : List ℝ}
    (ha : exec.decode a = some s) (ht : exec.decode t = some x)
    (hinputs : List.Forall₂ (fun c b => exec.decode c = some b) cs bs)
    (hguards : FoldGuards (fun r b => model.mulAdd r x b)
      (fun r b => guards.mul r x ∧ guards.add (model.mul r x) b) s bs) :
    exec.decode (cs.foldl (fun r c => exec.mulAdd r t c) a) =
      some (bs.foldl (fun r b => model.mulAdd r x b) s) := by
  apply foldl_transfer (rep := fun a s => exec.decode a = some s)
    (inputRep := fun c b => exec.decode c = some b) _ hinputs ha hguards
  intro a s c b has hcb hg
  exact hreal.mulAdd has ht hcb hg.1 hg.2

/-- Empty schedules require neither an arithmetic site nor a nonzero initial value. -/
example {α : Type u} {exec : ScalarExecution α}
    {model : ScalarModel} {guards : ScalarGuards} (hreal : RealizesOn exec model guards)
    {a t : α} {s x : ℝ} (ha : exec.decode a = some s) (ht : exec.decode t = some x) :
    exec.decode (([] : List α).foldl (fun r c => exec.mulAdd r t c) a) = some s := by
  simpa using guarded_horner_transfer hreal ha ht (.nil) (by trivial)

/-- A changing invariant can track the number of rounded sites. -/
example :
    FoldGuards (fun (s : ℕ) (b : ℕ) => s + b) (fun s b => s ≤ s + b)
      0 [2, 3] ∧ ([2, 3].foldl (fun s b => s + b) 0 = 5) := by
  refine ⟨?_, by decide⟩
  exact (foldGuards_of_invariant (P := fun n s => s ≤ 3 * n) (input := fun b => b ≤ 3) (n := 0)
    (fun n s b hb hs => ⟨Nat.le_add_right s b, by omega⟩)
    (by intro b hb; simp at hb
        rcases hb with rfl | rfl <;> decide) (by decide)).1

end FP.Adapters.FoldTests

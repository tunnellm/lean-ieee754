import NumericalAdapters.Schedule

/-! The canonical first-product dot schedule and its guarded execution transfer. -/
namespace NumericalAdapters.Reduction
/-- A separately rounded dot with a first-product start; this is distinct
from zero-initialized accumulation and from a single-rounding FMA chain. -/
def sequentialDot {α : Type*} (zero : α) (add mul : α → α → α) :
    (n : ℕ) → (Fin n → α) → (Fin n → α) → α
  | 0, _, _ => zero
  | n + 1, x, y => Fin.foldl n (fun s i => add s (mul (x i.succ) (y i.succ)))
      (mul (x 0) (y 0))

def DotGuards (model : ScalarModel) (guards : ScalarGuards)
    (n : ℕ) (x y : Fin n → ℝ) : Prop :=
  (∀ i, guards.mul (x i) (y i)) ∧
  match n with
  | 0 => True
  | n + 1 => FoldGuards
      (fun (s : ℝ) (i : Fin n) => model.add s (model.mul (x i.succ) (y i.succ)))
      (fun s i => guards.add s (model.mul (x i.succ) (y i.succ)))
      (model.mul (x 0) (y 0)) (List.finRange n)

theorem sequentialDot_transfer {α : Type} {exec : ScalarExecution α}
    {model : ScalarModel} {guards : ScalarGuards}
    (hr : RealizesOn exec model guards) {zero : α} (hz : exec.decode zero = some 0)
    (n : ℕ) (cs ds : Fin n → α) (x y : Fin n → ℝ)
    (hx : ∀ i, exec.decode (cs i) = some (x i))
    (hy : ∀ i, exec.decode (ds i) = some (y i))
    (hg : DotGuards model guards n x y) :
    exec.decode (sequentialDot zero exec.add exec.mul n cs ds) =
      some (sequentialDot 0 model.add model.mul n x y) := by
  cases n with
  | zero => exact hz
  | succ n =>
      exact Schedule.finFold_transfer (rep := fun a s => exec.decode a = some s)
        (fun a s i ha hs => hr.add _ _ _ _ ha
          (hr.mul _ _ _ _ (hx i.succ) (hy i.succ) (hg.1 i.succ)) hs)
        (hr.mul _ _ _ _ (hx 0) (hy 0) (hg.1 0)) hg.2

end NumericalAdapters.Reduction

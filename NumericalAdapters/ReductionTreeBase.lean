import Mathlib.Data.List.Basic

/-! The existing FP reduction syntax, shared without IEEE dependencies. -/
namespace FP

inductive ReductionTree where
  | zero
  | input (i : ℕ)
  | add (left right : ReductionTree)
  deriving Repr, DecidableEq

namespace ReductionTree

def eval {α : Type} (zero : α) (add : α → α → α) (x : ℕ → α) : ReductionTree → α
  | .zero => zero
  | .input i => x i
  | .add l r => add (eval zero add x l) (eval zero add x r)

def leaves : ReductionTree → List ℕ
  | .zero => []
  | .input i => [i]
  | .add l r => l.leaves ++ r.leaves

def height : ReductionTree → ℕ
  | .zero | .input _ => 0
  | .add l r => max l.height r.height + 1

def additions : ReductionTree → ℕ
  | .zero | .input _ => 0
  | .add l r => l.additions + r.additions + 1

end ReductionTree
end FP

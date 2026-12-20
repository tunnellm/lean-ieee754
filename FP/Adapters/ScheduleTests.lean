import NumericalAdapters.Schedule

namespace FP.Adapters.ScheduleTests
open NumericalAdapters.Schedule

theorem sequence_order_matters :
    ((fun x : ℤ => x + 1) ∘ (fun x => 2 * x)) 0 ≠
      ((fun x : ℤ => 2 * x) ∘ (fun x => x + 1)) 0 := by decide +kernel

def leftTree : Tree Unit := .node () (.node () .nil .nil) .nil
def rightTree : Tree Unit := .node () .nil (.node () .nil .nil)

theorem tree_child_order_matters :
    evalTree (fun (_ : Unit) (x y : ℤ) => x - y) 1 leftTree ≠
      evalTree (fun (_ : Unit) (x y : ℤ) => x - y) 1 rightTree := by decide +kernel

end FP.Adapters.ScheduleTests

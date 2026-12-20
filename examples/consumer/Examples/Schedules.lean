import FP.Adapters.SelectedDot
import FP.Adapters.SelectedHorner
import FP.Adapters.SelectedMixed

/-! Exercise each selected schedule on both interchange formats. The
nontrivial cancellation and exception witnesses are in the corresponding
FP verification modules. -/
namespace Examples.Schedules
open FP FP.IEEE FP.Adapters.Selected NumericalAdapters

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

private def zero (I : Interchange) : I.Word := positiveZero I

private noncomputable def checks (I : Interchange) [I.Valid] (m : Mode) : List Nat :=
  let x := fun _ : Nat => zero I
  [ (sum I m x (sequentialTree 0 2)).word.toNat,
    (sum I m x (pairwiseTree 0 2)).word.toNat,
    (Dot.separate I m x x 1).value.toNat,
    (Dot.fused I m x x 1).value.toNat,
    (Horner.result I m false (zero I) (zero I) [zero I]).word.toNat,
    (Horner.result I m true (zero I) (zero I) [zero I]).word.toNat ]

example (m : Mode) : checks fp32 m = [0,0,0,0,0,0] := by cases m <;> decide +kernel
example (m : Mode) : checks fp64 m = [0,0,0,0,0,0] := by cases m <;> decide +kernel
example (m : Mode) : (Mixed.result m m m [0#32]).word.toNat = 0 := by cases m <;> decide +kernel

end Examples.Schedules

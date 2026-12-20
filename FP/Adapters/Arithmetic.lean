import FP.Adapters.SelectedCast
import FP.Adapters.SelectedDivision
import FP.Adapters.SelectedFMA

/-! One selector for every operation in a destination format. Each field
returns a rich provider. Use its finiteOnly view for existing proofs. -/
namespace FP.Adapters
open FP.IEEE NumericalAdapters

structure Arithmetic (I : Interchange) where
  mode : Mode

namespace Arithmetic

def atSite (I : Interchange) {ι : Type*} (plan : ModePlan ι) (i : ι) : Arithmetic I :=
  ⟨plan i⟩

noncomputable section
variable {I : Interchange} [I.Valid] (p : Arithmetic I)

abbrev add := (Selected.add I p.mode).rich
abbrev sub := (Selected.sub I p.mode).rich
abbrev mul := (Selected.mul I p.mode).rich
abbrev div := (Selected.div I p.mode).rich
abbrev sqrt := (Selected.sqrt I p.mode).rich
abbrev fma := (Selected.fma I p.mode).rich
abbrev convert (S : Interchange) [S.Valid] := (Selected.convert S I p.mode).rich

theorem finite_add (x y : I.Word) :
    (p.add.apply (x,y)).finiteOnly = I.decode? (p.add.finiteOnly.run (x,y)) :=
  p.add.projection _

/-- Per-site mode changes do not alter the stored intermediate. The
second operation receives the first result, including nonfinite words. -/
theorem mulAdd (q : Arithmetic I) (a b c : I.Word) :
    (p.mul.operation.thenOp (RichIEEE.operation I
      (fun x => Software.add I (ModeProfile.toIEEE q.mode) x c))).apply (a,b) =
    (RichIEEE.operation I (fun s : I.Word × I.Word =>
      (Software.mul I (ModeProfile.toIEEE p.mode) s.1 s.2).bind
        fun x => Software.add I (ModeProfile.toIEEE q.mode) x c)).apply (a,b) := rfl

end
end Arithmetic
end FP.Adapters

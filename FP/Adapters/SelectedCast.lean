import FP.Adapters.SelectedBinary
import FP.IEEE.Software.Widening

namespace FP.Adapters.Selected
open FP.IEEE Interchange NumericalAdapters ModeProfile

/-- Mode and range refer to the destination. Both datums are typed,
including same-format conversions that quiet signaling NaNs. -/
noncomputable def convert (S D : Interchange) [S.Valid] [D.Valid] (m : Mode) :
    Site D m (ScalarRep S.decode?) id (fun _ => True) (Spec.Conversion S D (toIEEE m)) where
  run := Software.convert S D (toIEEE m)
  correct := Software.convert_spec S D (toIEEE m)
  finite := by
    intro s x hs _ ho
    obtain ⟨q,hq,rfl⟩ := rational S hs
    rw [Software.convert_finite S D (toIEEE m) s q hq]
    exact (Software.roundWithMode_spec D (toIEEE m) q _).finite ho

theorem widen (m : Mode) {w : fp32.Word} {x : ℝ} (h : fp32.decode? w = some x) :
    ((convert fp32 fp64 m).rich.apply w).finiteOnly = some x ∧
    ((convert fp32 fp64 m).rich.apply w).flags = some FlagSet.clear := by
  obtain ⟨q,hq,rfl⟩ := rational fp32 h
  have hw := Software.convert32To64_exact (toIEEE m) w q hq
  refine ⟨((convert fp32 fp64 m).rich.projection w).trans hw.1, ?_⟩
  change some (EventLog.observe (Software.convert fp32 fp64 (toIEEE m) w).flags) = _
  rw [hw.2]
  rfl

end FP.Adapters.Selected

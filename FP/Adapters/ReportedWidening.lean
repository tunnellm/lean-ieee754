import FP.Adapters.ReportedIEEE
import FP.Adapters.SelectedCast
import NumericalAdapters.ReportedMixed

namespace FP.Adapters.ReportedIEEE
open FP.IEEE Interchange NumericalAdapters

theorem widen (m : Mode) :
    ReportedMixed.ExactWidening fp32.decode? ((convert fp32 fp64).op m) := by
  intro a x h
  obtain ⟨q,hq,rfl⟩ := Selected.rational fp32 h
  have hw := Software.convert32To64_exact (ModeProfile.toIEEE m) a q hq
  refine ⟨hw.1, ?_⟩
  change EventLog.observe (Software.convert fp32 fp64 (ModeProfile.toIEEE m) a).flags = _
  rw [hw.2]
  rfl

end FP.Adapters.ReportedIEEE

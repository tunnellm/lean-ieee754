import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics

namespace NumericalAdapters.FloatLibBackend
open FloatLib.Floats.Formats.BinaryInterchange

/-- Nonfinite models have no finite real projection. -/
noncomputable def finiteDecode (fmt : FloatFormat) (x : Model fmt) : Option ℝ :=
  if Model.isFinite x = true then some (Model.toReal x) else none

end NumericalAdapters.FloatLibBackend

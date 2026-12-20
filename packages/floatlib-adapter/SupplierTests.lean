import FloatLib.Floats.Formats.BinaryInterchange.Status.Runtime
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Proof
import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog

/-! Kernel checks of the pinned supplier's own policy, independent of FP. -/
namespace NumericalAdapters.FloatLibSupplierTests
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
private def w (n : Nat) : Model .binary32 := Model.ofNatBits n

theorem widening_payload : Model.nanPayload (Model.castWithStatus .binary32 .binary64 (w 0x7fc00001)).value = 1 := by decide +kernel

theorem invalid_product : (Model.fmaWithStatus (w 0) (w 0x7f800000) (w 0x7fc00001)).status.invalid = true := by decide +kernel

example : (Model.divWithStatus (w 0x3f800000) (w 0x80000000)).status.divideByZero = true := by decide +kernel

example : (Model.addWithStatus (w 0x3f800000) (w 0xbf800000) .towardNegativeInfinity).value = w 0x80000000 := by decide +kernel

example : (Model.subWithStatus (w 0) (w 0x7fc00001)).value = w 0xffc00001 := by decide +kernel

example : (Model.mulWithStatus (w 0x7f7fffff) (w 0x40000000) .towardZero).status.overflow = true := by decide +kernel

example : (Model.sqrtWithStatus (w 0xbf800000)).status.invalid = true := by decide +kernel

#print axioms widening_payload
#print axioms invalid_product
end NumericalAdapters.FloatLibSupplierTests

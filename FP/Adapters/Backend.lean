import FP.Adapters.IEEE
import FP.Adapters.IEEEAddition
import FP.Adapters.IEEESubtraction
import FP.Adapters.IEEEMultiplication
import FP.Adapters.IEEEDivision
import FP.Adapters.IEEESquareRoot
import FP.Adapters.IEEEFMA
import NumericalAdapters.Heterogeneous

/-! FP operation suppliers for the neutral contracts. All exported operations
use the specified nearest-even selector and explicit finite/range guards. -/
noncomputable section
namespace NumericalAdapters.FPBackend
open FP.IEEE

abbrev binary32 := fp32
abbrev binary64 := fp64

export FP.Adapters (nearestEvenModel nearestEvenExecution noOverflowGuards safeGuards
  nearestEven_realizes nearestEven_relative_realizes nearestEven_mixed_contracts
  nearestEven_relative_contracts binary32_mixed_adapter binary64_mixed_adapter
  binary32_relative_adapter binary64_relative_adapter)

namespace Add
export FP.Adapters.IEEEAddition (model storedGuard relative_profile mixed_profile
  realizes execution_relative execution_mixed execution_tiny_exact tiny_exact)
theorem exact_profile (F : Format) :
    Profiles.ExactProfile (fun i : ℝ × ℝ => i.1+i.2) (model F)
      (fun i => F.Representable (i.1+i.2)) :=
  ⟨fun _ h => F.roundFinite_exact h⟩
end Add

namespace Sub
export FP.Adapters.IEEESubtraction (model storedGuard relative_profile mixed_profile
  realizes execution_relative execution_mixed execution_tiny_exact tiny_exact cancellation_zero)
theorem exact_profile (F : Format) :
    Profiles.ExactProfile (fun i : ℝ × ℝ => i.1-i.2) (model F)
      (fun i => F.Representable (i.1-i.2)) :=
  ⟨fun _ h => F.roundFinite_exact h⟩
end Sub

namespace Mul
export FP.Adapters.IEEEMultiplication (model relative_profile strong_profile mixed_profile
  exact_profile realizes execution_relative execution_mixed execution_exact)
end Mul
namespace Div
export FP.Adapters.IEEEDivision (model relative_profile strong_profile mixed_profile
  exact_profile realizes execution_relative execution_mixed execution_exact)
end Div
namespace Sqrt
export FP.Adapters.IEEESquareRoot (model relative_profile strong_profile mixed_profile
  exact_profile realizes execution_relative execution_mixed execution_exact)
end Sqrt
namespace FMA
export FP.Adapters.IEEEFMA (exact model run relative_profile mixed_profile exact_profile realizes)
end FMA

end NumericalAdapters.FPBackend

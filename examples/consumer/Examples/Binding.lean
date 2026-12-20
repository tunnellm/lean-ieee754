import FP.Adapters.Version

/-! Specialize the same environment to different source and destination widths. -/
namespace Examples.Binding
open FP.IEEE Software FP.Adapters.Binding

example (x y : fp32.Word) (z : fp64.Word) (m : RoundingMode) :
    Spec.Fma fp32 fp32 fp64 fp64 m x y z (mixedFma fp32 fp32 fp64 fp64 m x y z) :=
  (conformance.operations.double.operations.numeric.fused fp32 fp32 fp64 x y z).localResult m

example (x : fp64.Word) (env : Env) (e : Exception) :
    (env.run (fun m => convert fp64 fp32 m x)).2.flags e = true ↔
      env.flags e = true ∨ (convert fp64 fp32 env.mode x).flags e = true :=
  ((conformance.operations.single.operations.numeric.cast fp64 x).execution env).2.2 e

end Examples.Binding

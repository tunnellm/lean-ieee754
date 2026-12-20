# Downstream examples

This is a separate Lake package that depends on FP through `path = "../.."`.
It shares the parent checkout's dependency cache, but each example imports
public FP modules and has its own checked theorem.

From the FP checkout, run:

```sh
lake exe cache get
lake build FP FP.Verification fp
cd examples/consumer
lake build
```

| File | What it proves |
| --- | --- |
| [Binding.lean](Examples/Binding.lean) | Specialize the conformance record to mixed-format FMA and sticky flags on narrowing. |
| [Selected.lean](Examples/Selected.lean) | All seven operations share one selector, with explicit site overrides and finite projection. |
| [Schedules.lean](Examples/Schedules.lean) | Kernel checks exercise all five selectors across binary32 and binary64 sums, dots, Horner and mixed accumulation. |
| [MixedSum.lean](Examples/MixedSum.lean) | A binary32 input list is converted and accumulated in binary64, then narrowed to binary32 with explicit conversion guards and a mixed bound. |
| [FusedHorner.lean](Examples/FusedHorner.lean) | Binary32 fused Horner with a gamma bound and an underflow residual. The quadratic example derives all intermediate guards from input bounds. |
| [AbstractDot.lean](Examples/AbstractDot.lean) | The traditional componentwise backward bound for any rounding function satisfying the relative-error model. |
| [IEEEDot.lean](Examples/IEEEDot.lean) | A mixed forward bound for every five-term fp32 dot product with finite decoded operands in `[-1, 1]`; a kernel-checked interval certificate supplies the intermediate range conditions. |
| [CompensatedSum.lean](Examples/CompensatedSum.lean) | Every five-term fp64 compensated sum with finite decoded operands in `[-1, 1]` has absolute error less than `10⁻¹²`, including inputs subject to gradual underflow. |

All examples use nearest-even where IEEE arithmetic is involved. The dot
example uses separate multiply/add operations; the compensated-sum example
uses the library's specific TwoSum schedule. The proofs do not assume that a
hardware implementation executes either schedule.

For a new directory, follow [Using FP](../../docs/Using.md). Adjust the FP path
and omit `packagesDir` if the new project should have its own dependency cache.

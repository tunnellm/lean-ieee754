# Reported arithmetic on two suppliers

[RichProof.lean](shared/RichProof.lean) imports only the neutral core.
The [FP](fp/Demo.lean) and [FloatLib](floatlib/Demo.lean) consumers each
instantiate its `Backend` with their own words, readers, rounding laws and
guards. Run `lake build` in each directory in sequence. The two projects
share a source tree and require different Lean versions.

| Capability | FP on 4.33.1 | FloatLib on 4.34.0 |
| --- | --- | --- |
| Word, class, sign, NaN kind and payload | Interchange word and typed payload | BinaryInterchange model and natural payload |
| Local flags and incoming sticky state | Five deterministic rounding modes | Four modes, nearest-away unavailable |
| Numerical profiles used here | Nearest-even, no-overflow guards | Nearest-even, closed finite range guards |
| Exact finite binary32 to binary64 with clear flags | All five modes | All four supported modes |
| Payload conversion | Align high bits | Keep the payload integer if it fits, otherwise zero |
| Finite opt-out | Both zeros map to real zero. Nonfinite words have no real projection. | Same projection convention |

The numerical proofs cover sequential and tree sums, separate, fused and
tree dot products, separate and fused Horner, mixed accumulation and upper
triangular back substitution. Operations use binary32 except for the
binary64 accumulator in the mixed example. The final cast consumes the
computed accumulator. Each consumer supplies real profile proofs, leaving
the input representation, range, pivot, triangular and size conditions
visible at the call site. The mixed backward theorem retains the effect
of underflow and pivot discrepancies.

The shared proofs relate the returned word to a numerical bound under
those hypotheses and the sticky report to the executed sites. They do
not equate supplier payload choices, outcomes across different schedules,
or flags with numerical errors. A finite overflow saturation can still
have a real projection. Adding a reader to a finite-only binding leaves
flags unknown. The demos check missing information and unsupported modes
as well as actual exceptional executions. See the [FloatLib supplier
audit](../../../../packages/floatlib-adapter/Supplier.md) for mode limits.

# Binary arithmetic with status in FloatLib

The independent supplier selected for rich execution is
[`BinaryInterchange.Model`](https://github.com/lean-dojo/FloatLib/tree/7fc753899afed9562018fe09f336403b179eedbd/FloatLib/Floats/Formats/BinaryInterchange)
at the [package pin](lakefile.toml), Lean 4.34.0. This source audit includes
[kernel checks of seven concrete outcomes](SupplierTests.lean).
The existing [finite adapter](FloatLibNumericalAdapter/Operations.lean)
proves nearest-even results on guarded inputs. The
[reported operations](FloatLibNumericalAdapter/Reported.lean) use the
same execution for rich and finite projections.

[Reader and flag laws](FloatLibNumericalAdapter/Observation.lean) prove
classification, sign, kind, payload, raw encoding, flag injection and union.
[Special-value proofs](FloatLibNumericalAdapter/Special.lean) connect
operand selection to all arithmetic results. The conversion proof preserves
the selected sign, quiets the result and characterizes the exact payload
and all flags. [Site conditions](FloatLibNumericalAdapter/Status.lean)
use the exact dyadic and scaled-rational classifiers supplied by FloatLib.
These are correspondence proofs to the pinned implementation. They do
not establish independent IEEE conformance of those classifiers.

## Execution and observation

Paths in this table are relative to the linked directory.

| Source | Upstream declarations | Adapter correspondence |
| --- | --- | --- |
| `Model/Carrier.lean` | `Model.bits`, `ofBits`, `toBits`, `signBit`, class predicates, `nanPayload` | Recover the exact word, class and sign, including both zeros and infinities. Prove that the finite projection agrees with `finiteDecode` using `isFinite` before `toReal`. |
| `Model/Carrier.lean` | `chooseNaN1`, `chooseNaN2`, `chooseNaN3`, `quietNaN` | Distinguish input signaling from output quieting. Check leftmost signaling priority, then leftmost quiet selection, and the generated invalid case separately. |
| `Rounding/Mode.lean` | `IEEERoundingMode` | Map nearest-even, toward-zero, toward-positive and toward-negative exactly. Return unsupported for nearest-away. |
| `Status/Runtime.lean`, `Status/Proof.lean` | `addWithStatus`, `subWithStatus`, `mulWithStatus`, `divWithStatus`, `sqrtWithStatus`, `fmaWithStatus` and the corresponding value theorems | Bind each operation once. Take both fields from its `IEEEOutcome`. Transport numerical profiles only where proved for that mode and domain. |
| `Conversion/Cast/Runtime.lean`, `Conversion/Cast/Proof.lean` | `castWithStatus`, `castWithStatus_value` | Prove widening and narrowing separately, including finite rounding status, signaling conversion and destination payload policy. |
| [Numerics/IEEEStatus.lean](https://github.com/lean-dojo/FloatLib/blob/7fc753899afed9562018fe09f336403b179eedbd/FloatLib/Numerics/IEEEStatus.lean) | `IEEEStatus.isSet` and `union` | Map invalid, divide-by-zero, overflow, underflow and inexact pointwise. Prove that union commutes with accumulation including incoming flags. |

The upstream value equations relate status-bearing operations to their
rounded values. Additional status facts include `divWithStatus_divideByZero`,
`fmaWithStatus_invalid` and the finite dyadic case equations. Use the
supplier's exact dyadic and scaled rational status rules for the remaining
fields. A finite saturated output alone cannot determine overflow.

## Policy differences that affect proofs

* For unequal IEEE descriptors, `propagatedNaN` keeps a payload that fits
  below the destination quiet bit and substitutes zero otherwise. FP
  aligns the high bits. Widening binary32 payload 1 gives payload 1 here
  and 2²⁹ in FP. A generic conversion theorem must take a payload relation.
* `subWithStatus x y` calls addition with `neg y`. Account for that sign
  transformation before comparing NaN words.
* The fused path tests invalid products even with a quiet NaN addend.
  Preserve its single rounding and local flags. A separate multiplication
  followed by addition has two events.

Sequential and tree sums need addition and explicit leaf and padding
semantics. Dots and Horner need separate multiply/add and fused paths.
Mixed sums need casts on both sides of the accumulator. Triangular solve
also needs subtraction, division and the actual pivot guards. For each
schedule, the same neutral theorem must consume the independent supplier's
operation evidence. Equality of final real projections cannot establish
equality of event logs, flags or words.

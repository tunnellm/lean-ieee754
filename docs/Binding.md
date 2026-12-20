# Binary software binding audit

The governing text is [IEEE 754-2019](https://dms-discourse-static.s3.dualstack.us-east-1.amazonaws.com/original/3X/b/7/b7b9c1edaf4019395d2b8315620948e240bf3f8f.pdf)
(SHA-256 `7d3eaec5941f7b01940db47af443c51537a65be393f37e02a412776832bed347`).
Section numbers below refer to that edition. Sections 1–2 supply terminology
and scope. Section 3.1.2 makes supported arithmetic and supported interchange
separate obligations. This audit treats binary32 and binary64 as **both**.
It covers the explicit software operations in [FP/IEEE](../FP/IEEE).
It does not certify the Lean programming environment.

Read each row together with §§6–7. An arithmetic witness must determine the
destination word, including a zero sign or NaN policy, and each of the five
local flags. It must account for all inputs, including nonfinite operands,
for every supported combination of source and destination formats. A
projection to real numbers only witnesses the finite case. An operation
that cannot raise exceptions must preserve incoming flags. The [binding record](../FP/Adapters/Version.lean)
groups these obligations by format and operation family.

## Formats and attributes

| Sections | Source evidence | Contract scope |
| --- | --- | --- |
| 3.1–3.4, 3.6 | `Encoding.lean` defines `fp32` and `fp64`. `Fields.pack_unpack`, `unpack_pack`, `Datum.encode_decode` and `decode_encode` give lossless interchange. `Projection.lean` connects exact rational and real values. | `Basic` fixes widths 32/64, precision 24/53, bias 127/1023 and normal exponent limits. The initial word is positive zero. |
| 4.1–4.2 | `Environment.lean` provides explicit `RoundingMode`, `Env.setMode`, `run_mode` and flag state. | `Evaluation.block_spec` and `dynamic` handle scoped and explicit mode changes. |
| 4.3.1–4.3.3 | `Spec.isFiniteRound_iff`, `Spec.IsFiniteRound.unique`, `Spec.noOverflowWithMode_iff`, `Spec.overflowWithMode_nearestEven_iff`, `Software.roundWithMode_finite_iff`, `Software.roundSqrt_finite_iff` | `RoundingLaws` covers whole-set ties, directed extrema and real overflow intervals. |

Use nearest-even by default. The binding also supports ties away as a
rounding attribute in addition to the three directed modes. Binary's
optional ties-away attribute does not remove the named ties-away operations.
For the existing global inequalities, see `Format.roundFinite_nearest`,
`Spec.roundWithMode_up_le` and `Spec.roundWithMode_le_down`. Nearest-point
optimality alone does not determine the tie winner.

## Operations

Declaration names in this table are relative to `FP.IEEE.Software` unless
an alternative source is given.

| Sections and result | Evidence | Contract scope |
| --- | --- | --- |
| 5.1 general computation | `Spec.Rounding`, `roundWithMode_spec` | The exact intermediate is rounded once to the chosen destination for the arithmetic operations below. |
| 5.3.1, 5.9 integral floating result | `roundToIntegral_spec`, `roundToIntegralExact_spec`, `roundToIntegral_zero_word`, `roundToIntegral_nan_word` | The five named directions suppress inexact. The exact-reporting variant uses the current direction. |
| 5.3.1 neighbors | `nextUp_finite_spec`, `nextDown_finite_spec`, `next_from_zero`, `next_minSubnormal`, `next_flags`, `next_nan`, `next_infinity` | `Basic.upward` and `downward` give adjacency. `special` and `AuxiliaryLaws` cover zero signs and endpoints. |
| 5.3.1 remainder | `Spec.nearestEvenQuotient_roundEven`, `Spec.remainder_representable`, `remainder_spec`, `remainder_flags` | The exact remainder retains the dividend sign on zero. Invalid inputs are handled separately. |
| 5.3.3 scaling and exponent | `scaleBInt32_spec`, `scaleBBounded_eq_scaleB`, `scaleBInt32_extremes`, `logBFormat_int32_range`, `logBInt_spec`, `logBFloat_spec` | `AuxiliaryLaws` covers bounded scaling and the signed 32-bit exponent range. `Audit.Arithmetic` also includes floating logB. |
| 5.4.1 addition, subtraction, multiplication | `binary_iff`, `mixed_iff`, `binary_zero`, `mixed_nan_source` in `ArithmeticAudit` | `ArithmeticLaws` includes word uniqueness, NaN selection and zero signs. |
| 5.4.1 division | `ArithmeticAudit.division_iff`, `mixedDiv_invalid_iff`, `mixedDiv_divideByZero_iff` | Both the pole and invalid cases are covered. |
| 5.4.1 square root | `ArithmeticAudit.sqrt_iff`, `mixedSqrt_zero`, `roundSqrt_finite_iff` | Rounding uses the real square root even for irrational values. |
| 5.4.1 fused multiply-add | `ArithmeticAudit.fma_iff`, `fused_zero`, `fused_invalid`, `fused_nan_source`, `mixedFma_finite` | The product is unrounded. Zero times infinity with a quiet NaN addend raises invalid. |
| 5.4.1 integer sources | `IntegerKind.bounds`, `IntegerKind.endpoints`, `fromBits_iff`, `fromBits_exact`, `fromInteger_overflow`, `fromInteger_no_underflow` | Signed and unsigned widths have explicit endpoint and overflow proofs. |
| 5.8 integer results | `toBits_iff`, `toBitsExact_iff`, `Spec.ToInteger.unique`, `IntegerKind.value_ofInt` | Clamp after rounding. NaNs map to zero. Invalid takes priority over inexact. |
| 5.4.2 format conversion | `ArithmeticAudit.conversion_iff`, `convert_self`, `convert32To64_exact`, `convertNaN_payload_roundtrip` | All four pairs are covered, with high-bit alignment of payloads. |
| 5.4.2, 5.12.1–2 decimal text | [DecimalParsing](../FP/IEEE/Software/DecimalParsing.lean), [DecimalRounding](../FP/IEEE/Software/DecimalRounding.lean), [DecimalRoundTrip](../FP/IEEE/Software/DecimalRoundTrip.lean) | `parseDecimal_iff` and `parseDecimal_none_iff` cover grammar and results. `roundSignificantDecimal_optimal`, `roundSignificantDecimal_midpoint` and `formatDecimal_finite_spec` cover all five modes. `parse_formatDecimal32` and `parse_formatDecimal64` recover finite words with either nearest mode on each leg. |
| 5.4.3, 5.12.1, 5.12.3 hexadecimal text | [HexParsing](../FP/IEEE/Software/HexParsing.lean), [HexFormatting](../FP/IEEE/Software/HexFormatting.lean) | `parseHex_iff` and `parseHex_none_iff` require both `0x` and `p` on finite tokens, ignoring case. `formatHex_finite` proves the requested precision and local flags, `formatHex_exact` the all-mode finite round trip, and `formatHex_special_convert` the special result. |
| 5.5.1 copy, negate, absolute value, copySign | `sign_words`, `sign_operations_quiet`, `sign_operations_preserve_fraction`, `sign_operations_preserve_exponent` | Whole-word equalities cover all classes and preserve signaling bits. |
| 5.6.1, 5.11 comparisons | [Predicates](../FP/IEEE/Software/Predicates.lean), `compareDatum_finite`, `compareDatum_zeros`, `compareDatum_unordered` | `Predicate.result` covers all four outcomes and five flags across formats. `compare_infinity_finite` and `compare_infinities` check the endpoints. |
| 5.7.1 version queries | [Version](../FP/Adapters/Version.lean), `version1985_iff`, `version2008_iff`, `version2019_iff`, `quiet` | The environment is the explicit FP interface described below. |
| 5.7.2 class, sign, normal, finite, zero, subnormal, infinite, NaN, signaling, canonical and radix queries | `classification`, `queries`, `isFinite_spec` | Class follows sign, exponent, fraction and quiet bit. Every word re-encodes identically. These functions return pure values. |
| 5.7.2, 5.10 totalOrder and totalOrderMag | `totalOrder_finite`, `totalOrder_zeros`, `totalOrder_infinity_finite`, `totalOrder_nan_number`, `totalOrder_nan`, `totalOrderMag_abs`, `totalOrderMag_tie` | `OrderingLaws` includes word order and magnitude ties. Both observations are quiet. |
| 5.7.4 flag groups | [FlagGroups](../FP/IEEE/FlagGroups.lean), `Env.groups`, `Env.run_quiet`, `Env.run_indicator`, `Env.run_pair`, `Env.isolated` | Arbitrary masks and incoming state, including selective clearing before a computation and restoration afterward. |

### Edition queries

`FP.Adapters.Binding` names the software environment consisting of the
two basic word formats, operation inventory in this table, explicit
evaluation rules and default exception state. The three nullary Boolean
queries describe this interface only. They say nothing about Lean's own
floating-point operators, a consumer that changes the inventory or
policies, or processor support. `quiet` proves that all three preserve
the incoming mode and every sticky flag.

* `is754version1985` returns false. [The 1985 edition](https://www.ime.unicamp.br/~biloti/download/ieee_754-1985.pdf)
  includes binary-to-decimal conversion in §5.6. Section 6.2 requires
  invalid for signaling NaNs in §5 operations, with discretion for an
  unchanged-format copy. FP formats binary32 `0x7f800001` at nine digits
  into `snan` (or `snan(1)` with payload) with invalid clear. This is a format change. See
  `signalingCounterexample`.
* `is754version2008` returns false. [The 2008 edition](https://pub.sergev.org/doc/ieee754-2008.pdf)
  requires `minNum` in §5.3.1. FP supplies no such operation. In
  `minimumCounterexample`, even the positive unequal test on 3 and 2
  fails for every homogeneous binary32 two-word primitive returning a
  word. Mixed dispatch at equal widths has the same arithmetic. A user
  can write a program selecting the lesser operand. That would extend
  the declared interface. The [revision history](https://grouper.ieee.org/groups/msc/ANSI_IEEE-Std-754-2019/background/)
  explains the change in 2019.
* `is754version2019` returns true for the scoped formal contract
  `Binary2019`. Its witness `binary2019` combines the operational laws
  for both formats before defining this query. The correspondence of
  that contract with the written clauses is the subject of this audit.

Each earlier-edition theorem works for any specification that entails
the identified necessary condition. The proofs make no claim that the
single condition suffices for that edition.

### Text conversion

[BasicText](../FP/IEEE/Software/BasicText.lean) supplies the basic NaN names.
The text laws in `Binary2019` include both the basic and payload-bearing APIs.

Both grammars consume one ASCII token. A leading sign is optional. A
significand needs at least one digit, with at most one point. Decimal
exponents are optional. Hexadecimal input uses a binary exponent written
in decimal. Neither parser imposes a digit cap. The extreme-exponent paths
use the magnitude of the entire coefficient to decide when overflow or
deep underflow is certain. Resource costs still depend on input length.

Decimal precision counts significant digits. A request of zero selects one
significant digit. Nine digits for binary32 or seventeen for binary64
suffice for a finite word round trip under the nearest-mode hypotheses.
The two local inexact flags may still be set.

Output exponents are unbounded. Requested precision can produce a value
above the largest finite word. Formatting raises inexact for a changed
finite value, and any binary overflow on reading that text belongs to
the parser. Hex precision counts fractional digits after a binary leading
one for nonzero inputs, with a leading two allowed on carry. All digits
are retained by default. Signed zero keeps its sign.

Use `formatDecimalBasic` and `formatHexBasic` for signed `nan` and `snan`
without a suffix. Parsing assigns zero payload. Use `formatDecimal` and
`formatHex` for the optional decimal payload suffix, which preserves
the payload on reading. Both styles keep the sign, emit signaling text
without raising invalid, and quiet signaling input with invalid on reading.

### Arithmetic and format conversion

[ArithmeticAudit](../FP/Adapters/ArithmeticAudit.lean) proves that a result
satisfies the real-valued contract exactly when it equals the executable
result, including every word bit and every local flag. The destination
requires `Interchange.Valid`. Source formats are independent, covering
all eight binary operation tuples, sixteen FMA tuples and four source
and destination pairs for square root and conversion. The mode is arbitrary.

For addition and subtraction the effective right sign is changed only
for subtraction after NaN selection. Like-signed zero summands keep that
sign. Other exact cancellations produce −0 only under toward-negative.
FMA uses the product sign for a zero product and rounds the exact sum
once. A nonzero rational rounded to zero keeps its mathematical sign.
Products and quotients use sign XOR. Infinity divided by zero produces
signed infinity with clear flags. Only finite nonzero divided by zero
raises the pole exception. Square root keeps both zero signs and rejects
negative nonzero numeric inputs. Its finite contract uses the real root.

Signaling NaNs have priority over quiet ones, with operand order breaking
ties. The binding raises invalid for zero times infinity even with a quiet
NaN addend, a choice allowed by §7.2(c). Arithmetic preserves the selected
NaN sign. The high-bit payload mapping preserves a narrow payload through a
widening and narrowing round trip. It departs from the §6.2.3 recommendation
to retain a fitting payload as the same integer. For example, payload 1
widens to 2^29 in binary64. Same-format conversion preserves all words
except signaling NaNs, which it quiets while raising invalid.

### Neighbor binding

`nextUp` selects the upward step and `nextDown` selects the downward
step. Both take and return the same word format. Their internal directed
rounding probes are independent of the caller's mode. The delivered
flags exclude all probe exceptions. Only a signaling NaN raises invalid,
and the NaN result is quiet with the original sign and payload.

The finite specifications give the least greater or greatest lesser
representable value, with an infinity result when no such value exists.
From infinity, an outward step stays there and an inward step returns
the signed finite extreme. Both zero encodings step to the same least
nonzero magnitude in the chosen direction. The reverse steps from
the negative and positive least subnormals return precisely −0 and +0,
respectively, by [the word-level proofs](../FP/IEEE/Software/NeighborSigns.lean).

### Total order

[`totalOrder I x y`](../FP/IEEE/Software/TotalOrder.lean) is a non-strict
Boolean predicate on words of the same format. Negative words precede
positive words. The nonnegative half uses increasing stored exponent and
fraction. The negative half reverses both. The finite theorem proves
agreement with exact rational order except that −0 strictly precedes +0.
Negative NaNs precede negative infinity. Positive NaNs follow positive
infinity. The positive NaN order uses signaling before quiet, then
increasing payload. The negative order reverses both choices.

`totalOrderMag` compares the results of clearing the signs. Opposite signs
can therefore tie, even for NaNs. Both predicates leave signaling NaNs
unchanged and have no exception effects. For unordered numerical comparisons
use the separate predicate family below.

### Comparison names

Use `Software.Predicate.test predicate mode I J` for named predicates
or `Software.compare I J mode relation` for custom truth tables.
Choose `.quiet` for the `compareQuiet` prefix and `.signaling` for
`compareSignaling`. The latter raises invalid on any NaN. The former
raises invalid on a signaling NaN. The suffix determines the truth table
independently of that choice.

| Suffix | `Relation` | Prefixes required by §5.6.1 |
| --- | --- | --- |
| Equal | `eq` | Both |
| NotEqual | `ne` | Both |
| Greater | `gt` | Both |
| GreaterEqual | `ge` | Both |
| Less | `lt` | Both |
| LessEqual | `le` | Both |
| NotGreater | `unorderedLessEqual` | Both |
| LessUnordered | `unorderedLess` | Both |
| NotLess | `unorderedGreaterEqual` | Both |
| GreaterUnordered | `unorderedGreater` | Both |
| Ordered | `ordered` | Quiet |
| Unordered | `isUnordered` | Quiet |

`Predicate.table` checks each mapping against all four comparison outcomes.
`Predicate.result` checks each flag. The two extra signaling orderedness
tests are available as extensions.
See `Software/Boundaries.lean` for examples.

## Cross-cutting requirements

[ExceptionAudit](../FP/IEEE/Software/ExceptionAudit.lean) packages the
operation contracts in `Software.Audit.both`. Project `.1` for binary32
or `.2` for binary64. For example, `.numeric.quotient` accepts independent
source formats and raw words. Its `localResult` specifies the destination
and the five new flags. Its `execution` gives the returned word, unchanged
mode and each final flag for arbitrary incoming state. The same `raised`
law applies to any successfully parsed word. `Env.run_quiet` preserves the
environment for bare queries and total ordering.

`Spec.RoundingFlags.tiny_events` characterizes the underflow flag as
tininess after precision rounding together with inexactness.
An exact subnormal raises no rounding flags. Multiplying binary32 words
`0x00800000` and `0x3f7fffff` in nearest-even reaches the smallest
normal with underflow and inexact. The result rounded at binary32 precision
with unrestricted exponent is still tiny. Checking the stored exponent
alone misses this case.

| Sections | Evidence | Contract scope |
| --- | --- | --- |
| 6.1–6.3 | `ArithmeticAudit`, `Software.Audit.both`, `propagateNaN_selected`, `convertNaN_spec` | The operation contracts cover special delivery. The payload recommendation and FP policy differ as described below. |
| 7.1–7.3 | `Audit.Delivery`, `Env.groups`, `Env.isolated`, `Env.run_pair` | Local invalid and pole cases remain observable even with pre-existing sticky bits. Explicit flag management is separate. |
| 7.4–7.6 | `Spec.RoundingFlags.overflow_events`, `tiny_events`, `exact_clear`, `Spec.Rounding`, `Audit.arithmetic` | Includes saturation, after-rounding tininess and the distinct exact-reporting integer operations. |
| 10.1–10.4 | [Evaluation](../FP/Adapters/Evaluation.lean), `reuse`, `call_result`, `step`, `sticky` | Explicit boundaries and per-operation rounding. No implicit widening or optimizer. |
| 11 | `Evaluation.replay`, `sum_unique`, `dot_unique` | Uniqueness applies to the fixed software binding. A language-wide reproducibility facility is outside scope. |

FP chooses signaling operands before quiet ones, left to right, and
quietens the selected NaN. Cross-format conversion aligns high payload bits.
For example, widening payload 1 from binary32 to binary64 produces 2²⁹.
The narrow–wide–narrow round trip therefore preserves the original payload
even though the intermediate payload integer changes. Record this distinction
against the §6.2.3 recommendation to retain a representable payload.

Decimal encodings and decimal-only operations (§§3.5, 5.2, 5.3.2, 5.5.2,
5.7.3 and 6.2.2) do not apply to these binary formats. Decimal text does.
No extended precision (§3.7), alternate handlers (§8), or general suite of
recommended operations (§9) is claimed. Any selected optional operation
needs its own specification. The target excludes host hardware, compiler
transformations and a language-wide reproducibility guarantee.

### Evaluation and reproducibility

`FP.Adapters.Evaluation` takes typed `Interchange.Word` operands. All
destinations are explicit. `binary` rounds once into its chosen destination.
Binding it to `cast` performs a separate format conversion on the delivered
word. `store` is an exact copy, even for signaling NaNs. In `call`, the
argument, body and return execute in that order and each next stage sees
the stored result. Using a wider precursor changes the computation. No
preferred-width rule or implicit contraction selects a different expression.

`block env none` uses the current mode. `block env (some m)` supplies a
constant override. Both return the outer mode and accumulate flags.
The default is nearest-even with clear flags. This environment is an
explicit value. No ambient state is shared between threads.

Replaying a fixed relation determines the word and local flags. The same
initial state also determines the final flags. This guarantee fixes input
bits, site formats, rounding modes, operation order and FP's NaN choices.
[Kernel examples](../FP/Adapters/EvaluationTests.lean) show different
words and inexact flags after contraction or reassociation. In particular,
adding two half-ulps separately to 1 gives 1 in binary32 nearest-even.
Adding them together first gives the successor of 1. These guarantees
do not extend to compiled expressions, another supplier's NaN choices
or a language processor's reproducibility diagnostics.

Direct calls with explicit modes return local flags. Use `Result.bind` or
`Env.run` to accumulate them across sites.

The [SoftFloat comparison](../tests/softfloat/README.md) checks an independent
implementation on a fixed corpus. Its policy comparisons and execution
counts are separate from the universal proofs. Independent
review of the clause mapping remains necessary for external assurance.

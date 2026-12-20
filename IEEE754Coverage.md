# IEEE 754-2019 binary32/binary64 coverage

The [binding audit](docs/Binding.md) maps the written clauses to FP's
explicit binary32 and binary64 software environment. After `import FP`,
`FP.Adapters.Binding.conformance` supplies the scoped record. Its
`operations.single` and `operations.double` fields contain the two basic
formats and their software contracts, with no operator-refinement premise.
The kernel checks these propositions. Correspondence with the English
standard still needs independent expert review.

## Target and fixed choices

- Binary32 and binary64, default exception handling, explicit evaluation order.
- Proof-first executable integer/rational reference algorithms; no host arithmetic
  or external testing oracle in proofs.
- Five rounding modes; nearest-even by default. Tininess after rounding, uniformly.
- Word decoding and re-encoding retain signed zeros, infinities, signaling and
  quiet NaNs, and every payload bit. Arithmetic can quiet a signaling NaN.
- Arithmetic NaN selection: first signaling operand, otherwise first quiet operand;
  preserve selected sign/payload and quiet it. Default NaN: positive, quiet, payload zero.
- Precision conversion aligns high payload bits. Narrowing can discard low
  bits. Widening followed by narrowing preserves the original payload.
  Invalid integer conversion
  clamps to destination bounds, NaN maps to zero, and invalid is set.
- FMA's zero-times-infinity case raises invalid even with a quiet-NaN third operand.
- `Int32` is the associated `logB`/`scaleB` integer format. Exceptional integer
  `logB` returns `Int32.min` and raises invalid.
- Decimal arithmetic formats, optional Clause 9 operations, alternate/trapping
  handlers, compiler correctness, and hardware conformance are outside this target.
  Decimal and hexadecimal **text conversion are inside** the target.

The governing text is [IEEE 754-2019](https://dms-discourse-static.s3.dualstack.us-east-1.amazonaws.com/original/3X/b/7/b7b9c1edaf4019395d2b8315620948e240bf3f8f.pdf).
The English-to-formal specification correspondence requires review, separately
from checking proofs of the formal statements. The [working group's revision
notes](https://grouper.ieee.org/groups/msc/ANSI_IEEE-Std-754-2019/background/) help
distinguish required operations from recommendations.

## Implemented foundations and operation families

Names below are relative to `FP.IEEE` except names beginning with `FP.Native`.
All public additions are reachable from `import FP`.

| Area | Implementation and checked results | Scope or supporting proof |
| --- | --- | --- |
| §3 binary encoding | `Interchange.Fields.pack/unpack`; `pack_unpack`, `unpack_pack`; total `Interchange.Datum` | None for lossless field representation |
| §3 full datum encoding | `Datum.encode_decode`, `decode_encode`, `encode_injective`; constrained constructors for all classes | None for representation round trips |
| Existing finite decoder | Executable `Datum.toRat?`; `toRat?_cast`, `toRat?_decode` | None for finite projection compatibility |
| §4 integer rounding | `Software.roundInt` implements all five modes; directed extremality, nearest-point/error, midpoint parity/away rules | `Binding.RoundingLaws` and `Audit.both` |
| Binary grid selection | `Software.quantumExponent`, `quantum`, `log_abs_cast`, `quantum_cast` | Integrated into all-mode rational rounding and whole-set selection |
| Existing RNE rounding | `scaledRound_even_cast`, `roundNearest?_cast`, `roundNearest?_representable` | Finite projection retained; total refinement below |
| Exact finite encoder | `encodeFinite?_sound`, `findCoefficient_complete`, `encodeFinite_spec`; bounded exponent search and integer normalization | Optional performance optimization |
| Total RNE rounding | `Software.roundNearest`, `roundNearest_spec`: actual result words, signs, signed overflow infinities and all five flags against `Spec.NearestRounding` | `Binding.RoundingLaws` and `Audit.both` |
| RNE range events and projection | `precisionRound_cast`, `tinyAfter_spec`, `roundNearest_projection`; after-precision tininess, exact tiny results unflagged, compatibility with finite rounder | Integrated into total scheduled reductions |
| All-mode real refinement | `roundInt_cast`, `scaledRound_cast`, `precisionRoundWithMode_cast`, `Spec.isFiniteRound_iff` | `Binding.RoundingLaws` and `Audit.both` |
| §§5.4.1–2 arithmetic and binary precision conversion | [ArithmeticAudit](FP/Adapters/ArithmeticAudit.lean) proves word and flag uniqueness for all input classes, signs, modes and source tuples. See the [payload policy](docs/Binding.md#arithmetic-and-format-conversion). | `Binding.ArithmeticLaws` and `Audit.both` |
| All-mode range events and flags | `overflowWithMode_spec`, `tinyWithMode_spec`, `roundingFlags_spec`; unbounded-exponent precision rounding; range flags imply inexact | `Binding.RoundingLaws` and `Audit.both` |
| All-mode overflow delivery | `overflowResult_spec`; mode/sign-dependent infinity or maxFinite, with exactly overflow and inexact | `Binding.RoundingLaws` and `Audit.both` |
| All-mode finite representability | `scaledRound_representable`; absence of unbounded-exponent overflow implies representability, including carry | None for this encoding precondition |
| Total all-mode word rounding | `roundWithMode`, `roundWithMode_spec` against independent `Spec.Rounding`; words, signed zeros, all flags, every rational input | `Binding.RoundingLaws` and `Audit.both` |
| Real overflow and ties | `Spec.noOverflowWithMode_iff`, `Spec.overflowWithMode_nearestEven_iff`, `Spec.nearestRounding_iff_rounding` cover all real inputs. `Spec.isFiniteRound_iff`, `roundWithMode_finite_iff` and `roundSqrt_finite_iff` connect finite results to whole-set selection, including parity at ties and directed extrema. | `Binding.RoundingLaws` and `Audit.both` |
| Nearest-even endpoint equivalence | `roundWithMode_even_eq`: full result equality (bits and all flags), no range assumption; `_projection`, `_cast` give the original finite models | `Binding.RoundingLaws` and `Audit.both` |
| Nearest-even numerical transfer | `roundWithMode_even_mixed_error` with `u*abs(x) + minSubnormal/2`; `_relativeError` under the original `Safe` condition | Integrated for nearest-even reductions |
| All-mode numerical results | `scaledRound_exact`, directed lattice extremality, `roundWithMode_projection`, `roundWithMode_mixed_error` with `2*u*abs(x) + minSubnormal` | Whole reduction bounds for additional modes |
| Total same-format arithmetic | `Software.add`, `sub`, `mul`, `binary_spec`, `add_spec`, `sub_spec`, `mul_spec` against independent `Spec.Arithmetic`; all modes, every operand encoding, result bits and flags | `Binding.ArithmeticLaws` and `Audit.both` |
| Arithmetic special results | NaN selection preserves original operand payload/sign; invalid infinities and zero-times-infinity; signed-zero rules; `nanResult_spec`, `invalidResult_spec` | `Binding.ArithmeticLaws` and `Audit.both` |
| Arithmetic finite refinement | `binary_finite`, `binary_even_projection`, `binary_even_cast`; exact operation then one rounding, including overflow in the projection | Integrated for nearest-even reductions |
| Arithmetic numerical transfer | `binary_even_mixed_error`, `binary_mixed_error` on decoded result words, assuming finite inputs and no overflow | Whole reduction bounds for additional modes |
| Total binary format conversion | `convert`, `convert_spec`, `convert_finite`, `convert_even_projection`; all fp32/fp64 source/destination pairs and modes; special values, signs, result bits and flags | `Binding.ConversionLaws` and `Audit.both` |
| Exact finite widening | `convert32To64_exact`: every finite fp32 encoding widens exactly in every mode without flags; representable-set embedding | None for finite fp32-to-fp64 value/flag exactness |
| Cross-format NaN payloads | `convertNaN_spec`, `alignedPayload_roundtrip`, `convertNaN_payload_roundtrip`; high-bit alignment, quieting, source sign, lossless widen/narrow payload round trips | `Binding.ConversionLaws` and `Audit.both` |
| Mixed source/destination arithmetic | `mixedAdd`, `mixedSub`, `mixedMul`, `mixedBinary_spec`; independent source and destination formats, all modes, special results and flags | `Binding.ArithmeticLaws` and `Audit.both` |
| Mixed arithmetic numerical transfer | `mixedBinary_finite` proves exact source operation then one destination rounding; `_even_projection`, `_even_mixed_error`, `_mixed_error`; same-format finite compatibility | Further reduction bounds and schedules |
| Total division | `div`, `mixedDiv`, `div_spec`, `mixedDiv_spec` against independent `Spec.Division`; all source/destination formats, modes, operand classes, result bits and flags | `Binding.ArithmeticLaws` and `Audit.both` |
| Division exception predicates | `mixedDiv_divideByZero_iff`: finite nonzero / zero only; `mixedDiv_invalid_iff`: signaling NaNs, zero/zero, infinity/infinity | Integrated into total division |
| Division numerical transfer | `mixedDiv_finite`: exact rational quotient then one destination rounding; `_even_projection`, `_even_cast`, mixed bounds; `_even_backward` gives a numerator perturbation under `Safe` | Further algorithm-level composition; qualifications retained |
| Total fused multiply-add | `fma`, `mixedFma`, `fma_spec`, `mixedFma_spec` against independent `Spec.Fma`; exact product-plus-sum and one rounding, all classes/modes/formats/flags; explicit zero-times-infinity with NaN policy | `Binding.ArithmeticLaws` and `Audit.both` |
| FMA numerical transfer | `mixedFma_finite`, `_even_cast`, `_mixed_error`, `_even_mixed_error`, `_even_backward`; multiplicand/addend perturbation bounded by destination unit roundoff under `Safe` | Algorithm-level composition; qualifications retained |
| Arbitrary-real rounding foundations | `Spec.roundInteger_nearest_error`, `roundWithMode_representable`, `roundWithMode_mixed_error`; representability from the unbounded-exponent overflow predicate | Available for irrational operations |
| Exact square-root algorithm | `sqrtRoundInt_spec`, `log_sqrt`, `sqrtScaled_cast`, `sqrtPrecision_cast`; integer square root and squared midpoint tests equal real sqrt rounding | No approximate sqrt or native oracle |
| Total square root | `sqrt`, `mixedSqrt`, `roundSqrt_spec`, `sqrt_spec`, `mixedSqrt_spec` against independent `Spec.Sqrt`; signed zeros, negative inputs, NaNs/infinities, every mode and all flags | `Binding.ArithmeticLaws` and `Audit.both` |
| Square-root numerical transfer | `mixedSqrt_zero`, `mixedSqrt_positive`, `_mixed_error`, `_even_mixed_error`, `_even_relativeError`, `_even_backward`; radicand perturbation at most `2*u+u²` | Positive finite inputs and stated range qualifications; zero has exact theorem |
| Directed global extremality | `Spec.roundWithMode_up_le`, `roundWithMode_le_down`; optimality against the whole finite value set | Used for intervals and adjacent values |
| §5.3.1 integral rounding | `roundToIntegral_spec`, `roundToIntegralExact_spec`, `roundToIntegralExact_value`, `roundToIntegral_run` and `roundToIntegralExact_run` provide the five named operations, exact reporting, sign, flags and environment laws. | `Binding.AuxiliaryLaws` and `Audit.both` |
| §5.3.1 adjacent values | `nextUp`, `nextDown`, `_finite_spec` for adjacency or infinity, `next_nan`, `next_infinity`, `next_flags`. `next_from_zero` covers both zero inputs and `next_minSubnormal` proves the exact signed zero word when stepping back. | `Binding.AuxiliaryLaws` and `Audit.both` |
| §5.3.1 remainder | `Spec.nearestEvenQuotient_roundEven`, `Spec.remainder_representable`, `remainder_spec`, `remainder_flags` prove exact residuals including tiny results, signed zero, NaNs, infinities and zero divisors. | `Binding.AuxiliaryLaws` and `Audit.both` |
| Certified finite intervals | `enclose_sound`, `enclose_tight`, `intervalAdd_sound`, `intervalMul_sound`; actual outward-rounded endpoint words and endpoint-operation flags | Extended-real endpoints and further interval operations; existing algorithm range certificates retained |
| §5.3.3 power-of-two scaling | `scaleBBounded_eq_scaleB`, `scaleBInt32_spec`, `scaleBInt32_extremes` agree with exact rational scaling for all words and modes. Extreme factors take bounded overflow and underflow paths. | `Binding.AuxiliaryLaws` and `Audit.both` |
| §5.3.3 exponent | `logBInt_spec` and `logBFloat_spec` cover normal and subnormal binades, zero, infinity and NaNs. `logBFormat_int32_range` and `logBInt_sentinel_outside` establish the associated integer range. | `Binding.AuxiliaryLaws` and `Audit.both` |
| §5.4.1 integer input | `fromBits_iff` covers all signed and unsigned widths. `fromInteger_exact`, `fromInteger_inexact`, `fromInteger_overflow` and `fromBits_exact` characterize exact delivery and width cutoffs. | `Binding.ConversionLaws` and `Audit.both` |
| §5.8 integer output | `toBits_iff` and `toBitsExact_iff` cover both integer kinds, all widths and five modes. `Spec.ToInteger.invalid_excludes_inexact` and `unsigned_roundsToZero` give priority and zero-edge laws. | `Binding.ConversionLaws` and `Audit.both` |
| Exactness certificates and normalization | `roundWithMode_exact`, `exactScale?_sound`, `finiteExponent?_bounds`, `normalized?_spec`, `normalizeWord?_sound` | Normalization success is checked for a given input. |
| FMA product-residual schedule | `twoProduct_spec` against independent `Spec.TwoProduct`; multiplication, quiet negation, FMA, and sticky flags | Total software schedule checked; native refinement optional |
| Exact FMA product residual | `certifiedTwoProduct?_sound`, `_complete`, `_of_range`, `_success_iff_representable`; `TwoProductRange` derives exactness from finite inputs/product and decoded exponents | Static exponent condition is sufficient, not necessary; residual underflow can prevent exactness |
| Bounded FMA product residual | `twoProduct_bounded_of_finite`, `productResidual_isFinite`; finite product implies finite residual and decomposition defect at most `minSubnormal/2` | Requires finite operands/high product; normal high product alone does not ensure exactness |
| Classical TwoSum execution | `twoSum`, `twoSum_spec`, `twoSum_flags`; independent six-operation IEEE schedule and exact sticky flag union | Schedule proof is total; numerical exactness has the qualifications below |
| General TwoSum exact decomposition | `twoSum_exact_of_finite_stages`, `_of_finite`, `_of_range`: actual high/low words decode to the rounded sum and exact residual; no reconstruction assumptions | Inputs, initial sum, and bvirt must be finite; initial-sum finiteness alone is false, with fp32/fp64 counterexamples |
| Exact cancellation | `Format.sterbenz`, `_abs`; `Software.sub_sterbenz`, `_abs`: every mode, clear flags, zeros/subnormals included | Finite decoded operands satisfying factor-of-two conditions |
| Representable add/sub roundoff | `Format.roundFinite_add_residual_representable`, `_sub_residual_representable`; word-level `add_residual_representable`, `sub_residual_representable` | Word results must be finite; existence of a residual does not establish algorithmic reconstruction |
| TwoSum reconstruction and flags | `Format.twoSum_avirt_representable`, `twoSum_bround_representable`; word-level `_reconstruction_values_of_finite_stages`, `_reconstruction_flags_of_finite_stages`, `_flags_of_finite_stages` | Remaining four stages are exact and finite; only sum/bvirt contribute flags |
| TwoSum certificate completeness | `certifiedTwoSum?_of_finite_stages`, `_success_iff_finite_stages`, `_of_range`; previous sufficient-condition interfaces retained | Success is equivalent to finite inputs/sum/bvirt; executable checks unchanged |
| Total compensated summation | `compensatedSum_spec` against independent `Spec.CompensatedSumEvaluation`; online high/low correction schedule and all flags | Not a general correct-rounding or exact-sum claim |
| Certified compensated error bounds | `compensatedSum?_sound`, `_execution`, `compensatedSum_error_of_certificate`; actual result/flag equality, executable absolute radius and residual-mass bounds through underflow | Existing certificate API retained; success follows from finite execution below |
| Compensated certificate completeness | `compensatedSum?_success_iff_finite`, `_complete`; corresponding step/pass equivalences | Finite inputs, high/bvirt, correction and final additions; reconstruction checks are derived |
| Input-only compensated bounds | `compensatedSum_mixed_of_finite`, `_gamma_of_finite`, `_mixed_of_decoded`, `_gamma_of_decoded`; residual mass bounded by `g*A+ε*G`, yielding second-order `g²*A` and explicit underflow terms | Actual total nearest-even result; gamma form additionally needs `n*u<1` |
| Compensated operation-range conditions | `CompensatedSumRange.toFinite`, `compensatedSum?_complete_of_range`, `_mixed_of_range`, `_gamma_of_range` | Exact real inputs to high/bvirt/correction/final operations lie below the overflow threshold; no normal-range restriction |
| Compensated enclosures and exactness | `compensatedEnclosure?_sound`, `_exists_of_finite`, `compensatedSum_error_radius_of_finite`, `compensatedSum_exact_of_zero_bound`; rational enclosure and zero-radius exactness | Further interval consumers |
| Traditional compensation analysis | `FP.compensation_second_order`, `_gamma`, `compensation_relative_bound`; `CompensationInput` adds input-mass bounds, closed gamma form and `ε=0` specialization | IEEE instantiation derives operation errors from rounding; final rounding included |
| Total online Dot2 | `compensatedDot`, `compensatedDotList`, `_spec`, `_flags_iff`; independent zero-started indexed schedule and all ten arithmetic events per pair | Same format and nearest-even; no unconditional exactness or correct-rounding claim |
| Dot2 certificate completeness | `compensatedDot?_execution`, `_success_iff_finite`, `_complete`; `CompensatedDotRange.toFinite` and `_complete_of_range` | Requires finite products, high/bvirt, combined residuals, corrections and final addition; product residuals may be inexact |
| Dot2 input-only accuracy | `compensatedDot_mixed_of_finite`, `_gamma_of_finite`, real-decoding and operation-range variants; second-order `growth(u,2*n)²*A` with explicit absolute underflow terms | Gamma bound requires `2*n*u<1`; input-interval discharge is checked below |
| Dot2 sharper and backward bounds | `compensatedDot?_sound` retains measured defect mass; `_exact_products_bound` derives zero defects; `_mixed_backward` gives componentwise perturbations plus an absolute residual | Pure `FP.dot_compensation_relative_bound` specializes to `ε=0`; general IEEE claims retain underflow |
| Dot2 enclosures and exactness | `compensatedDot_error_radius_of_finite`, `compensatedDotEnclosure?_sound`, `_exists_of_finite`, `_exact_of_zero_bound`; paired-list bounds and exactness interface | Further interval consumers and mixed-precision schedules |
| Automatic compensated range proofs | `Range.checkCompensatedSum`, `checkCompensatedDot`, `checkCompensatedDotList`; word-level soundness derives operation ranges, finite execution, and result containment for every covered finite input | Same format, nearest-even; sufficient checking with conservative rejection; no cross-input correlation tracking |
| Uniform compensated accuracy certificates | `AccuracyCertificate`, `sumAccuracyBound_sound`, `dotAccuracyBound_sound`; rational bounds across whole domains, exact-expression intervals, real-decoding and paired-list interfaces | Underflow terms retained; no length smallness requirement for default bounds; empty inputs have zero error |
| Range-to-analysis composition | `_mixed_of_range_certificate`, `_gamma_of_range_certificate`, Dot2 `_mixed_backward_of_range_certificate`; measured-certificate completion and enclosure corollaries | Gamma variants retain their size conditions; native refinement and mixed-precision compensated schedules remain separate |
| §5.5.1 quiet sign operations | `Software.copy`, `copySign`, `negate`, `abs`; whole-field preservation, involution/idempotence, no flags | Optional native bit-level refinement modulo native NaN canonicalization |
| §5.7 classification | `Software.classify`, `isFinite`, `isNaN`, `isSignaling`, `isInfinite`, `isZero`, `isNormal`, `isSubnormal`, `isSignMinus`, `isCanonical`, `radix`; `isFinite_spec` | Optional native refinement; version queries below are separate |
| §5.7.2 and §5.10 [total order](docs/Binding.md#total-order) | `totalOrder` is total, transitive and antisymmetric on words. Finite agreement, signed zeros, infinities, NaN kind and payload ordering, and `totalOrderMag` ties after sign clearing are checked in `Software/TotalOrder.lean`. | `Binding.OrderingLaws` and `Audit.both` |
| §5.6.1 and §5.11 comparisons | `orderedValue`, `compareDatum`, `Relation`, `Software.compare`; unordered characterization, finite ordering, signed-zero equality, invalid-only flag policy | `Binding.OrderingLaws` and `Audit.both` |
| §6 NaN construction | `quietFraction`, `makeQuietNaN`, `defaultNaN`; quietness, nonzero fraction, payload preservation, idempotence | FP selects signaling inputs first and aligns high payload bits on conversion. |
| §6 NaN propagation | `selectNaN`, `propagateNaN`; quiet result, selected sign/payload, signaling-input invalid | FP selects signaling inputs first and aligns high payload bits on conversion. |
| §4/§5.7.4 environment | `Env.setMode`, raise/lower/test/save/restore; `Flags.test_iff`, mask behavior | `Binding.ExecutionLaws` and `Audit.both` |
| §7 sticky flags | `Result.bind`, `Env.run`; associativity, sticky monotonicity, `Env.run_bind` | `Binding.ExecutionLaws` and `Audit.both` |
| Native add/multiply (optional) | Existing `float{32,}_{add,mul}_equiv` | Total special/overflow result-bit refinement |
| Native subtraction (optional) | `FP.Native.float_sub_equiv`, `float32_sub_equiv`; full unpacked `sub_unpacked_eq_add_neg` | Packed refinement still assumes finite operands and nonoverflow |
| Native inexact rounding (optional) | `FP.Native.roundWithAccuracy_value_of_represents`, `roundWithAccuracy_canonical_of_represents` | Callers must establish positive mantissa, `Represents`, and exponent precondition; zero initial mantissa needs separate handling |
| Native division residual (optional) | `FP.Native.quotient_represents` | `divCore` scale/exponent/range obligations and full operator/packing proof |
| Native sqrt residual (optional) | `FP.Native.sqrt_residual_represents` | `sqrtCore` scale/exponent/range obligations and full operator/packing proof |
| Executable reductions | `sumTree?_cast`, `sequentialSum?_cast`, `pairwiseSum?_cast`, `dot?_cast`; includes overflow propagation | Finite interface retained; total scheduled interface below |
| Raw input reductions | `wordSumTree?_cast`, `wordDot?_cast` from actual input encodings, assuming finite used inputs | Finite interface retained; total scheduled interface below |
| Complementary numerical proofs | Rational and raw-word certificate theorems give a finite result, enclosure, and mixed bounds; rational dot/sum pure backward theorems retain stronger range hypotheses | Additional rounding modes; nearest-even total integration is checked below |
| Total scheduled reductions | `sumTree`, `sequentialSum`, `pairwiseSum`, `dot`; `sumTree_spec`, `dot_spec` against independent arithmetic evaluation relations; all modes and operand classes | Mixed formats and numerical bounds for additional modes; not the optional Clause 9 reduction APIs |
| Exact sticky-flag accounting | `sumTree_flags_iff`, `dot_flags_iff`; a flag is set iff an executed operation raised it; explicit event lists | Further evaluation bindings |
| Total finite-result compatibility | `sumTree_projection_of_some`, `dot_projection_of_some`; success of the old finite evaluator implies the same decoded total result | No unconditional claim equating old `none` with total exceptional behavior |
| Total numerical bounds | Sum/tree/sequential/pairwise and dot `_mixed_of_certificate`; dot gamma variant; pure `sequentialSum_backward`, `pairwiseSum_backward`, `dot_backward` on result words | Nearest-even only; original range/size qualifications retained |
| Existing numerical analysis | Traditional, IEEE finite, native dot/sum, mixed errors, range certificates retained | Integrated for nearest-even total scheduled reductions |

## Reading the conformance record

The [record and proofs](FP/Adapters/Version.lean) use the namespace
`FP.Adapters.Binding`. The [local result and environment contracts](FP/IEEE/Software/ExceptionAudit.lean)
use `FP.IEEE.Software.Audit`. In the table above, `Binding` and `Audit`
abbreviate those namespaces. Native bridges and numerical-analysis
results are separate extensions with the assumptions shown.

| Clauses | Record fields and scope |
| --- | --- |
| §§3–4 | `operations.single`, `double`, `rounding` and `execution` give both layouts, initialization, round trips, whole-set rounding and mode selection. |
| §§5–7 | Each format's `operations.numeric`, `text` and `special` fields supply contracts for all inputs. The shared `arithmetic`, `conversion`, `auxiliary` and `ordering` fields add determinacy, endpoint laws and policy checks. |
| §§5.4, 5.12 | `operations.text` covers [decimal and hexadecimal](docs/Binding.md#text-conversion) recovery, rejection, precision and basic NaN text. Payload-bearing text is also available. Finite decimal recovery needs at least 9 or 17 digits and a nearest mode on each leg. Exact hex output supports every mode. |
| §5.7.1 | The [edition answers](docs/Binding.md#edition-queries) are false for 1985 and 2008 and true for this scoped 2019 formalization. The earlier editions have distinct failed requirements. |
| §§7, 10–11 | `operations.execution` gives flag management, fixed-order evaluation and replay. Changing contraction, evaluation order or format changes the proof obligation. |

## Validation

`lake build FP FP.Verification fp` checks the public import, proofs,
kernel boundary tests and axiom guards. See [VersionTests](FP/Adapters/VersionTests.lean)
and [ExceptionAuditTests](FP/IEEE/Software/ExceptionAuditTests.lean).
The downstream consumer uses the public package. The [portable proof](examples/adapters/portable/rich/README.md)
uses two independent suppliers with different mode and payload capabilities.
FP's conformance record applies only to FP.

The [pinned SoftFloat 3e comparison](tests/softfloat/README.md) uses the
8086-SSE specialization, all five modes and tininess after rounding.
All 170,540 local flag masks matched. Of those cases, 163,340 also had
identical result words. The comparator checked each of the 3,260 NaN and
3,940 invalid-integer differences against both specified policies. There
were no unexplained differences. This finite comparison excludes text,
heterogeneous single-rounding arithmetic, other widths, some predicates
and auxiliary operations, and sticky state composition. The linked report
lists all 29 variants per format and the corpus hash.

import FP.Adapters.Evaluation
import FP.IEEE.Software.ExceptionAudit
import FP.IEEE.Software.TotalOrder
import FP.IEEE.Spec.RoundingCharacterization
import FP.IEEE.Spec.RoundingOverflow
import FP.IEEE.Software.RoundingCharacterization
import FP.IEEE.Software.Widening
import FP.IEEE.Software.BasicText

/-! Edition queries for FP's explicit binary32/binary64 software environment.
The scope and mapping to the standards are in docs/Binding.md. -/
namespace FP.Adapters.Binding
open FP.IEEE Interchange Software

/-- Homogeneous two-word primitives returning a floating-point word.
Mixed dispatch at three identical formats has the same arithmetic. -/
inductive BinaryPrimitive where
  | add | sub | mul | div | remainder | copySign

def BinaryPrimitive.run (p : BinaryPrimitive) (m : RoundingMode) :
    fp32.Word → fp32.Word → Result fp32.Word :=
  match p with
  | .add => Software.add fp32 m
  | .sub => Software.sub fp32 m
  | .mul => Software.mul fp32 m
  | .div => Software.div fp32 m
  | .remainder => Software.remainder fp32
  | .copySign => Software.copySign fp32

/-- 1985 §§5.6 and 6.2 require invalid for signaling input to binary-to-decimal
conversion. FP emits an explicit signaling token without signaling invalid. -/
def SignalingOutput : Prop :=
  ∀ w : fp32.Word, isSignaling fp32 w = true →
    (formatDecimalBasic32 .nearestEven 9 w).flags .invalid = true

theorem signalingCounterexample : ¬SignalingOutput := by
  intro h
  exact (by decide +kernel :
    (formatDecimalBasic32 .nearestEven 9 0x7f800001).flags .invalid ≠ true)
      (h 0x7f800001 (by decide +kernel))

/-- Even the positive unequal case of minNum (2008 §5.3.1) needs a
primitive. Composite programs are outside this operation inventory. -/
def HasMinimum : Prop :=
  ∃ p : BinaryPrimitive, ∀ m x y a b, (Datum.decode fp32 x).toRat? = some a →
    (Datum.decode fp32 y).toRat? = some b → 0 < b → b < a → (p.run m x y).value = y

theorem minimumCounterexample : ¬HasMinimum := by
  rintro ⟨p,h⟩
  have bad : (p.run .nearestEven 0x40400000 0x40000000).value ≠ 0x40000000 := by
    cases p <;> decide +kernel
  apply bad
  apply h _ _ _ 3 2 <;> decide +kernel

/- Reuse the complete statements, including implicit arguments and hypotheses.
Each field below is the proposition proved by its namesake. -/
structure RoundingLaws : Prop where
  isFiniteRound_iff : type_of% (@Spec.isFiniteRound_iff)
  finite_iff_of_noOverflow : type_of% (@Spec.Rounding.finite_iff_of_noOverflow)
  noOverflowWithMode_iff : type_of% (@Spec.noOverflowWithMode_iff)
  overflowWithMode_nearestEven_iff : type_of% (@Spec.overflowWithMode_nearestEven_iff)
  nearestRounding_iff_rounding : type_of% (@Spec.nearestRounding_iff_rounding)
  rounding_unique : type_of% (@rounding_unique)
  exact_zero : type_of% (@exact_zero)
  overflow_events : type_of% (@Spec.RoundingFlags.overflow_events)
  tiny_events : type_of% (@Spec.RoundingFlags.tiny_events)
  exact_clear : type_of% (@Spec.RoundingFlags.exact_clear)
  roundWithMode_finite_iff : type_of% (@roundWithMode_finite_iff)
  roundSqrt_finite_iff : type_of% (@roundSqrt_finite_iff)

theorem roundingLaws : RoundingLaws :=
  ⟨@Spec.isFiniteRound_iff,
   @Spec.Rounding.finite_iff_of_noOverflow,
   @Spec.noOverflowWithMode_iff,
   @Spec.overflowWithMode_nearestEven_iff,
   @Spec.nearestRounding_iff_rounding,
   @rounding_unique,
   @exact_zero,
   @Spec.RoundingFlags.overflow_events,
   @Spec.RoundingFlags.tiny_events,
   @Spec.RoundingFlags.exact_clear,
   @roundWithMode_finite_iff,
   @roundSqrt_finite_iff⟩

structure ArithmeticLaws : Prop where
  mixed_iff : type_of% (@ArithmeticAudit.mixed_iff)
  division_iff : type_of% (@ArithmeticAudit.division_iff)
  fma_iff : type_of% (@ArithmeticAudit.fma_iff)
  sqrt_iff : type_of% (@ArithmeticAudit.sqrt_iff)
  conversion_iff : type_of% (@ArithmeticAudit.conversion_iff)
  binary_zero : type_of% (@ArithmeticAudit.binary_zero)
  fused_zero : type_of% (@ArithmeticAudit.fused_zero)
  fused_invalid : type_of% (@ArithmeticAudit.fused_invalid)
  mixed_nan_source : type_of% (@ArithmeticAudit.mixed_nan_source)
  fused_nan_source : type_of% (@ArithmeticAudit.fused_nan_source)
  binary_iff : type_of% (@ArithmeticAudit.binary_iff)
  mixedDiv_invalid_iff : type_of% (@mixedDiv_invalid_iff)
  mixedDiv_divideByZero_iff : type_of% (@mixedDiv_divideByZero_iff)
  mixedSqrt_zero : type_of% (@mixedSqrt_zero)
  mixedFma_finite : type_of% (@mixedFma_finite)

theorem arithmeticLaws : ArithmeticLaws :=
  ⟨@ArithmeticAudit.mixed_iff,
   @ArithmeticAudit.division_iff,
   @ArithmeticAudit.fma_iff,
   @ArithmeticAudit.sqrt_iff,
   @ArithmeticAudit.conversion_iff,
   @ArithmeticAudit.binary_zero,
   @ArithmeticAudit.fused_zero,
   @ArithmeticAudit.fused_invalid,
   @ArithmeticAudit.mixed_nan_source,
   @ArithmeticAudit.fused_nan_source,
   @ArithmeticAudit.binary_iff,
   @mixedDiv_invalid_iff,
   @mixedDiv_divideByZero_iff,
   @mixedSqrt_zero,
   @mixedFma_finite⟩

structure OrderingLaws : Prop where
  table : type_of% (@Predicate.table)
  compareDatum_unordered : type_of% (@compareDatum_unordered)
  compareDatum_finite : type_of% (@compareDatum_finite)
  compareDatum_zeros : type_of% (@compareDatum_zeros)
  compare_infinity_finite : type_of% (@compare_infinity_finite)
  compare_infinities : type_of% (@compare_infinities)
  totalOrder_total : type_of% (@totalOrder_total)
  totalOrder_trans : type_of% (@totalOrder_trans)
  totalOrder_antisymm : type_of% (@totalOrder_antisymm)
  totalOrder_opposite_signs : type_of% (@totalOrder_opposite_signs)
  totalOrder_nan : type_of% (@totalOrder_nan)
  totalOrder_nan_number : type_of% (@totalOrder_nan_number)
  totalOrder_infinity_finite : type_of% (@totalOrder_infinity_finite)
  totalOrder_finite : type_of% (@totalOrder_finite)
  totalOrder_zeros : type_of% (@totalOrder_zeros)
  totalOrderMag_abs : type_of% (@totalOrderMag_abs)
  totalOrderMag_tie : type_of% (@totalOrderMag_tie)

theorem orderingLaws : OrderingLaws :=
  ⟨@Predicate.table,
   @compareDatum_unordered,
   @compareDatum_finite,
   @compareDatum_zeros,
   @compare_infinity_finite,
   @compare_infinities,
   @totalOrder_total,
   @totalOrder_trans,
   @totalOrder_antisymm,
   @totalOrder_opposite_signs,
   @totalOrder_nan,
   @totalOrder_nan_number,
   @totalOrder_infinity_finite,
   @totalOrder_finite,
   @totalOrder_zeros,
   @totalOrderMag_abs,
   @totalOrderMag_tie⟩

structure TextLaws : Prop where
  parse_formatDecimal32 : type_of% (@parse_formatDecimal32)
  parse_formatDecimal64 : type_of% (@parse_formatDecimal64)
  parse_formatDecimal_infinity : type_of% (@parse_formatDecimal_infinity)
  parse_formatDecimal_quietNaN : type_of% (@parse_formatDecimal_quietNaN)
  parse_formatDecimal_signalingNaN : type_of% (@parse_formatDecimal_signalingNaN)
  formatHex_roundtrip : type_of% (@formatHex_roundtrip)
  formatHex_special_convert : type_of% (@formatHex_special_convert)
  parseDecimal_none_iff : type_of% (@parseDecimal_none_iff)
  parseHex_none_iff : type_of% (@parseHex_none_iff)
  roundSignificantDecimal_optimal : type_of% (@roundSignificantDecimal_optimal)
  roundSignificantDecimal_midpoint : type_of% (@roundSignificantDecimal_midpoint)
  formatHex_exact : type_of% (@formatHex_exact)
  formatDecimalBasic_nan : type_of% (@formatDecimalBasic_nan)
  formatHexBasic_nan : type_of% (@formatHexBasic_nan)
  formatDecimalBasic_of_not_nan : type_of% (@formatDecimalBasic_of_not_nan)
  formatHexBasic_of_not_nan : type_of% (@formatHexBasic_of_not_nan)
  parse_formatDecimalBasic_nan : type_of% (@parse_formatDecimalBasic_nan)
  parse_formatHexBasic_nan : type_of% (@parse_formatHexBasic_nan)
  basicNaN_word_spec : type_of% (@basicNaN_word_spec)

theorem textLaws : TextLaws :=
  ⟨@parse_formatDecimal32,
   @parse_formatDecimal64,
   @parse_formatDecimal_infinity,
   @parse_formatDecimal_quietNaN,
   @parse_formatDecimal_signalingNaN,
   @formatHex_roundtrip,
   @formatHex_special_convert,
   @parseDecimal_none_iff,
   @parseHex_none_iff,
   @roundSignificantDecimal_optimal,
   @roundSignificantDecimal_midpoint,
   @formatHex_exact,
   @formatDecimalBasic_nan,
   @formatHexBasic_nan,
   @formatDecimalBasic_of_not_nan,
   @formatHexBasic_of_not_nan,
   @parse_formatDecimalBasic_nan,
   @parse_formatHexBasic_nan,
   @basicNaN_word_spec⟩

structure ExecutionLaws : Prop where
  groups : type_of% (@Env.groups)
  run_indicator : type_of% (@Env.run_indicator)
  run_pair : type_of% (@Env.run_pair)
  default_mode : type_of% (@Evaluation.default_mode)
  block_spec : type_of% (@Evaluation.block_spec)
  dynamic : type_of% (@Evaluation.dynamic)
  step : type_of% (@Evaluation.step)
  reuse : type_of% (@Evaluation.reuse)
  call_result : type_of% (@Evaluation.call_result)
  sticky : type_of% (@Evaluation.sticky)
  replay : type_of% (@Evaluation.replay)
  sum_unique : type_of% (@Evaluation.sum_unique)
  dot_unique : type_of% (@Evaluation.dot_unique)

theorem executionLaws : ExecutionLaws :=
  ⟨@Env.groups,
   @Env.run_indicator,
   @Env.run_pair,
   @Evaluation.default_mode,
   @Evaluation.block_spec,
   @Evaluation.dynamic,
   @Evaluation.step,
   @Evaluation.reuse,
   @Evaluation.call_result,
   @Evaluation.sticky,
   @Evaluation.replay,
   @Evaluation.sum_unique,
   @Evaluation.dot_unique⟩

structure ConversionLaws : Prop where
  bounds : type_of% (@IntegerKind.bounds)
  endpoints : type_of% (@IntegerKind.endpoints)
  value_ofInt : type_of% (@IntegerKind.value_ofInt)
  fromBits_iff : type_of% (@fromBits_iff)
  fromBits_exact : type_of% (@fromBits_exact)
  fromInteger_overflow : type_of% (@fromInteger_overflow)
  fromInteger_no_underflow : type_of% (@fromInteger_no_underflow)
  toBits_iff : type_of% (@toBits_iff)
  toBitsExact_iff : type_of% (@toBitsExact_iff)
  unique : type_of% (@Spec.ToInteger.unique)
  convert_self : type_of% (@ArithmeticAudit.convert_self)
  convert32To64_exact : type_of% (@convert32To64_exact)
  convertNaN_payload_roundtrip : type_of% (@convertNaN_payload_roundtrip)

theorem conversionLaws : ConversionLaws :=
  ⟨@IntegerKind.bounds,
   @IntegerKind.endpoints,
   @IntegerKind.value_ofInt,
   @fromBits_iff,
   @fromBits_exact,
   @fromInteger_overflow,
   @fromInteger_no_underflow,
   @toBits_iff,
   @toBitsExact_iff,
   @Spec.ToInteger.unique,
   @ArithmeticAudit.convert_self,
   @convert32To64_exact,
   @convertNaN_payload_roundtrip⟩

structure AuxiliaryLaws : Prop where
  roundToIntegral_zero_word : type_of% (@roundToIntegral_zero_word)
  roundToIntegral_nan_word : type_of% (@roundToIntegral_nan_word)
  nearestEvenQuotient_roundEven : type_of% (@Spec.nearestEvenQuotient_roundEven)
  remainder_representable : type_of% (@Spec.remainder_representable)
  remainder_flags : type_of% (@remainder_flags)
  scaleBBounded_eq_scaleB : type_of% (@scaleBBounded_eq_scaleB)
  scaleBInt32_extremes : type_of% (@scaleBInt32_extremes)
  logBFormat_int32_range : type_of% (@logBFormat_int32_range)
  logBInt_sentinel_outside : type_of% (@logBInt_sentinel_outside)
  next_minSubnormal : type_of% (@next_minSubnormal)

theorem auxiliaryLaws : AuxiliaryLaws :=
  ⟨@roundToIntegral_zero_word,
   @roundToIntegral_nan_word,
   @Spec.nearestEvenQuotient_roundEven,
   @Spec.remainder_representable,
   @remainder_flags,
   @scaleBBounded_eq_scaleB,
   @scaleBInt32_extremes,
   @logBFormat_int32_range,
   @logBInt_sentinel_outside,
   @next_minSubnormal⟩

/-- The parameters are part of the contract, including the exponent range
of normal numbers. All encodings, including subnormals, are available. -/
structure Basic (I : Interchange) [I.Valid] [I.IntegralRange]
    (width precision exponentBits : ℕ) (bias emin emax : ℤ) : Prop where
  layout : I.width = width ∧ I.format.precision = precision ∧
    I.exponentBits = exponentBits ∧ I.bias = bias ∧ I.format.emin = emin ∧ I.format.emax = emax
  pack : type_of% (Fields.pack_unpack I)
  unpack : ∀ f : Fields I, Fields.unpack I f.pack = f
  encode : ∀ w, (Datum.decode I w).encode = w
  decode : ∀ d : Datum I, Datum.decode I d.encode = d
  project : type_of% (Datum.toRat?_decode I)
  initialWord : Datum.decode I 0 = .zero false
  classes : type_of% (classification I)
  predicates : type_of% (queries I)
  upward : type_of% (nextUp_finite_spec I)
  downward : type_of% (nextDown_finite_spec I)
  operations : Audit.DefaultHandling I

/-- The independently stated operational requirements, before asking the
environment about its own edition. -/
structure Binary2019 : Prop where
  single : Basic fp32 32 24 8 127 (-126) 127
  double : Basic fp64 64 53 11 1023 (-1022) 1023
  rounding : RoundingLaws
  arithmetic : ArithmeticLaws
  conversion : ConversionLaws
  auxiliary : AuxiliaryLaws
  ordering : OrderingLaws
  text : TextLaws
  execution : ExecutionLaws

theorem binary2019 : Binary2019 where
  single := ⟨by decide +kernel, Fields.pack_unpack fp32, Fields.unpack_pack,
    Datum.encode_decode fp32, Datum.decode_encode, Datum.toRat?_decode fp32,
    by rfl, classification fp32, queries fp32, nextUp_finite_spec fp32,
    nextDown_finite_spec fp32, Audit.both.1⟩
  double := ⟨by decide +kernel, Fields.pack_unpack fp64, Fields.unpack_pack,
    Datum.encode_decode fp64, Datum.decode_encode, Datum.toRat?_decode fp64,
    by rfl, classification fp64, queries fp64, nextUp_finite_spec fp64,
    nextDown_finite_spec fp64, Audit.both.2⟩
  rounding := roundingLaws
  arithmetic := arithmeticLaws
  conversion := conversionLaws
  auxiliary := auxiliaryLaws
  ordering := orderingLaws
  text := textLaws
  execution := executionLaws

/-- Edition queries are pure, nullary and independent of the calling mode.
Each negative answer uses a failed mandatory obligation. -/
def is754version1985 : Bool := @decide SignalingOutput (.isFalse signalingCounterexample)
def is754version2008 : Bool := @decide HasMinimum (.isFalse minimumCounterexample)
def is754version2019 : Bool := @decide Binary2019 (.isTrue binary2019)

/-- Refutation works for any complete specification requiring the clause.
No sufficiency assumption about the individual clause is needed. -/
theorem version1985_iff {edition : Prop} (required : edition → SignalingOutput) :
    is754version1985 = true ↔ edition :=
  ⟨fun h => (nomatch h), fun h => (signalingCounterexample (required h)).elim⟩

theorem version2008_iff {edition : Prop} (required : edition → HasMinimum) :
    is754version2008 = true ↔ edition :=
  ⟨fun h => (nomatch h), fun h => (minimumCounterexample (required h)).elim⟩

theorem version2019_iff : is754version2019 = true ↔ Binary2019 :=
  ⟨fun _ => binary2019, fun _ => rfl⟩


theorem quiet (env : Env) :
    env.run (fun _ => Result.pure is754version1985) = (false, env) ∧
    env.run (fun _ => Result.pure is754version2008) = (false, env) ∧
    env.run (fun _ => Result.pure is754version2019) = (true, env) :=
  ⟨env.run_quiet false, env.run_quiet false, env.run_quiet true⟩

/-- The scoped software contract including the edition observations.
The operational proof does not use an answer to an edition query. -/
structure Conformance : Prop where
  operations : Binary2019
  incompatible1985 : ¬SignalingOutput
  incompatible2008 : ¬HasMinimum
  edition1985 : ∀ {P : Prop}, (P → SignalingOutput) → (is754version1985 = true ↔ P)
  edition2008 : ∀ {P : Prop}, (P → HasMinimum) → (is754version2008 = true ↔ P)
  edition2019 : is754version2019 = true ↔ Binary2019
  observations : ∀ env : Env,
    env.run (fun _ => Result.pure is754version1985) = (false, env) ∧
    env.run (fun _ => Result.pure is754version2008) = (false, env) ∧
    env.run (fun _ => Result.pure is754version2019) = (true, env)

theorem conformance : Conformance :=
  ⟨binary2019, signalingCounterexample, minimumCounterexample, @version1985_iff,
   @version2008_iff, version2019_iff, quiet⟩

end FP.Adapters.Binding

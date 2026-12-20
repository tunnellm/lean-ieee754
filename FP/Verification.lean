import FP.Adapters.SelectedEnclosureTests
import NumericalAdapters.EnclosureTests
import FP.Adapters.SelectedSafetyTests
import NumericalAdapters.SafetyTests
import FP.Adapters.SelectedEquivalenceTests
import NumericalAdapters.EquivalenceTests
import FP.Adapters.SelectedHornerTests
import FP.Adapters.SelectedMixedTests
import FP.Adapters.SelectedDotTests
import FP.Adapters.SelectedSumTests
import FP.Adapters.IEEEFaithfulTests
import NumericalAdapters.FaithfulTests
import FP.Adapters.ArithmeticTests
import FP.Adapters.SelectedDivisionTests
import FP.Adapters.SelectedCastTests
import FP.Adapters.SelectedBinaryTests
import FP.Adapters.SelectedFMATests
import FP.Adapters.RichIEEETests
import FP.Adapters.ReportedIEEETests
import FP.Adapters.ArithmeticAuditTests
import FP.Adapters.ModeProfileTests
import NumericalAdapters.RichProvidersTests
import NumericalAdapters.TrajectoryTests
import NumericalAdapters.RichTests
import NumericalAdapters.ModeSelectionTests
import NumericalAdapters.ObservationTests
import NumericalAdapters.ObservationLawsTests
import NumericalAdapters.FlagLawsTests
import NumericalAdapters.ReportedOpTests
import NumericalAdapters.ReportedHornerTests
import NumericalAdapters.ReportedMixedTests
import NumericalAdapters.ReportedSumTests
import NumericalAdapters.ReportedDotTests
import NumericalAdapters.ReportedTriangularTests
import NumericalAdapters.ReportedScheduleTests
import FP.Adapters.EventLogTests
import NumericalAdapters.StickyTests
import NumericalAdapters.FusedRangeTests
import NumericalAdapters.PostprocessTests
import NumericalAdapters.ZeroOutputTests
import FP.Adapters.ZeroOutputTests
import NumericalAdapters.FusedHornerTests
import NumericalAdapters.TridiagonalTests
import NumericalAdapters.TreeDotTests
import NumericalAdapters.MixedSumTests
import NumericalAdapters.BlockDotTests
import NumericalAdapters.ConditionedSystemsTests
import NumericalAdapters.CGSTests
import NumericalAdapters.CircuitTests
import NumericalAdapters.ReplayTests
import NumericalAdapters.FirstStopTests
import NumericalAdapters.SelectionTests
import NumericalAdapters.StateErrorTests
import NumericalAdapters.InstantiationTests
import NumericalAdapters.FPBindingTests
import NumericalAdapters.VectorDomainTests
import NumericalAdapters.VectorKernelTests
import NumericalAdapters.DependentScheduleTests
import NumericalAdapters.StateUpdateTests
import NumericalAdapters.SiteCompositionTests
import NumericalAdapters.CorrelatedTests
import NumericalAdapters.TransportTests
import NumericalAdapters.ProviderTests
import NumericalAdapters.FPBackendTests
import NumericalAdapters.RangeInvariantTests
import NumericalAdapters.HeterogeneousTests
import NumericalAdapters.HornerTests
import NumericalAdapters.ProfileStrengtheningTests
import NumericalAdapters.FoldScheduleTests
import NumericalAdapters.ExpressionTests
import NumericalAdapters.ProfileTests
import FP.Adapters.IEEECorrelatedTests
import FP.Adapters.IEEECorrelated
import FP.Adapters.IEEESquareRootTests
import FP.Adapters.IEEESquareRoot
import FP.Adapters.IEEEDivisionTests
import FP.Adapters.IEEEDivision
import FP.Adapters.IEEEMultiplicationTests
import FP.Adapters.IEEEMultiplication
import FP.Adapters.IEEESubtractionTests
import FP.Adapters.IEEESubtraction
import FP.Adapters.IEEEAdditionTests
import FP.Adapters.IEEEAddition
import FP.Adapters.IEEEModesTests
import FP.Adapters.IEEEModes
import FP.Adapters.IEEENearestTests
import FP.Adapters.IEEENearest
import FP.Adapters.IEEECompletionTests
import FP.Adapters.ElementaryTests
import FP.Adapters.StatisticsTests
import FP.Adapters.FirstOrderTests
import FP.Adapters.CompensatedTests
import FP.Adapters.BudgetTests
import FP.Adapters.ReductionTests
import FP.Adapters.ProfileKernelTests
import FP.Adapters.LowerRangeTests
import FP.Adapters.NormalityTests
import FP.Adapters.RangeTests
import FP.Adapters.ScheduleTests
import FP.Adapters.OutcomeTests
import FP.Adapters.DecisionTests
import FP.Adapters.CastTests
import FP.Adapters.FusedTests
import FP.Adapters.ExactOperationTests
import FP.Adapters.InputPerturbationTests
import FP.Adapters.CorrelatedTests
import FP.Adapters.ComputedErrorTests
import FP.Adapters.SquareRootTests
import FP.Adapters.DivisionTests
import FP.Adapters.MultiplicationTests
import FP.Adapters.SubtractionTests
import FP.Adapters.AdditionTests
import FP.Adapters.ModeTests
import FP.Adapters.NearestTests
import FP.Adapters.HornerIEEETests
import FP.Range.HornerDomainTests
import FP.Adapters.HornerTests
import FP.Adapters.RepresentationTests
import FP.Adapters.AccumulationTests
import FP.Adapters.CompletionTests
import FP.Adapters.IEEEParameterTests
import FP.Adapters.ParameterTests
import FP.Adapters.ProfileTests
import FP.Range.AffineRelativeTests
import FP.Range.AffineTests
import FP.Adapters.FoldTests
import FP.Adapters.IEEETests
import FP.Adapters.ScalarTests
import FP.IEEE.Boundaries
import FP.Native.InnerProduct
import FP.MixedBoundaries
import FP.IEEE.Software.Boundaries
import FP.IEEE.Software.ReductionTests
import FP.IEEE.Software.NearestTests
import FP.IEEE.Software.RoundingModesTests
import FP.IEEE.Software.RemainderTests
import FP.IEEE.Software.IntegralRoundingTests
import FP.IEEE.Software.FromIntegerTests
import FP.IEEE.Software.DecimalParsingTests
import FP.IEEE.Software.HexParsingTests
import FP.IEEE.Software.DecimalFormattingTests
import FP.IEEE.Software.HexFormattingTests
import FP.IEEE.Software.PredicatesTests
import FP.IEEE.FlagGroupsTests
import FP.IEEE.Software.ExceptionAuditTests
import FP.Adapters.EvaluationTests
import FP.Adapters.VersionTests
import FP.IEEE.Software.BasicTextTests
import FP.IEEE.Software.ToIntegerTests
import FP.IEEE.Software.ExponentTests
import FP.IEEE.Software.RoundingCharacterizationTests
import FP.IEEE.Software.NearestEquivalence
import FP.IEEE.Software.ArithmeticTests
import FP.IEEE.Software.TotalReductionTests
import FP.IEEE.Software.ConversionTests
import FP.IEEE.Software.DivisionTests
import FP.IEEE.Software.FMATests
import FP.IEEE.Software.SqrtTests
import FP.IEEE.Software.NumericalToolsTests
import FP.IEEE.Software.TotalOrderTests
import FP.IEEE.Software.CompensatedTests
import FP.IEEE.Software.CancellationTests
import FP.IEEE.Software.TwoSumExactTests
import FP.IEEE.Software.CompensatedInputTests
import FP.IEEE.Software.ProductBoundsTests
import FP.IEEE.Software.CompensatedDotTests
import FP.IEEE.Software.CompensatedRangeTests

/-! These guards fail the build if the principal results acquire extra axioms. -/

/-- info: 'FP.traditional_innerProduct_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.traditional_innerProduct_backward

/-- info: 'FP.IEEE.fp32_bits_innerProduct_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.fp32_bits_innerProduct_backward

/-- info: 'FP.IEEE.fp64_bits_innerProduct_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.fp64_bits_innerProduct_backward

/-- info: 'FP.IEEE.Format.roundFinite_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.roundFinite_representable

/-- info: 'FP.IEEE.Format.roundFinite_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.roundFinite_nearest

/-- info: 'FP.IEEE.Format.underflow_not_backwardStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.underflow_not_backwardStable

/-- info: 'FP.Native.float_add_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float_add_equiv

/-- info: 'FP.Native.float_mul_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float_mul_equiv

/-- info: 'FP.Native.float32_add_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float32_add_equiv

/-- info: 'FP.Native.float32_mul_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float32_mul_equiv

/-- info: 'FP.Native.floatDot_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.floatDot_equiv

/-- info: 'FP.Native.float32Dot_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float32Dot_equiv

/-- info: 'FP.Native.float_innerProduct_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float_innerProduct_backward

/-- info: 'FP.Native.float32_innerProduct_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float32_innerProduct_backward

/-- info: 'FP.mixedError_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.mixedError_decomposition

/-- info: 'FP.recurrence_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.recurrence_bound

/-- info: 'FP.ReductionTree.mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.ReductionTree.mixed_error

/-- info: 'FP.sequentialSum_backward_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.sequentialSum_backward_gamma

/-- info: 'FP.pairwiseSum_backward_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.pairwiseSum_backward_gamma

/-- info: 'FP.roundedDot_mixed_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.roundedDot_mixed_backward

/-- info: 'FP.Range.checkSum_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.checkSum_sound

/-- info: 'FP.Range.checkDot_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.checkDot_sound

/-- info: 'FP.IEEE.Format.dot?_mixed_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.dot?_mixed_backward

/-- info: 'FP.Native.floatSequentialSum_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.floatSequentialSum_mixed_of_certificate

/-- info: 'FP.Native.floatPairwiseSum_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.floatPairwiseSum_mixed_of_certificate

/-- info: 'FP.Native.float32SequentialSum_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float32SequentialSum_mixed_of_certificate

/-- info: 'FP.Native.float32PairwiseSum_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float32PairwiseSum_mixed_of_certificate

/-- info: 'FP.Native.floatDot_mixed_gamma_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.floatDot_mixed_gamma_of_certificate

/-- info: 'FP.Native.float32Dot_mixed_gamma_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float32Dot_mixed_gamma_of_certificate

/-- info: 'FP.Examples.float_underflow_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Examples.float_underflow_mixed

/-- info: 'FP.Examples.float32_underflow_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Examples.float32_underflow_mixed

/-- info: 'FP.IEEE.Interchange.Datum.encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Interchange.Datum.encode_decode

/-- info: 'FP.IEEE.Interchange.Datum.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Interchange.Datum.decode_encode

/-- info: 'FP.IEEE.Interchange.Datum.toRat?_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Interchange.Datum.toRat?_decode

/-- info: 'FP.IEEE.Software.roundInt_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundInt_nearest

/-- info: 'FP.IEEE.Software.roundInt_even_midpoint_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundInt_even_midpoint_even

/-- info: 'FP.IEEE.Software.roundInt_away_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundInt_away_midpoint

/-- info: 'FP.IEEE.Software.roundNearest?_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundNearest?_cast

/-- info: 'FP.IEEE.Software.sign_operations_preserve_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sign_operations_preserve_fraction

/-- info: 'FP.IEEE.Software.compareDatum_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compareDatum_finite

/-- info: 'FP.IEEE.Software.compareDatum_unordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compareDatum_unordered

/-- info: 'FP.IEEE.Software.propagateNaN_selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.propagateNaN_selected

/-- info: 'FP.IEEE.Env.run_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Env.run_bind

/-- info: 'FP.Native.float_sub_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float_sub_equiv

/-- info: 'FP.Native.float32_sub_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.float32_sub_equiv

/-- info: 'FP.Native.roundWithAccuracy_value_of_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.roundWithAccuracy_value_of_represents

/-- info: 'FP.Native.roundWithAccuracy_canonical_of_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.roundWithAccuracy_canonical_of_represents

/-- info: 'FP.Native.quotient_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.quotient_represents

/-- info: 'FP.Native.sqrt_residual_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Native.sqrt_residual_represents

/-- info: 'FP.IEEE.Software.sumTree?_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sumTree?_cast

/-- info: 'FP.IEEE.Software.dot?_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.dot?_cast

/-- info: 'FP.IEEE.Software.sumTree?_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sumTree?_mixed_of_certificate

/-- info: 'FP.IEEE.Software.dot?_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.dot?_mixed_of_certificate

/-- info: 'FP.IEEE.Software.wordSumTree?_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordSumTree?_cast

/-- info: 'FP.IEEE.Software.wordDot?_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordDot?_cast

/-- info: 'FP.IEEE.Software.wordSumTree?_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordSumTree?_mixed_of_certificate

/-- info: 'FP.IEEE.Software.wordDot?_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordDot?_mixed_of_certificate

/-- info: 'FP.IEEE.Software.sequentialSum?_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sequentialSum?_backward

/-- info: 'FP.IEEE.Software.pairwiseSum?_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.pairwiseSum?_backward

/-- info: 'FP.IEEE.Software.dot?_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.dot?_backward

/-- info: 'FP.IEEE.Software.encodeFinite?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.encodeFinite?_sound

/-- info: 'FP.IEEE.Software.findCoefficient_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.findCoefficient_complete

/-- info: 'FP.IEEE.Software.encodeFinite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.encodeFinite_spec

/-- info: 'FP.IEEE.Software.precisionRound_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.precisionRound_cast

/-- info: 'FP.IEEE.Software.roundNearest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundNearest_spec

/-- info: 'FP.IEEE.Software.roundNearest_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundNearest_projection

/-- info: 'FP.IEEE.Software.roundInt_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundInt_cast

/-- info: 'FP.IEEE.Software.scaledRound_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.scaledRound_cast

/-- info: 'FP.IEEE.Software.scaledRound_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.scaledRound_exact

/-- info: 'FP.IEEE.Software.scaledRound_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.scaledRound_mixed_error

/-- info: 'FP.IEEE.Software.roundingFlags_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundingFlags_spec

/-- info: 'FP.IEEE.Software.overflowResult_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.overflowResult_spec

/-- info: 'FP.IEEE.Software.scaledRound_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.scaledRound_representable

/-- info: 'FP.IEEE.Software.roundWithMode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundWithMode_spec

/-- info: 'FP.IEEE.Software.roundWithMode_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundWithMode_projection

/-- info: 'FP.IEEE.Software.roundWithMode_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundWithMode_mixed_error

/-- info: 'FP.IEEE.Software.overflowWithMode_even_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.overflowWithMode_even_iff

/-- info: 'FP.IEEE.Software.roundWithMode_even_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundWithMode_even_eq

/-- info: 'FP.IEEE.Software.overflow_even_real_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.overflow_even_real_iff

/-- info: 'FP.IEEE.Software.roundWithMode_even_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundWithMode_even_projection

/-- info: 'FP.IEEE.Software.roundWithMode_even_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundWithMode_even_cast

/-- info: 'FP.IEEE.Software.roundWithMode_even_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundWithMode_even_mixed_error

/-- info: 'FP.IEEE.Software.roundWithMode_even_relativeError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundWithMode_even_relativeError

/-- info: 'FP.IEEE.Software.binary_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.binary_spec

/-- info: 'FP.IEEE.Software.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.add_spec

/-- info: 'FP.IEEE.Software.sub_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sub_spec

/-- info: 'FP.IEEE.Software.mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mul_spec

/-- info: 'FP.IEEE.Software.binary_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.binary_finite

/-- info: 'FP.IEEE.Software.binary_even_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.binary_even_projection

/-- info: 'FP.IEEE.Software.binary_even_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.binary_even_cast

/-- info: 'FP.IEEE.Software.binary_even_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.binary_even_mixed_error

/-- info: 'FP.IEEE.Software.binary_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.binary_mixed_error

/-- info: 'FP.IEEE.Software.sumTree_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sumTree_spec

/-- info: 'FP.IEEE.Software.dot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.dot_spec

/-- info: 'FP.IEEE.Software.sumTree_flags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sumTree_flags_iff

/-- info: 'FP.IEEE.Software.dot_flags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.dot_flags_iff

/-- info: 'FP.IEEE.Software.sumTree_projection_of_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sumTree_projection_of_some

/-- info: 'FP.IEEE.Software.dot_projection_of_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.dot_projection_of_some

/-- info: 'FP.IEEE.Software.sumTree_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sumTree_mixed_of_certificate

/-- info: 'FP.IEEE.Software.sequentialSum_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sequentialSum_mixed_of_certificate

/-- info: 'FP.IEEE.Software.pairwiseSum_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.pairwiseSum_mixed_of_certificate

/-- info: 'FP.IEEE.Software.dot_mixed_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.dot_mixed_of_certificate

/-- info: 'FP.IEEE.Software.dot_mixed_gamma_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.dot_mixed_gamma_of_certificate

/-- info: 'FP.IEEE.Software.dot_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.dot_backward

/-- info: 'FP.IEEE.Software.sequentialSum_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sequentialSum_backward

/-- info: 'FP.IEEE.Software.pairwiseSum_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.pairwiseSum_backward

/-- info: 'FP.IEEE.Software.convertNaN_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.convertNaN_spec

/-- info: 'FP.IEEE.Software.convert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.convert_spec

/-- info: 'FP.IEEE.Software.convert_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.convert_finite

/-- info: 'FP.IEEE.Software.convert_even_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.convert_even_projection

/-- info: 'FP.IEEE.Software.alignedPayload_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.alignedPayload_roundtrip

/-- info: 'FP.IEEE.Software.convertNaN_payload_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.convertNaN_payload_roundtrip

/-- info: 'FP.IEEE.Software.convert32To64_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.convert32To64_exact

/-- info: 'FP.IEEE.Software.mixedBinary_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedBinary_spec

/-- info: 'FP.IEEE.Software.mixedAdd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedAdd_spec

/-- info: 'FP.IEEE.Software.mixedSub_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedSub_spec

/-- info: 'FP.IEEE.Software.mixedMul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedMul_spec

/-- info: 'FP.IEEE.Software.mixedBinary_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedBinary_finite

/-- info: 'FP.IEEE.Software.mixedBinary_even_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedBinary_even_projection

/-- info: 'FP.IEEE.Software.mixedBinary_even_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedBinary_even_mixed_error

/-- info: 'FP.IEEE.Software.mixedBinary_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedBinary_mixed_error

/-- info: 'FP.IEEE.Software.mixedBinary_same_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedBinary_same_finite

/-- info: 'FP.IEEE.Software.mixedDiv_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedDiv_spec

/-- info: 'FP.IEEE.Software.div_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.div_spec

/-- info: 'FP.IEEE.Software.mixedDiv_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedDiv_finite

/-- info: 'FP.IEEE.Software.mixedDiv_even_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedDiv_even_projection

/-- info: 'FP.IEEE.Software.mixedDiv_even_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedDiv_even_cast

/-- info: 'FP.IEEE.Software.mixedDiv_even_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedDiv_even_mixed_error

/-- info: 'FP.IEEE.Software.mixedDiv_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedDiv_mixed_error

/-- info: 'FP.IEEE.Software.mixedDiv_divideByZero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedDiv_divideByZero_iff

/-- info: 'FP.IEEE.Software.mixedDiv_invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedDiv_invalid_iff

/-- info: 'FP.IEEE.Software.mixedDiv_even_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedDiv_even_backward

/-- info: 'FP.IEEE.Spec.roundInteger_nearest_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.roundInteger_nearest_error

/-- info: 'FP.IEEE.Spec.roundWithMode_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.roundWithMode_representable

/-- info: 'FP.IEEE.Spec.roundWithMode_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.roundWithMode_mixed_error

/-- info: 'FP.IEEE.Software.fma_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.fma_spec

/-- info: 'FP.IEEE.Software.mixedFma_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedFma_spec

/-- info: 'FP.IEEE.Software.mixedFma_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedFma_finite

/-- info: 'FP.IEEE.Software.mixedFma_even_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedFma_even_cast

/-- info: 'FP.IEEE.Software.mixedFma_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedFma_mixed_error

/-- info: 'FP.IEEE.Software.mixedFma_even_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedFma_even_mixed_error

/-- info: 'FP.IEEE.Software.mixedFma_even_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedFma_even_backward

/-- info: 'FP.IEEE.Software.sqrtRoundInt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sqrtRoundInt_spec

/-- info: 'FP.IEEE.Software.log_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.log_sqrt

/-- info: 'FP.IEEE.Software.sqrtScaled_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sqrtScaled_cast

/-- info: 'FP.IEEE.Software.sqrtPrecision_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sqrtPrecision_cast

/-- info: 'FP.IEEE.Software.roundSqrt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundSqrt_spec

/-- info: 'FP.IEEE.Software.sqrt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sqrt_spec

/-- info: 'FP.IEEE.Software.mixedSqrt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedSqrt_spec

/-- info: 'FP.IEEE.Software.mixedSqrt_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedSqrt_positive

/-- info: 'FP.IEEE.Software.mixedSqrt_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedSqrt_mixed_error

/-- info: 'FP.IEEE.Software.mixedSqrt_even_mixed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedSqrt_even_mixed_error

/-- info: 'FP.IEEE.Software.mixedSqrt_even_relativeError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedSqrt_even_relativeError

/-- info: 'FP.IEEE.Software.mixedSqrt_even_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedSqrt_even_backward

/-- info: 'FP.IEEE.Spec.roundWithMode_up_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.roundWithMode_up_le

/-- info: 'FP.IEEE.Spec.roundWithMode_le_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Spec.roundWithMode_le_down

/-- info: 'FP.IEEE.Software.noOverflow_of_abs_le_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.noOverflow_of_abs_le_max

/-- info: 'FP.IEEE.Software.roundWithMode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundWithMode_exact

/-- info: 'FP.IEEE.Software.roundWithMode_exact_of_no_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.roundWithMode_exact_of_no_flags

/-- info: 'FP.IEEE.Software.representable_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.representable_gap

/-- info: 'FP.IEEE.Software.mixedScaleB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedScaleB_spec

/-- info: 'FP.IEEE.Software.mixedScaleB_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.mixedScaleB_exact

/-- info: 'FP.IEEE.Software.exactScale?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.exactScale?_sound

/-- info: 'FP.IEEE.Software.finiteExponent?_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.finiteExponent?_bounds

/-- info: 'FP.IEEE.Software.normalized?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.normalized?_spec

/-- info: 'FP.IEEE.Software.normalizeWord?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.normalizeWord?_sound

/-- info: 'FP.IEEE.Software.enclose_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.enclose_sound

/-- info: 'FP.IEEE.Software.enclose_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.enclose_tight

/-- info: 'FP.IEEE.Software.intervalAdd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.intervalAdd_sound

/-- info: 'FP.IEEE.Software.intervalMul_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.intervalMul_sound

/-- info: 'FP.IEEE.Software.next_from_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.next_from_zero

/-- info: 'FP.IEEE.Software.next_zero_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.next_zero_input

/-- info: 'FP.IEEE.Software.next_zero_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.next_zero_word

/-- info: 'FP.IEEE.Software.next_minSubnormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.IEEE.Software.next_minSubnormal

/-- info: 'FP.IEEE.Software.nextUp_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.nextUp_adjacent

/-- info: 'FP.IEEE.Software.nextDown_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.nextDown_adjacent

/-- info: 'FP.IEEE.Software.nextUp_finite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.nextUp_finite_spec

/-- info: 'FP.IEEE.Software.nextDown_finite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.nextDown_finite_spec

/-- info: 'FP.IEEE.Software.next_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.next_flags

/-- info: 'FP.IEEE.Software.next_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.next_nan

/-- info: 'FP.IEEE.Software.next_infinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.next_infinity

/-- info: 'FP.IEEE.Software.certifiedTwoProduct?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoProduct?_sound

/-- info: 'FP.IEEE.Software.certifiedTwoProduct?_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoProduct?_complete

/-- info: 'FP.compensation_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.compensation_step

/-- info: 'FP.compensation_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.compensation_finish

/-- info: 'FP.compensation_second_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.compensation_second_order

/-- info: 'FP.compensation_second_order_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.compensation_second_order_gamma

/-- info: 'FP.compensation_relative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.compensation_relative_bound

/-- info: 'FP.IEEE.Software.twoSum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoSum_spec

/-- info: 'FP.IEEE.Software.twoSum_checked_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoSum_checked_exact

/-- info: 'FP.IEEE.Software.certifiedTwoSum?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoSum?_sound

/-- info: 'FP.IEEE.Software.certifiedTwoSum?_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoSum?_complete

/-- info: 'FP.IEEE.Software.certifiedTwoSum?_of_exact_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoSum?_of_exact_sum

/-- info: 'FP.IEEE.Software.certifiedTwoSum?_of_absorbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoSum?_of_absorbed

/-- info: 'FP.IEEE.Software.twoSum_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoSum_flags

/-- info: 'FP.IEEE.Software.binary_even_error_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.binary_even_error_of_decode

/-- info: 'FP.IEEE.Software.compensatedPass?_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedPass?_valid

/-- info: 'FP.IEEE.Software.compensatedSum?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum?_sound

/-- info: 'FP.IEEE.Software.compensatedAux?_finite_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedAux?_finite_inputs

/-- info: 'FP.IEEE.Software.compensatedCore_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedCore_spec

/-- info: 'FP.IEEE.Software.compensatedSum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_spec

/-- info: 'FP.IEEE.Software.compensatedSum?_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum?_execution

/-- info: 'FP.IEEE.Software.compensatedSum_error_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_error_of_certificate

/-- info: 'FP.IEEE.Software.compensatedSum_exact_of_zero_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_exact_of_zero_bound

/-- info: 'FP.IEEE.Software.compensatedEnclosure?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedEnclosure?_sound

/-- info: 'FP.IEEE.Format.sterbenz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.sterbenz

/-- info: 'FP.IEEE.Format.sterbenz_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.sterbenz_abs

/-- info: 'FP.IEEE.Format.roundFinite_add_residual_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.roundFinite_add_residual_representable

/-- info: 'FP.IEEE.Format.roundFinite_sub_residual_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.roundFinite_sub_residual_representable

/-- info: 'FP.IEEE.Software.sub_sterbenz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sub_sterbenz

/-- info: 'FP.IEEE.Software.sub_sterbenz_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sub_sterbenz_abs

/-- info: 'FP.IEEE.Software.add_residual_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.add_residual_representable

/-- info: 'FP.IEEE.Software.sub_residual_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.sub_residual_representable

/-- info: 'FP.IEEE.Software.certifiedTwoSum?_of_two_reconstructions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoSum?_of_two_reconstructions

/-- info: 'FP.IEEE.Software.certifiedTwoSum?_of_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoSum?_of_cancellation

/-- info: 'FP.IEEE.Format.roundFinite_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.roundFinite_neg

/-- info: 'FP.IEEE.Format.half_le_roundFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.half_le_roundFinite

/-- info: 'FP.IEEE.Format.roundFinite_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.roundFinite_lattice

/-- info: 'FP.IEEE.Format.twoSum_bvirt_exact_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.twoSum_bvirt_exact_of_abs_le

/-- info: 'FP.IEEE.Format.twoSum_avirt_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.twoSum_avirt_representable

/-- info: 'FP.IEEE.Format.twoSum_bround_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.twoSum_bround_representable

/-- info: 'FP.IEEE.Software.certifiedTwoSum?_of_finite_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoSum?_of_finite_stages

/-- info: 'FP.IEEE.Software.twoSum_exact_of_finite_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoSum_exact_of_finite_stages

/-- info: 'FP.IEEE.Software.twoSum_reconstruction_values_of_finite_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoSum_reconstruction_values_of_finite_stages

/-- info: 'FP.IEEE.Software.twoSum_reconstruction_flags_of_finite_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoSum_reconstruction_flags_of_finite_stages

/-- info: 'FP.IEEE.Software.twoSum_flags_of_finite_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoSum_flags_of_finite_stages

/-- info: 'FP.IEEE.Software.certifiedTwoSum?_success_iff_finite_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoSum?_success_iff_finite_stages

/-- info: 'FP.IEEE.Software.twoSum_exact_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoSum_exact_of_finite

/-- info: 'FP.IEEE.Software.certifiedTwoSum?_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoSum?_of_range

/-- info: 'FP.IEEE.Software.twoSum_exact_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoSum_exact_of_range

/-- info: 'FP.compensation_input_mass_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.compensation_input_mass_step

/-- info: 'FP.compensation_input_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.compensation_input_bound

/-- info: 'FP.mul_geomWeight_eq_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.mul_geomWeight_eq_growth

/-- info: 'FP.geomWeight_le_gamma_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.geomWeight_le_gamma_den

/-- info: 'FP.compensation_input_gamma_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.compensation_input_gamma_bound

/-- info: 'FP.compensation_input_relative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.compensation_input_relative_bound

/-- info: 'FP.IEEE.Software.compensatedStep?_success_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedStep?_success_iff_finite

/-- info: 'FP.IEEE.Software.compensatedAux?_success_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedAux?_success_iff_finite

/-- info: 'FP.IEEE.Software.compensatedPass?_success_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedPass?_success_iff_finite

/-- info: 'FP.IEEE.Software.compensatedSum?_success_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum?_success_iff_finite

/-- info: 'FP.IEEE.Software.compensatedSum?_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum?_complete

/-- info: 'FP.IEEE.Software.compensatedSum_error_radius_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_error_radius_of_finite

/-- info: 'FP.IEEE.Software.compensatedEnclosure?_exists_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedEnclosure?_exists_of_finite

/-- info: 'FP.IEEE.Software.wordListAbsSum_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordListAbsSum_cast

/-- info: 'FP.IEEE.Software.compensatedStep?_input_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedStep?_input_bound

/-- info: 'FP.IEEE.Software.compensatedAux?_input_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedAux?_input_bound

/-- info: 'FP.IEEE.Software.compensatedPass?_input_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedPass?_input_bound

/-- info: 'FP.IEEE.Software.compensatedSum?_residual_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum?_residual_mass_bound

/-- info: 'FP.IEEE.Software.compensatedSum_mixed_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_mixed_of_finite

/-- info: 'FP.IEEE.Software.compensatedSum_gamma_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_gamma_of_finite

/-- info: 'FP.IEEE.Software.compensatedSum_mixed_of_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_mixed_of_decoded

/-- info: 'FP.IEEE.Software.compensatedSum_gamma_of_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_gamma_of_decoded

/-- info: 'FP.IEEE.Software.CompensatedStepRange.toFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.CompensatedStepRange.toFinite

/-- info: 'FP.IEEE.Software.CompensatedPassRange.toFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.CompensatedPassRange.toFinite

/-- info: 'FP.IEEE.Software.CompensatedPassFinite.result_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.CompensatedPassFinite.result_finite

/-- info: 'FP.IEEE.Software.CompensatedSumRange.toFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.CompensatedSumRange.toFinite

/-- info: 'FP.IEEE.Software.compensatedSum?_complete_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum?_complete_of_range

/-- info: 'FP.IEEE.Software.compensatedSum_mixed_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_mixed_of_range

/-- info: 'FP.IEEE.Software.compensatedSum_gamma_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_gamma_of_range

/-- info: 'FP.IEEE.Format.roundFinite_residual_representable_of_wide_lattice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.roundFinite_residual_representable_of_wide_lattice

/-- info: 'FP.IEEE.Format.roundFinite_small_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.roundFinite_small_error

/-- info: 'FP.IEEE.Format.roundFinite_product_residual_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Format.roundFinite_product_residual_error

/-- info: 'FP.IEEE.Software.twoProduct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoProduct_spec

/-- info: 'FP.IEEE.Software.finite_toRat_wordRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.finite_toRat_wordRat

/-- info: 'FP.IEEE.Software.finite_of_toRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.finite_of_toRat

/-- info: 'FP.IEEE.Software.binary_even_range_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.binary_even_range_of_decode

/-- info: 'FP.IEEE.Software.binary_even_finite_of_real_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.binary_even_finite_of_real_range

/-- info: 'FP.IEEE.Software.twoProduct_bounded_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoProduct_bounded_of_finite

/-- info: 'FP.IEEE.Software.productResidual_isFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.productResidual_isFinite

/-- info: 'FP.IEEE.Software.TwoProductRange.residual_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.TwoProductRange.residual_representable

/-- info: 'FP.IEEE.Software.certifiedTwoProduct?_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoProduct?_of_range

/-- info: 'FP.IEEE.Software.certifiedTwoProduct?_success_iff_representable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.certifiedTwoProduct?_success_iff_representable

/-- info: 'FP.dot_compensation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.dot_compensation_zero

/-- info: 'FP.dot_compensation_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.dot_compensation_step

/-- info: 'FP.dot_compensation_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.dot_compensation_finish

/-- info: 'FP.dot_compensation_defect_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.dot_compensation_defect_bound

/-- info: 'FP.dot_compensation_input_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.dot_compensation_input_bound

/-- info: 'FP.dot_compensation_relative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.dot_compensation_relative_bound

/-- info: 'FP.dot_compensation_gamma_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.dot_compensation_gamma_bound

/-- info: 'FP.IEEE.Software.compensatedDotStep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotStep_spec

/-- info: 'FP.IEEE.Software.compensatedDotCore_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotCore_spec

/-- info: 'FP.IEEE.Software.compensatedDot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_spec

/-- info: 'FP.IEEE.Software.compensatedDotStep_flags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotStep_flags_iff

/-- info: 'FP.IEEE.Software.compensatedDotCore_flags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotCore_flags_iff

/-- info: 'FP.IEEE.Software.compensatedDot_flags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_flags_iff

/-- info: 'FP.IEEE.Software.dot_compensation_initial_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.dot_compensation_initial_valid

/-- info: 'FP.IEEE.Software.compensatedDotStep?_success_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotStep?_success_iff_finite

/-- info: 'FP.IEEE.Software.compensatedDotStep?_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotStep?_execution

/-- info: 'FP.IEEE.Software.compensatedDotStep?_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotStep?_valid

/-- info: 'FP.IEEE.Software.compensatedDotPass?_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotPass?_valid

/-- info: 'FP.IEEE.Software.compensatedDotPass?_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotPass?_execution

/-- info: 'FP.IEEE.Software.compensatedDot?_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot?_execution

/-- info: 'FP.IEEE.Software.compensatedDotPass?_success_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotPass?_success_iff_finite

/-- info: 'FP.IEEE.Software.compensatedDot?_success_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot?_success_iff_finite

/-- info: 'FP.IEEE.Software.compensatedDot?_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot?_complete

/-- info: 'FP.IEEE.Software.CompensatedDotPassFinite.result_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.CompensatedDotPassFinite.result_finite

/-- info: 'FP.IEEE.Software.wordRat_cast_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordRat_cast_of_decode

/-- info: 'FP.IEEE.Software.wordDotSum_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordDotSum_cast

/-- info: 'FP.IEEE.Software.wordDotAbsSum_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordDotAbsSum_cast

/-- info: 'FP.IEEE.Software.compensatedDot?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot?_sound

/-- info: 'FP.IEEE.Software.compensatedDot_mixed_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_mixed_of_finite

/-- info: 'FP.IEEE.Software.compensatedDot_gamma_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_gamma_of_finite

/-- info: 'FP.IEEE.Software.compensatedDot_mixed_of_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_mixed_of_decoded

/-- info: 'FP.IEEE.Software.compensatedDot_gamma_of_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_gamma_of_decoded

/-- info: 'FP.IEEE.Software.compensatedDot_mixed_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_mixed_backward

/-- info: 'FP.IEEE.Software.compensatedDot_error_radius_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_error_radius_of_finite

/-- info: 'FP.IEEE.Software.compensatedDot_exact_of_zero_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_exact_of_zero_bound

/-- info: 'FP.IEEE.Software.compensatedDotEnclosure?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotEnclosure?_sound

/-- info: 'FP.IEEE.Software.compensatedDotEnclosure?_exists_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotEnclosure?_exists_of_finite

/-- info: 'FP.IEEE.Software.CompensatedDotStepRange.toFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.CompensatedDotStepRange.toFinite

/-- info: 'FP.IEEE.Software.CompensatedDotPassRange.toFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.CompensatedDotPassRange.toFinite

/-- info: 'FP.IEEE.Software.CompensatedDotRange.toFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.CompensatedDotRange.toFinite

/-- info: 'FP.IEEE.Software.compensatedDot?_complete_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot?_complete_of_range

/-- info: 'FP.IEEE.Software.compensatedDot_mixed_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_mixed_of_range

/-- info: 'FP.IEEE.Software.compensatedDot_gamma_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_gamma_of_range

/-- info: 'FP.IEEE.Software.twoProduct_defect_zero_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.twoProduct_defect_zero_of_range

/-- info: 'FP.IEEE.Software.compensatedDotPass?_defect_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotPass?_defect_zero

/-- info: 'FP.IEEE.Software.compensatedDot?_defect_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot?_defect_zero

/-- info: 'FP.IEEE.Software.compensatedDot_exact_products_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_exact_products_bound

/-- info: 'FP.IEEE.Software.wordDotSum_pairList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordDotSum_pairList

/-- info: 'FP.IEEE.Software.wordDotAbsSum_pairList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordDotAbsSum_pairList

/-- info: 'FP.IEEE.Software.compensatedDotList?_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotList?_complete

/-- info: 'FP.IEEE.Software.compensatedDotList_mixed_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotList_mixed_of_finite

/-- info: 'FP.IEEE.Software.compensatedDotList_exact_of_zero_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotList_exact_of_zero_bound

/-- info: 'FP.Range.Interval.contains_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.Interval.contains_symmetric

/-- info: 'FP.Range.Interval.contains_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.Interval.contains_singleton

/-- info: 'FP.Range.roundErrorBound_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.roundErrorBound_sound

/-- info: 'FP.Range.interval_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.interval_range

/-- info: 'FP.Range.growthRat_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.growthRat_cast

/-- info: 'FP.Range.geomWeightRat_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.geomWeightRat_cast

/-- info: 'FP.Range.exactSumInterval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.exactSumInterval_sound

/-- info: 'FP.Range.exactDotInterval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.exactDotInterval_sound

/-- info: 'FP.Range.sumAccuracyBound_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.sumAccuracyBound_sound

/-- info: 'FP.Range.dotAccuracyBound_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.dotAccuracyBound_sound

/-- info: 'FP.IEEE.Software.WordIn.of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.WordIn.of_decode

/-- info: 'FP.IEEE.Software.WordIn.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.WordIn.decode

/-- info: 'FP.IEEE.Software.WordIn.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.WordIn.zero

/-- info: 'FP.IEEE.Software.add_zero_zero_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.add_zero_zero_decode

/-- info: 'FP.IEEE.Software.checkBinary_word_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkBinary_word_sound

/-- info: 'FP.IEEE.Software.checkAdd_word_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkAdd_word_sound

/-- info: 'FP.IEEE.Software.add_wordRat_roundFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.add_wordRat_roundFinite

/-- info: 'FP.IEEE.Software.checkTwoSum_word_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkTwoSum_word_sound

/-- info: 'FP.IEEE.Software.checkTwoProduct_word_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkTwoProduct_word_sound

/-- info: 'FP.IEEE.Software.StateIn.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.StateIn.zero

/-- info: 'FP.IEEE.Software.checkCompensatedStep_word_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkCompensatedStep_word_sound

/-- info: 'FP.IEEE.Software.compensatedDotStep_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotStep_value

/-- info: 'FP.IEEE.Software.checkCompensatedDotStep_word_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkCompensatedDotStep_word_sound

/-- info: 'FP.IEEE.Software.checkCompensatedFinish_word_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkCompensatedFinish_word_sound

/-- info: 'FP.IEEE.Software.checkCompensatedPass_word_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkCompensatedPass_word_sound

/-- info: 'FP.IEEE.Software.checkCompensatedSum_range_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkCompensatedSum_range_sound

/-- info: 'FP.IEEE.Software.wordIn_sum_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordIn_sum_bounds

/-- info: 'FP.IEEE.Software.checkCompensatedSum_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkCompensatedSum_sound

/-- info: 'FP.IEEE.Software.compensatedSum_complete_of_range_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_complete_of_range_certificate

/-- info: 'FP.IEEE.Software.compensatedSum_enclosure_of_range_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_enclosure_of_range_certificate

/-- info: 'FP.IEEE.Software.checkCompensatedDotPass_word_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkCompensatedDotPass_word_sound

/-- info: 'FP.IEEE.Software.checkCompensatedDot_range_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkCompensatedDot_range_sound

/-- info: 'FP.IEEE.Software.wordIn_dot_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordIn_dot_bounds

/-- info: 'FP.IEEE.Software.checkCompensatedDot_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkCompensatedDot_sound

/-- info: 'FP.IEEE.Software.compensatedDot_complete_of_range_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_complete_of_range_certificate

/-- info: 'FP.IEEE.Software.compensatedDot_enclosure_of_range_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_enclosure_of_range_certificate

/-- info: 'FP.IEEE.Software.wordIn_lists_of_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.wordIn_lists_of_decoded

/-- info: 'FP.IEEE.Software.compensatedSum_of_range_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_of_range_certificate

/-- info: 'FP.IEEE.Software.compensatedDot_of_range_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_of_range_certificate

/-- info: 'FP.IEEE.Software.pairedWordIn_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.pairedWordIn_getD

/-- info: 'FP.IEEE.Software.checkCompensatedDotList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.checkCompensatedDotList_sound

/-- info: 'FP.IEEE.Software.compensatedDotList_complete_of_range_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDotList_complete_of_range_certificate

/-- info: 'FP.IEEE.Software.compensatedSum_mixed_of_range_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_mixed_of_range_certificate

/-- info: 'FP.IEEE.Software.compensatedSum_gamma_of_range_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedSum_gamma_of_range_certificate

/-- info: 'FP.IEEE.Software.compensatedDot_mixed_of_range_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_mixed_of_range_certificate

/-- info: 'FP.IEEE.Software.compensatedDot_gamma_of_range_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_gamma_of_range_certificate

/-- info: 'FP.IEEE.Software.compensatedDot_mixed_backward_of_range_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FP.IEEE.Software.compensatedDot_mixed_backward_of_range_certificate

/-- info: 'NumericalAdapters.RealizesOn.transfer_mulAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.RealizesOn.transfer_mulAdd

/-- info: 'FP.Adapters.RelativeContracts.mulAdd_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.RelativeContracts.mulAdd_witness

/-- info: 'FP.Adapters.MixedContracts.mulAdd_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.MixedContracts.mulAdd_decomposition

/-- info: 'FP.Adapters.MixedContracts.mulAdd_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.MixedContracts.mulAdd_bound

/-- info: 'FP.Adapters.binary32_mixed_adapter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.binary32_mixed_adapter

/-- info: 'FP.Adapters.binary64_mixed_adapter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.binary64_mixed_adapter

/-- info: 'FP.Adapters.binary32_relative_adapter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.binary32_relative_adapter

/-- info: 'FP.Adapters.binary64_relative_adapter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.binary64_relative_adapter

/-- info: 'NumericalAdapters.foldl_transfer' does not depend on any axioms -/
#guard_msgs in
#print axioms NumericalAdapters.foldl_transfer

/-- info: 'NumericalAdapters.foldGuards_of_invariant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms NumericalAdapters.foldGuards_of_invariant

/-- info: 'FP.Adapters.FoldTests.guarded_horner_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.FoldTests.guarded_horner_transfer

/-- info: 'FP.Range.checkAffine_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.checkAffine_sound

/-- info: 'FP.Range.checkAffineVector_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.checkAffineVector_sound

/-- info: 'FP.Range.AffineTests.certified_affine_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.AffineTests.certified_affine_execution

/-- info: 'FP.Range.checkZeroOrNormal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.checkZeroOrNormal_sound

/-- info: 'FP.Range.checkAffineRelative_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.checkAffineRelative_sound

/-- info: 'FP.Range.AffineRelativeTests.certified_relative_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.AffineRelativeTests.certified_relative_affine

/-- info: 'FP.Adapters.mixed_relative_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.mixed_relative_of_separated

/-- info: 'FP.Adapters.relative_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.relative_inverse

/-- info: 'FP.Adapters.relative_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.relative_two_sided

/-- info: 'FP.Adapters.mixed_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.mixed_two_sided

/-- info: 'FP.Adapters.MixedProfile.relative_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.MixedProfile.relative_of_separated

/-- info: 'FP.Adapters.RelativeProfile.inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.RelativeProfile.inverse

/-- info: 'NumericalAdapters.OperationRealizesOn.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.OperationRealizesOn.transfer

/-- info: 'NumericalAdapters.BinaryParameters.higham_unitRoundoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.BinaryParameters.higham_unitRoundoff

/-- info: 'NumericalAdapters.BinaryParameters.higham_maxFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.BinaryParameters.higham_maxFinite

/-- info: 'NumericalAdapters.BinaryParameters.maxFinite_lt_overflowThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.BinaryParameters.maxFinite_lt_overflowThreshold


/-- info: 'FP.Adapters.formatParameters_maxFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.formatParameters_maxFinite

/-- info: 'FP.Adapters.formatParameters_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.formatParameters_safe

/-- info: 'FP.Adapters.binary32_parameterized_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.binary32_parameterized_mixed

/-- info: 'FP.Adapters.binary64_parameterized_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.binary64_parameterized_mixed

/-- info: 'FP.Adapters.binary32_parameterized_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.binary32_parameterized_relative

/-- info: 'FP.Adapters.binary64_parameterized_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.binary64_parameterized_relative

/-- info: 'FP.Adapters.IEEEParameterTests.binary32_mixed_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.IEEEParameterTests.binary32_mixed_affine

/-- info: 'FP.Adapters.IEEEParameterTests.binary64_relative_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.IEEEParameterTests.binary64_relative_affine

/-- info: 'FP.Adapters.relativeCompletion_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.relativeCompletion_error

/-- info: 'FP.Adapters.relativeCompletion_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.relativeCompletion_agrees

/-- info: 'FP.Adapters.OperationRealizesOn.relativeCompletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.OperationRealizesOn.relativeCompletion

/-- info: 'FP.Adapters.zeroLeftAddition_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.zeroLeftAddition_error

/-- info: 'FP.Adapters.zeroLeftAddition_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.zeroLeftAddition_agrees

/-- info: 'FP.Adapters.CompletionTests.completed_execution_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.CompletionTests.completed_execution_two_sided

/-- info: 'FP.Adapters.gamma_denominator_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.gamma_denominator_pos

/-- info: 'FP.Adapters.gamma_le_of_size_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.gamma_le_of_size_cap

/-- info: 'FP.Adapters.gamma_le_twice_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.gamma_le_twice_size

/-- info: 'NumericalAdapters.BinaryParameters.unitRoundoff_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.BinaryParameters.unitRoundoff_le_half

/-- info: 'NumericalAdapters.BinaryParameters.count_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.BinaryParameters.count_valid_iff

/-- info: 'FP.Adapters.AccumulationTests.binary32_count_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.AccumulationTests.binary32_count_valid

/-- info: 'FP.Adapters.AccumulationTests.binary64_count_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.AccumulationTests.binary64_count_valid

/-- info: 'NumericalAdapters.storeFunction_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.storeFunction_rep

/-- info: 'NumericalAdapters.storeMatrix_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.storeMatrix_rep

/-- info: 'NumericalAdapters.storeList_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.storeList_rep

/-- info: 'NumericalAdapters.storeComplex_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.storeComplex_rep

/-- info: 'FP.Adapters.encoded_matrix_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.encoded_matrix_rep

/-- info: 'FP.Adapters.RepresentationTests.finite_list_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.RepresentationTests.finite_list_initial

/-- info: 'FP.Adapters.RepresentationTests.finite_complex_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.RepresentationTests.finite_complex_initial

/-- info: 'FP.Adapters.Horner.majorant_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Horner.majorant_bound

/-- info: 'FP.Adapters.Horner.mixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Horner.mixed_bound

/-- info: 'FP.Adapters.Horner.mixed_gamma_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Horner.mixed_gamma_bound

/-- info: 'FP.Adapters.Horner.relative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Horner.relative_bound

/-- info: 'FP.Adapters.Horner.relative_gamma_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Horner.relative_gamma_bound

/-- info: 'FP.Adapters.Horner.polynomial_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Horner.polynomial_eval

/-- info: 'FP.Adapters.Horner.polynomial_degree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Horner.polynomial_degree_le

/-- info: 'FP.Adapters.Horner.mixed_polynomial_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Horner.mixed_polynomial_gamma

/-- info: 'FP.Adapters.HornerTests.additive_contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.HornerTests.additive_contracts

/-- info: 'FP.Adapters.HornerTests.additive_budget_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.HornerTests.additive_budget_attained

/-- info: 'FP.Adapters.HornerDomain.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.HornerDomain.step

/-- info: 'FP.Adapters.HornerDomain.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.HornerDomain.trace

/-- info: 'FP.Adapters.HornerDomain.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.HornerDomain.domain

/-- info: 'FP.Range.HornerDomain.binary32_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.HornerDomain.binary32_domain

/-- info: 'FP.Range.HornerDomain.binary64_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.HornerDomain.binary64_domain

/-- info: 'FP.Range.HornerDomain.Tests.zero_argument32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.HornerDomain.Tests.zero_argument32

/-- info: 'FP.Range.HornerDomain.Tests.five_step64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Range.HornerDomain.Tests.five_step64

/-- info: 'FP.Adapters.Horner.execution_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Horner.execution_refines

/-- info: 'FP.Adapters.Horner.mixed_execution_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Horner.mixed_execution_gamma

/-- info: 'FP.Adapters.Horner.relative_execution_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Horner.relative_execution_gamma

/-- info: 'FP.Adapters.HornerIEEE.binary32_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.HornerIEEE.binary32_mixed

/-- info: 'FP.Adapters.HornerIEEE.binary64_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.HornerIEEE.binary64_mixed

/-- info: 'FP.Adapters.HornerIEEE.binary32_relative_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.HornerIEEE.binary32_relative_domain

/-- info: 'FP.Adapters.HornerIEEE.binary64_relative_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.HornerIEEE.binary64_relative_domain

/-- info: 'FP.Adapters.HornerIEEETests.mixed_empty32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.HornerIEEETests.mixed_empty32

/-- info: 'FP.Adapters.HornerIEEETests.relative_zero64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.HornerIEEETests.relative_zero64

/-- info: 'NumericalAdapters.Nearest.midpoint_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.Nearest.midpoint_of_ne

/-- info: 'NumericalAdapters.Nearest.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.Nearest.unique

/-- info: 'NumericalAdapters.FiniteNearestAdapter.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.FiniteNearestAdapter.transfer

/-- info: 'NumericalAdapters.FiniteNearestAdapter.selected_off_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.FiniteNearestAdapter.selected_off_ties

/-- info: 'NumericalAdapters.FiniteNearestAdapter.selected_of_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.FiniteNearestAdapter.selected_of_policy

/-- info: 'NumericalAdapters.CellChoice.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.CellChoice.unique

/-- info: 'FP.Adapters.NearestTests.tie_not_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.NearestTests.tie_not_unique

/-- info: 'FP.Adapters.NearestTests.wrong_even_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.NearestTests.wrong_even_cell

/-- info: 'NumericalAdapters.ModeQuantumOn.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.ModeQuantumOn.execution

/-- info: 'NumericalAdapters.ModeQuantumOn.directed_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NumericalAdapters.ModeQuantumOn.directed_lt

/-- info: 'FP.Adapters.ModeTests.directed_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.ModeTests.directed_execution

/-- info: 'FP.Adapters.ModeTests.directed_needs_larger_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.ModeTests.directed_needs_larger_budget

/-- info: 'FP.Adapters.RoundingProfiles.exact_on_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.RoundingProfiles.exact_on_mem

/-- info: 'FP.Adapters.RoundingProfiles.relative_of_small_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.RoundingProfiles.relative_of_small_grid

/-- info: 'FP.Adapters.Addition.zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Addition.zero_left

/-- info: 'FP.Adapters.Addition.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.Addition.execution_mixed

/-- info: 'FP.Adapters.AdditionTests.tiny_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FP.Adapters.AdditionTests.tiny_execution

/-- info: 'FP.Adapters.Subtraction.relative_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Subtraction.relative_profile

/-- info: 'FP.Adapters.Subtraction.cancellation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Subtraction.cancellation_zero

/-- info: 'FP.Adapters.Subtraction.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Subtraction.execution_mixed

/-- info: 'FP.Adapters.SubtractionTests.normal_operand_bounds_allow_tiny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.SubtractionTests.normal_operand_bounds_allow_tiny

/-- info: 'FP.Adapters.SubtractionTests.cancellation_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.SubtractionTests.cancellation_exact

/-- info: 'NumericalAdapters.OperationErrorOn.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.OperationErrorOn.comap

/-- info: 'NumericalAdapters.OperationRealizesOn.comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.OperationRealizesOn.comap

/-- info: 'FP.Adapters.Multiplication.model_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Multiplication.model_mul

/-- info: 'FP.Adapters.Multiplication.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Multiplication.execution_mixed

/-- info: 'FP.Adapters.MultiplicationTests.mixed_zero_product_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.MultiplicationTests.mixed_zero_product_execution

/-- info: 'FP.Adapters.MultiplicationTests.same_zero_result_not_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.MultiplicationTests.same_zero_result_not_relative

/-- info: 'FP.Adapters.Division.model_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Division.model_div

/-- info: 'FP.Adapters.Division.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Division.execution_mixed

/-- info: 'FP.Adapters.Division.denominator_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Division.denominator_lower

/-- info: 'FP.Adapters.Division.quotient_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Division.quotient_transport

/-- info: 'FP.Adapters.Division.mixed_quotient_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Division.mixed_quotient_transport

/-- info: 'FP.Adapters.DivisionTests.nonzero_does_not_supply_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.DivisionTests.nonzero_does_not_supply_separation

/-- info: 'FP.Adapters.DivisionTests.mixed_perturbed_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.DivisionTests.mixed_perturbed_quotient

/-- info: 'FP.Adapters.SquareRoot.model_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.SquareRoot.model_sqrt

/-- info: 'FP.Adapters.SquareRoot.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.SquareRoot.execution_mixed

/-- info: 'FP.Adapters.SquareRoot.normalization_denominator_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.SquareRoot.normalization_denominator_of_sq

/-- info: 'FP.Adapters.SquareRoot.normal_result_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.SquareRoot.normal_result_of_sq

/-- info: 'FP.Adapters.SquareRootTests.normalization_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.SquareRootTests.normalization_example

/-- info: 'FP.Adapters.SquareRootTests.zero_cannot_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.SquareRootTests.zero_cannot_normalize

/-- info: 'FP.Adapters.ComputedError.factor_of_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ComputedError.factor_of_inverse

/-- info: 'FP.Adapters.ComputedError.forward_to_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ComputedError.forward_to_ratio

/-- info: 'FP.Adapters.ComputedError.execution_from_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ComputedError.execution_from_forward

/-- info: 'FP.Adapters.ComputedError.execution_from_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ComputedError.execution_from_inverse

/-- info: 'FP.Adapters.ComputedErrorTests.nominal_inverse_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ComputedErrorTests.nominal_inverse_false

/-- info: 'FP.Adapters.ComputedErrorTests.zero_ratio_not_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ComputedErrorTests.zero_ratio_not_inverse

/-- info: 'FP.Adapters.CorrelatedWitness.strict_both_of_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.CorrelatedWitness.strict_both_of_slack

/-- info: 'FP.Adapters.CorrelatedWitness.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.CorrelatedWitness.mixed

/-- info: 'FP.Adapters.CorrelatedWitness.half_grid_strict_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.CorrelatedWitness.half_grid_strict_impossible

/-- info: 'FP.Adapters.CorrelatedProfile.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.CorrelatedProfile.execution

/-- info: 'FP.Adapters.CorrelatedTests.enlarged_strict_half_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.CorrelatedTests.enlarged_strict_half_grid

/-- info: 'FP.Adapters.CorrelatedTests.mixed_not_correlated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.CorrelatedTests.mixed_not_correlated

/-- info: 'FP.Adapters.InputPerturbations.completed_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.InputPerturbations.completed_add

/-- info: 'FP.Adapters.InputPerturbations.completed_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.InputPerturbations.completed_sub

/-- info: 'FP.Adapters.InputPerturbations.execution_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.InputPerturbations.execution_sub

/-- info: 'FP.Adapters.InputPerturbationTests.weak_subtraction_allows_cancellation_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.InputPerturbationTests.weak_subtraction_allows_cancellation_error

/-- info: 'FP.Adapters.InputPerturbationTests.relative_subtraction_forces_exact_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.InputPerturbationTests.relative_subtraction_forces_exact_cancellation

/-- info: 'FP.Adapters.ExactOperations.subtraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ExactOperations.subtraction

/-- info: 'FP.Adapters.ExactOperations.absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ExactOperations.absolute

/-- info: 'FP.Adapters.ExactOperations.scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ExactOperations.scaling

/-- info: 'FP.Adapters.ExactOperations.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ExactOperations.execution

/-- info: 'FP.Adapters.ExactOperations.correction_exact_of_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ExactOperations.correction_exact_of_grid

/-- info: 'FP.Adapters.ExactOperations.correction_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ExactOperations.correction_execution

/-- info: 'FP.Adapters.ExactOperationTests.scaling_requires_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ExactOperationTests.scaling_requires_closure

/-- info: 'FP.Adapters.ExactOperationTests.exact_abs_from_neg_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ExactOperationTests.exact_abs_from_neg_closed

/-- info: 'FP.Adapters.ExactOperationTests.correction_recovers_inexact_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ExactOperationTests.correction_recovers_inexact_high

/-- info: 'FP.Adapters.Fused.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Fused.execution_mixed

/-- info: 'FP.Adapters.Fused.dot_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Fused.dot_transfer

/-- info: 'FP.Adapters.Fused.countedDot_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Fused.countedDot_count

/-- info: 'FP.Adapters.Fused.exact_product_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Fused.exact_product_residual

/-- info: 'FP.Adapters.Fused.bounded_product_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Fused.bounded_product_residual

/-- info: 'FP.Adapters.FusedTests.fused_and_separate_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.FusedTests.fused_and_separate_differ

/-- info: 'FP.Adapters.FusedTests.residual_underflow_can_leave_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.FusedTests.residual_underflow_can_leave_defect

/-- info: 'FP.Adapters.Casts.RealizesOn.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Casts.RealizesOn.compose

/-- info: 'FP.Adapters.Casts.RealizesOn.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Casts.RealizesOn.exact

/-- info: 'FP.Adapters.Casts.RealizesOn.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Casts.RealizesOn.mixed

/-- info: 'FP.Adapters.Casts.mixed_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Casts.mixed_compose

/-- info: 'FP.Adapters.Casts.relative_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.Casts.relative_compose

/-- info: 'FP.Adapters.CastTests.retain_both_additive_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.CastTests.retain_both_additive_terms

/-- info: 'FP.Adapters.CastTests.composed_mixed_attains_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.CastTests.composed_mixed_attains_endpoint

/-- info: 'NumericalAdapters.Decisions.On.branch_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Decisions.On.branch_transfer

/-- info: 'NumericalAdapters.Decisions.On.shortAnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Decisions.On.shortAnd

/-- info: 'NumericalAdapters.Decisions.On.invariant_after_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Decisions.On.invariant_after_branch

/-- info: 'NumericalAdapters.Decisions.On.stop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Decisions.On.stop_iff

/-- info: 'NumericalAdapters.Decisions.On.compareExchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Decisions.On.compareExchange

/-- info: 'FP.Adapters.DecisionTests.domain_exit_does_not_select_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.DecisionTests.domain_exit_does_not_select_zero

/-- info: 'NumericalAdapters.DecodeProjection.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.DecodeProjection.compose

/-- info: 'NumericalAdapters.DecodeProjection.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.DecodeProjection.realizes

/-- info: 'NumericalAdapters.OutcomeAgreementOn.flags_equal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.OutcomeAgreementOn.flags_equal

/-- info: 'NumericalAdapters.OutcomeAgreementOn.value_property' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.OutcomeAgreementOn.value_property

/-- info: 'NumericalAdapters.OutcomeAgreementOn.no_flags' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.OutcomeAgreementOn.no_flags

/-- info: 'FP.Adapters.OutcomeTests.equal_values_do_not_give_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.OutcomeTests.equal_values_do_not_give_flags

/-- info: 'NumericalAdapters.Schedule.RefinesOn.sequence' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Schedule.RefinesOn.sequence

/-- info: 'NumericalAdapters.Schedule.branch_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Schedule.branch_transfer

/-- info: 'NumericalAdapters.Schedule.recurrence_transfer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Schedule.recurrence_transfer

/-- info: 'NumericalAdapters.Schedule.tree_transfer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Schedule.tree_transfer

/-- info: 'NumericalAdapters.Schedule.RefinesOn.matrix_entries' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Schedule.RefinesOn.matrix_entries

/-- info: 'NumericalAdapters.Schedule.finFold_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Schedule.finFold_transfer

/-- info: 'FP.Adapters.ScheduleTests.sequence_order_matters' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ScheduleTests.sequence_order_matters

/-- info: 'FP.Adapters.ScheduleTests.tree_child_order_matters' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ScheduleTests.tree_child_order_matters

/-- info: 'FP.Range.checkRound_of_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Range.checkRound_of_error

/-- info: 'FP.Range.Interval.contains_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Range.Interval.contains_sub

/-- info: 'FP.Range.Interval.contains_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Range.Interval.contains_div

/-- info: 'FP.Range.Interval.contains_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Range.Interval.contains_sqrt

/-- info: 'NumericalAdapters.Range.checkSite_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Range.checkSite_of_profile

/-- info: 'NumericalAdapters.Range.checked_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Range.checked_execution

/-- info: 'NumericalAdapters.Range.checkDiv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Range.checkDiv_sound

/-- info: 'NumericalAdapters.Range.checkSqrt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Range.checkSqrt_sound

/-- info: 'NumericalAdapters.Range.checkFold_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Range.checkFold_sound

/-- info: 'NumericalAdapters.Range.checkFinFold_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Range.checkFinFold_sound

/-- info: 'NumericalAdapters.Range.checked_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Range.checked_vector

/-- info: 'NumericalAdapters.Range.checked_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Range.checked_matrix

/-- info: 'NumericalAdapters.Range.checkSumFold_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Range.checkSumFold_sound
/-- info: 'FP.Adapters.RangeTests.exact_and_stored_are_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RangeTests.exact_and_stored_are_separate

/-- info: 'FP.Adapters.RangeTests.feedback_uses_stored_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RangeTests.feedback_uses_stored_interval

/-- info: 'FP.Adapters.RangeTests.uncertain_denominator_is_inconclusive' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RangeTests.uncertain_denominator_is_inconclusive

/-- info: 'FP.Adapters.RangeTests.negative_interval_does_not_exclude_valid_sqrt_input' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RangeTests.negative_interval_does_not_exclude_valid_sqrt_input

/-- info: 'FP.Adapters.RangeTests.cast_checks_destination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.RangeTests.cast_checks_destination

/-- info: 'FP.Range.checkRound_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Range.checkRound_of_bound

/-- info: 'NumericalAdapters.Range.checkSite_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Range.checkSite_of_bound

/-- info: 'NumericalAdapters.Normality.checkStorage_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Normality.checkStorage_sound

/-- info: 'NumericalAdapters.Normality.checkRoundingInput_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Normality.checkRoundingInput_sound

/-- info: 'NumericalAdapters.Normality.relative_of_input_or_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Normality.relative_of_input_or_exact

/-- info: 'NumericalAdapters.Normality.storage_of_relative_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Normality.storage_of_relative_margin

/-- info: 'NumericalAdapters.Normality.no_flush_of_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Normality.no_flush_of_relative

/-- info: 'NumericalAdapters.Normality.UnderflowOn.of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Normality.UnderflowOn.of_exact

/-- info: 'NumericalAdapters.Normality.UnderflowOn.of_not_tiny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Normality.UnderflowOn.of_not_tiny

/-- info: 'NumericalAdapters.Normality.UnderflowOn.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Normality.UnderflowOn.checked

/-- info: 'FP.Adapters.NormalityTests.relative_input_does_not_imply_storage_margin' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.NormalityTests.relative_input_does_not_imply_storage_margin

/-- info: 'FP.Adapters.NormalityTests.exact_subnormal_profile_does_not_need_normal_input' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.NormalityTests.exact_subnormal_profile_does_not_need_normal_input

/-- info: 'FP.Adapters.NormalityTests.exact_zero_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.NormalityTests.exact_zero_branch

/-- info: 'FP.Adapters.NormalityTests.ieee_rounded_zero_can_raise_underflow' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.NormalityTests.ieee_rounded_zero_can_raise_underflow

/-- info: 'FP.Adapters.NormalityTests.ieee_exact_subnormal_has_no_underflow' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.NormalityTests.ieee_exact_subnormal_has_no_underflow

/-- info: 'NumericalAdapters.LowerRange.same_sign_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.same_sign_add

/-- info: 'NumericalAdapters.LowerRange.sum_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.sum_lower

/-- info: 'NumericalAdapters.LowerRange.separated_sub_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.separated_sub_lower

/-- info: 'NumericalAdapters.LowerRange.product_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.product_lower

/-- info: 'NumericalAdapters.LowerRange.quotient_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.quotient_lower

/-- info: 'NumericalAdapters.LowerRange.sqrt_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.sqrt_lower

/-- info: 'NumericalAdapters.LowerRange.scaling_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.scaling_lower

/-- info: 'NumericalAdapters.LowerRange.rounded_lower_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.rounded_lower_mixed

/-- info: 'NumericalAdapters.LowerRange.rounded_lower_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.rounded_lower_relative

/-- info: 'NumericalAdapters.LowerRange.exact_cast_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.exact_cast_lower

/-- info: 'NumericalAdapters.LowerRange.normal_storage_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.normal_storage_of_lower

/-- info: 'NumericalAdapters.LowerRange.no_flush_of_positive_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.no_flush_of_positive_lower

/-- info: 'NumericalAdapters.LowerRange.fold_storage_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.LowerRange.fold_storage_of_invariant

/-- info: 'FP.Adapters.LowerRangeTests.ieee_normal_inputs_can_cancel_to_subnormal' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.LowerRangeTests.ieee_normal_inputs_can_cancel_to_subnormal

/-- info: 'FP.Adapters.LowerRangeTests.individually_normal_inputs_can_cancel' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.LowerRangeTests.individually_normal_inputs_can_cancel

/-- info: 'FP.Adapters.LowerRangeTests.additive_floor_reduces_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.LowerRangeTests.additive_floor_reduces_margin

/-- info: 'FP.Adapters.LowerRangeTests.product_storage_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.LowerRangeTests.product_storage_margin

/-- info: 'NumericalAdapters.ProfileKernel.magnitude_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileKernel.magnitude_bounds

/-- info: 'NumericalAdapters.ProfileKernel.mixed_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileKernel.mixed_kernel

/-- info: 'NumericalAdapters.ProfileKernel.relative_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileKernel.relative_kernel

/-- info: 'NumericalAdapters.ProfileKernel.exact_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileKernel.exact_kernel

/-- info: 'NumericalAdapters.ProfileKernel.product_input_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.ProfileKernel.product_input_guard

/-- info: 'FP.Adapters.ProfileKernelTests.mixed_zero_result_cannot_discharge_relative' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ProfileKernelTests.mixed_zero_result_cannot_discharge_relative

/-- info: 'FP.Adapters.ProfileKernelTests.weaker_profile_keeps_both_floors' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ProfileKernelTests.weaker_profile_keeps_both_floors

/-- info: 'NumericalAdapters.Reduction.eval_transfer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Reduction.eval_transfer

/-- info: 'NumericalAdapters.Reduction.eval_reindex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Reduction.eval_reindex

/-- info: 'NumericalAdapters.Reduction.leaves_reindex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Reduction.leaves_reindex

/-- info: 'NumericalAdapters.Reduction.local_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Reduction.local_error

/-- info: 'NumericalAdapters.Reduction.firstFold_eq_zeroFold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Reduction.firstFold_eq_zeroFold

/-- info: 'NumericalAdapters.Reduction.ordered_fold_transfer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Reduction.ordered_fold_transfer

/-- info: 'NumericalAdapters.Reduction.sequentialDot_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Reduction.sequentialDot_transfer

/-- info: 'FP.Adapters.ReductionTests.midpoint_and_carry32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReductionTests.midpoint_and_carry32

/-- info: 'FP.Adapters.ReductionTests.first_product_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReductionTests.first_product_start

/-- info: 'FP.Adapters.ReductionTests.leaf_and_site_allowances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ReductionTests.leaf_and_site_allowances

/-- info: 'NumericalAdapters.Budgets.residual_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.residual_witness

/-- info: 'NumericalAdapters.Budgets.of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.of_mixed

/-- info: 'NumericalAdapters.Budgets.decoded_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.decoded_components

/-- info: 'NumericalAdapters.Budgets.norm_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.norm_inf

/-- info: 'NumericalAdapters.Budgets.norm_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.norm_one

/-- info: 'NumericalAdapters.Budgets.norm_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.norm_two

/-- info: 'NumericalAdapters.Budgets.norm_two_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.norm_two_uniform

/-- info: 'NumericalAdapters.Budgets.matrix_entry_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.matrix_entry_max

/-- info: 'NumericalAdapters.Budgets.row_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.row_budget

/-- info: 'NumericalAdapters.Budgets.matrix_two_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.matrix_two_budget

/-- info: 'NumericalAdapters.Budgets.matrix_two_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.matrix_two_uniform

/-- info: 'NumericalAdapters.Budgets.complex_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.complex_components

/-- info: 'NumericalAdapters.Budgets.complex_relative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.complex_relative_bound

/-- info: 'NumericalAdapters.Budgets.complex_mixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Budgets.complex_mixed_bound

/-- info: 'FP.Adapters.BudgetTests.entry_max_and_row_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.BudgetTests.entry_max_and_row_one

/-- info: 'FP.Adapters.BudgetTests.complex_requires_euclidean_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.BudgetTests.complex_requires_euclidean_factor

/-- info: 'FP.Adapters.BudgetTests.empty_two_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.BudgetTests.empty_two_norm

/-- info: 'FP.Adapters.BudgetTests.complex_zero_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.BudgetTests.complex_zero_floor

/-- info: 'NumericalAdapters.Compensated.assignment_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.assignment_transfer

/-- info: 'NumericalAdapters.Compensated.block_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.block_transfer

/-- info: 'NumericalAdapters.Compensated.pair_step_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.pair_step_transfer

/-- info: 'NumericalAdapters.Compensated.pair_fold_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.pair_fold_transfer

/-- info: 'NumericalAdapters.Compensated.correction_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.correction_fields

/-- info: 'NumericalAdapters.Compensated.correction_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.correction_defect

/-- info: 'NumericalAdapters.Compensated.difference_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.difference_defect

/-- info: 'NumericalAdapters.Compensated.exact_of_zero_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.exact_of_zero_defect

/-- info: 'NumericalAdapters.Compensated.correction_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.correction_mixed

/-- info: 'NumericalAdapters.Compensated.difference_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.difference_mixed

/-- info: 'NumericalAdapters.Compensated.kahan_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.kahan_defect

/-- info: 'NumericalAdapters.Compensated.accumulated_correction_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.accumulated_correction_defect

/-- info: 'NumericalAdapters.Compensated.priest_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.priest_defect

/-- info: 'NumericalAdapters.Compensated.fold_defect_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.fold_defect_identity

/-- info: 'NumericalAdapters.Compensated.defect_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.defect_sum_bound

/-- info: 'NumericalAdapters.Compensated.fold_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.fold_error_bound

/-- info: 'NumericalAdapters.Compensated.recurrence_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Compensated.recurrence_preserves
/-- info: 'FP.Adapters.CompensatedTests.wrong_orientation32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.CompensatedTests.wrong_orientation32

/-- info: 'FP.Adapters.CompensatedTests.exact_subnormal32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.CompensatedTests.exact_subnormal32

/-- info: 'FP.Adapters.CompensatedTests.positive_correction_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.CompensatedTests.positive_correction_defect

/-- info: 'NumericalAdapters.FirstOrder.Bound.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.Bound.mono

/-- info: 'NumericalAdapters.FirstOrder.Bound.weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.Bound.weaken

/-- info: 'NumericalAdapters.FirstOrder.Bound.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.Bound.add

/-- info: 'NumericalAdapters.FirstOrder.Bound.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.Bound.scale

/-- info: 'NumericalAdapters.FirstOrder.linear_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.linear_floor

/-- info: 'NumericalAdapters.FirstOrder.quadratic_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.quadratic_floor

/-- info: 'NumericalAdapters.FirstOrder.gamma_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.gamma_expansion

/-- info: 'NumericalAdapters.FirstOrder.gamma_exact_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.gamma_exact_coefficient

/-- info: 'NumericalAdapters.FirstOrder.gamma_capped_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.gamma_capped_coefficient

/-- info: 'NumericalAdapters.FirstOrder.gamma_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.gamma_budget

/-- info: 'NumericalAdapters.FirstOrder.product_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.product_remainder

/-- info: 'NumericalAdapters.FirstOrder.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.execution

/-- info: 'NumericalAdapters.FirstOrder.precision_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.precision_unit

/-- info: 'NumericalAdapters.FirstOrder.precision_unit_le_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.precision_unit_le_base

/-- info: 'NumericalAdapters.FirstOrder.precision_count_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.precision_count_cap

/-- info: 'NumericalAdapters.FirstOrder.precision_unit_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.precision_unit_tendsto

/-- info: 'NumericalAdapters.FirstOrder.not_tendsto_zero_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.FirstOrder.not_tendsto_zero_of_lower
/-- info: 'FP.Adapters.FirstOrderTests.cap_is_material' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.FirstOrderTests.cap_is_material

/-- info: 'FP.Adapters.FirstOrderTests.two_formats_do_not_tend_to_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.FirstOrderTests.two_formats_do_not_tend_to_zero

/-- info: 'FP.Adapters.FirstOrderTests.binary32_family_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.FirstOrderTests.binary32_family_size

/-- info: 'NumericalAdapters.Statistics.normalized_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Statistics.normalized_relative

/-- info: 'NumericalAdapters.Statistics.normalized_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Statistics.normalized_mixed

/-- info: 'NumericalAdapters.Statistics.residual_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Statistics.residual_mixed

/-- info: 'NumericalAdapters.Statistics.second_moment_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Statistics.second_moment_of_bound

/-- info: 'NumericalAdapters.Statistics.absolute_mixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Statistics.absolute_mixed_bound

/-- info: 'NumericalAdapters.Statistics.relative_experiment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Statistics.relative_experiment

/-- info: 'NumericalAdapters.Statistics.mixed_absolute_experiment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Statistics.mixed_absolute_experiment

/-- info: 'NumericalAdapters.Statistics.mixed_normalized_experiment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Statistics.mixed_normalized_experiment

/-- info: 'NumericalAdapters.Statistics.decode_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Statistics.decode_error
/-- info: 'FP.Adapters.StatisticsTests.singleton_rounding_is_biased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.StatisticsTests.singleton_rounding_is_biased

/-- info: 'FP.Adapters.StatisticsTests.mixed_zero_requires_absolute_channel' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.StatisticsTests.mixed_zero_requires_absolute_channel

/-- info: 'NumericalAdapters.Elementary.selected_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Elementary.selected_error

/-- info: 'NumericalAdapters.Elementary.selected_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Elementary.selected_relative

/-- info: 'NumericalAdapters.Elementary.selected_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Elementary.selected_mixed

/-- info: 'NumericalAdapters.Elementary.provider_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Elementary.provider_error

/-- info: 'NumericalAdapters.Elementary.exp_log_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Elementary.exp_log_transfer

/-- info: 'NumericalAdapters.Elementary.post_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NumericalAdapters.Elementary.post_error

/-- info: 'FP.Adapters.ElementaryTests.mixed_exp_can_be_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ElementaryTests.mixed_exp_can_be_zero

/-- info: 'FP.Adapters.ElementaryTests.log_zero_requires_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ElementaryTests.log_zero_requires_domain

/-- info: 'FP.Adapters.ElementaryTests.product_order_changes_finiteness' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.ElementaryTests.product_order_changes_finiteness

/-- info: 'FP.Adapters.IEEECompletion.strong_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.strong_relative

/-- info: 'FP.Adapters.IEEECompletion.strong_noOverflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.strong_noOverflow

/-- info: 'FP.Adapters.IEEECompletion.round_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.round_relative

/-- info: 'FP.Adapters.IEEECompletion.binary_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.binary_relative

/-- info: 'FP.Adapters.IEEECompletion.divide_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.divide_relative

/-- info: 'FP.Adapters.IEEECompletion.sqrt_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.sqrt_relative

/-- info: 'FP.Adapters.IEEECompletion.add_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.add_zero

/-- info: 'FP.Adapters.IEEECompletion.round_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.round_agrees

/-- info: 'FP.Adapters.IEEECompletion.binary_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.binary_agrees

/-- info: 'FP.Adapters.IEEECompletion.decode_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.decode_representable

/-- info: 'FP.Adapters.IEEECompletion.binary_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.binary_rounding

/-- info: 'FP.Adapters.IEEECompletion.binary_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.binary_realizes

/-- info: 'FP.Adapters.IEEECompletion.binary_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.binary_mixed

/-- info: 'FP.Adapters.IEEECompletion.divide_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.divide_rounding

/-- info: 'FP.Adapters.IEEECompletion.divide_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.divide_realizes

/-- info: 'FP.Adapters.IEEECompletion.divide_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.divide_mixed

/-- info: 'FP.Adapters.IEEECompletion.sqrt_positive_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.sqrt_positive_realizes

/-- info: 'FP.Adapters.IEEECompletion.sqrt_zero_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.sqrt_zero_realizes

/-- info: 'FP.Adapters.IEEECompletion.binary32_package' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.binary32_package

/-- info: 'FP.Adapters.IEEECompletion.binary64_package' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletion.binary64_package

/-- info: 'FP.Adapters.IEEECompletionTests.exact_subnormal32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletionTests.exact_subnormal32

/-- info: 'FP.Adapters.IEEECompletionTests.underflow_is_not_global_completion32' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletionTests.underflow_is_not_global_completion32

/-- info: 'FP.Adapters.IEEECompletionTests.underflow_is_not_global_completion64' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletionTests.underflow_is_not_global_completion64

/-- info: 'FP.Adapters.IEEECompletionTests.both_signed_sqrt_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECompletionTests.both_signed_sqrt_zeros

/-- info: 'FP.Adapters.IEEENearest.represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearest.represents

/-- info: 'FP.Adapters.IEEENearest.rounded_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearest.rounded_nearest

/-- info: 'FP.Adapters.IEEENearest.run_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearest.run_nearest

/-- info: 'FP.Adapters.IEEENearest.any_choice_off_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearest.any_choice_off_ties

/-- info: 'FP.Adapters.IEEENearest.exact_all_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearest.exact_all_modes

/-- info: 'FP.Adapters.IEEENearestTests.normal_tie32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearestTests.normal_tie32

/-- info: 'FP.Adapters.IEEENearestTests.normal_tie64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearestTests.normal_tie64

/-- info: 'FP.Adapters.IEEENearestTests.signed_half_subnormal32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearestTests.signed_half_subnormal32

/-- info: 'FP.Adapters.IEEENearestTests.signed_half_subnormal64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearestTests.signed_half_subnormal64

/-- info: 'FP.Adapters.IEEENearestTests.midpoint_overflow32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearestTests.midpoint_overflow32

/-- info: 'FP.Adapters.IEEENearestTests.consumer32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearestTests.consumer32

/-- info: 'FP.Adapters.IEEENearestTests.consumer64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEENearestTests.consumer64

/-- info: 'FP.Adapters.IEEEModes.toIEEE_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.toIEEE_injective

/-- info: 'FP.Adapters.IEEEModes.not_nearestAway' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.not_nearestAway

/-- info: 'FP.Adapters.IEEEModes.half_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.half_envelope

/-- info: 'FP.Adapters.IEEEModes.nearest_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.nearest_error

/-- info: 'FP.Adapters.IEEEModes.mode_error_lt_quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.mode_error_lt_quantum

/-- info: 'FP.Adapters.IEEEModes.mixed_quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.mixed_quantum

/-- info: 'FP.Adapters.IEEEModes.normal_quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.normal_quantum

/-- info: 'FP.Adapters.IEEEModes.relative_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.relative_error

/-- info: 'FP.Adapters.IEEEModes.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.realizes

/-- info: 'FP.Adapters.IEEEModes.realizes_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.realizes_on

/-- info: 'FP.Adapters.IEEEModes.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.execution_mixed

/-- info: 'FP.Adapters.IEEEModes.execution_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.execution_relative

/-- info: 'FP.Adapters.IEEEModes.execution_directed_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModes.execution_directed_strict
/-- info: 'FP.Adapters.IEEEModesTests.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModesTests.mixed32

/-- info: 'FP.Adapters.IEEEModesTests.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModesTests.mixed64

/-- info: 'FP.Adapters.IEEEModesTests.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModesTests.relative32

/-- info: 'FP.Adapters.IEEEModesTests.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModesTests.relative64

/-- info: 'FP.Adapters.IEEEModesTests.half_subnormal32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModesTests.half_subnormal32

/-- info: 'FP.Adapters.IEEEModesTests.half_subnormal64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModesTests.half_subnormal64

/-- info: 'FP.Adapters.IEEEModesTests.subnormal_not_relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModesTests.subnormal_not_relative32

/-- info: 'FP.Adapters.IEEEModesTests.subnormal_not_relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModesTests.subnormal_not_relative64

/-- info: 'FP.Adapters.IEEEModesTests.signed_zero_all_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEModesTests.signed_zero_all_modes

/-- info: 'FP.Adapters.IEEEAddition.tiny_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAddition.tiny_exact

/-- info: 'FP.Adapters.IEEEAddition.tiny_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAddition.tiny_representable

/-- info: 'FP.Adapters.IEEEAddition.relative_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAddition.relative_profile

/-- info: 'FP.Adapters.IEEEAddition.mixed_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAddition.mixed_profile

/-- info: 'FP.Adapters.IEEEAddition.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAddition.realizes

/-- info: 'FP.Adapters.IEEEAddition.execution_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAddition.execution_relative

/-- info: 'FP.Adapters.IEEEAddition.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAddition.execution_mixed

/-- info: 'FP.Adapters.IEEEAddition.execution_tiny_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAddition.execution_tiny_exact

/-- info: 'FP.Adapters.IEEEAddition.execution_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAddition.execution_zero_left

/-- info: 'FP.Adapters.IEEEAddition.execution_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAddition.execution_zero_right

/-- info: 'FP.Adapters.IEEEAdditionTests.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.relative32

/-- info: 'FP.Adapters.IEEEAdditionTests.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.relative64

/-- info: 'FP.Adapters.IEEEAdditionTests.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.mixed32

/-- info: 'FP.Adapters.IEEEAdditionTests.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.mixed64

/-- info: 'FP.Adapters.IEEEAdditionTests.tiny32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.tiny32

/-- info: 'FP.Adapters.IEEEAdditionTests.tiny64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.tiny64

/-- info: 'FP.Adapters.IEEEAdditionTests.stored_zero32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.stored_zero32

/-- info: 'FP.Adapters.IEEEAdditionTests.stored_zero64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.stored_zero64

/-- info: 'FP.Adapters.IEEEAdditionTests.subnormal_words32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.subnormal_words32

/-- info: 'FP.Adapters.IEEEAdditionTests.subnormal_words64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.subnormal_words64

/-- info: 'FP.Adapters.IEEEAdditionTests.cancellation32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.cancellation32

/-- info: 'FP.Adapters.IEEEAdditionTests.cancellation64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.cancellation64

/-- info: 'FP.Adapters.IEEEAdditionTests.two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEAdditionTests.two_sided

/-- info: 'FP.Adapters.IEEESubtraction.relative_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtraction.relative_profile

/-- info: 'FP.Adapters.IEEESubtraction.mixed_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtraction.mixed_profile

/-- info: 'FP.Adapters.IEEESubtraction.tiny_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtraction.tiny_exact

/-- info: 'FP.Adapters.IEEESubtraction.tiny_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtraction.tiny_representable

/-- info: 'FP.Adapters.IEEESubtraction.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtraction.realizes

/-- info: 'FP.Adapters.IEEESubtraction.execution_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtraction.execution_relative

/-- info: 'FP.Adapters.IEEESubtraction.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtraction.execution_mixed

/-- info: 'FP.Adapters.IEEESubtraction.execution_tiny_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtraction.execution_tiny_exact

/-- info: 'FP.Adapters.IEEESubtraction.cancellation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtraction.cancellation_zero

/-- info: 'FP.Adapters.IEEESubtractionTests.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.relative32

/-- info: 'FP.Adapters.IEEESubtractionTests.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.mixed32

/-- info: 'FP.Adapters.IEEESubtractionTests.tiny32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.tiny32

/-- info: 'FP.Adapters.IEEESubtractionTests.zero32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.zero32

/-- info: 'FP.Adapters.IEEESubtractionTests.word_subnormal32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.word_subnormal32

/-- info: 'FP.Adapters.IEEESubtractionTests.normal_cancellation32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.normal_cancellation32

/-- info: 'FP.Adapters.IEEESubtractionTests.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.relative64

/-- info: 'FP.Adapters.IEEESubtractionTests.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.mixed64

/-- info: 'FP.Adapters.IEEESubtractionTests.tiny64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.tiny64

/-- info: 'FP.Adapters.IEEESubtractionTests.zero64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.zero64

/-- info: 'FP.Adapters.IEEESubtractionTests.word_subnormal64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.word_subnormal64

/-- info: 'FP.Adapters.IEEESubtractionTests.normal_cancellation64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.normal_cancellation64

/-- info: 'FP.Adapters.IEEESubtractionTests.two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESubtractionTests.two_sided

/-- info: 'FP.Adapters.IEEEMultiplication.rounding_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplication.rounding_relative

/-- info: 'FP.Adapters.IEEEMultiplication.rounding_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplication.rounding_strong

/-- info: 'FP.Adapters.IEEEMultiplication.rounding_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplication.rounding_mixed

/-- info: 'FP.Adapters.IEEEMultiplication.relative_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplication.relative_profile

/-- info: 'FP.Adapters.IEEEMultiplication.strong_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplication.strong_profile

/-- info: 'FP.Adapters.IEEEMultiplication.mixed_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplication.mixed_profile

/-- info: 'FP.Adapters.IEEEMultiplication.exact_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplication.exact_profile

/-- info: 'FP.Adapters.IEEEMultiplication.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplication.realizes

/-- info: 'FP.Adapters.IEEEMultiplication.execution_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplication.execution_relative

/-- info: 'FP.Adapters.IEEEMultiplication.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplication.execution_mixed

/-- info: 'FP.Adapters.IEEEMultiplication.execution_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplication.execution_exact

/-- info: 'FP.Adapters.IEEEMultiplicationTests.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.relative32

/-- info: 'FP.Adapters.IEEEMultiplicationTests.normal32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.normal32

/-- info: 'FP.Adapters.IEEEMultiplicationTests.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.mixed32

/-- info: 'FP.Adapters.IEEEMultiplicationTests.exact32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.exact32

/-- info: 'FP.Adapters.IEEEMultiplicationTests.normal_inputs_underflow32' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.normal_inputs_underflow32

/-- info: 'FP.Adapters.IEEEMultiplicationTests.underflow_not_relative32' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.underflow_not_relative32

/-- info: 'FP.Adapters.IEEEMultiplicationTests.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.relative64

/-- info: 'FP.Adapters.IEEEMultiplicationTests.normal64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.normal64

/-- info: 'FP.Adapters.IEEEMultiplicationTests.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.mixed64

/-- info: 'FP.Adapters.IEEEMultiplicationTests.exact64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.exact64

/-- info: 'FP.Adapters.IEEEMultiplicationTests.normal_inputs_underflow64' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.normal_inputs_underflow64

/-- info: 'FP.Adapters.IEEEMultiplicationTests.underflow_not_relative64' depends on axioms: [propext,  Classical.choice,  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEMultiplicationTests.underflow_not_relative64

/-- info: 'FP.Adapters.IEEEDivision.relative_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivision.relative_profile

/-- info: 'FP.Adapters.IEEEDivision.strong_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivision.strong_profile

/-- info: 'FP.Adapters.IEEEDivision.mixed_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivision.mixed_profile

/-- info: 'FP.Adapters.IEEEDivision.exact_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivision.exact_profile

/-- info: 'FP.Adapters.IEEEDivision.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivision.realizes

/-- info: 'FP.Adapters.IEEEDivision.execution_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivision.execution_relative

/-- info: 'FP.Adapters.IEEEDivision.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivision.execution_mixed

/-- info: 'FP.Adapters.IEEEDivision.execution_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivision.execution_exact

/-- info: 'FP.Adapters.IEEEDivision.execution_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivision.execution_zero

/-- info: 'FP.Adapters.IEEEDivisionTests.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivisionTests.relative32

/-- info: 'FP.Adapters.IEEEDivisionTests.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivisionTests.mixed32

/-- info: 'FP.Adapters.IEEEDivisionTests.exact32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivisionTests.exact32

/-- info: 'FP.Adapters.IEEEDivisionTests.zero32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivisionTests.zero32

/-- info: 'FP.Adapters.IEEEDivisionTests.normal_inputs_underflow32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivisionTests.normal_inputs_underflow32

/-- info: 'FP.Adapters.IEEEDivisionTests.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivisionTests.relative64

/-- info: 'FP.Adapters.IEEEDivisionTests.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivisionTests.mixed64

/-- info: 'FP.Adapters.IEEEDivisionTests.exact64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivisionTests.exact64

/-- info: 'FP.Adapters.IEEEDivisionTests.zero64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivisionTests.zero64

/-- info: 'FP.Adapters.IEEEDivisionTests.normal_inputs_underflow64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivisionTests.normal_inputs_underflow64

/-- info: 'FP.Adapters.IEEEDivisionTests.two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEEDivisionTests.two_sided

/-- info: 'FP.Adapters.IEEESquareRoot.relative_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRoot.relative_profile

/-- info: 'FP.Adapters.IEEESquareRoot.strong_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRoot.strong_profile

/-- info: 'FP.Adapters.IEEESquareRoot.mixed_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRoot.mixed_profile

/-- info: 'FP.Adapters.IEEESquareRoot.exact_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRoot.exact_profile

/-- info: 'FP.Adapters.IEEESquareRoot.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRoot.realizes

/-- info: 'FP.Adapters.IEEESquareRoot.execution_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRoot.execution_relative

/-- info: 'FP.Adapters.IEEESquareRoot.execution_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRoot.execution_mixed

/-- info: 'FP.Adapters.IEEESquareRoot.execution_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRoot.execution_exact

/-- info: 'FP.Adapters.IEEESquareRoot.execution_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRoot.execution_zero

/-- info: 'FP.Adapters.IEEESquareRoot.execution_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRoot.execution_normalization

/-- info: 'FP.Adapters.IEEESquareRootTests.relative32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.relative32

/-- info: 'FP.Adapters.IEEESquareRootTests.mixed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.mixed32

/-- info: 'FP.Adapters.IEEESquareRootTests.exact32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.exact32

/-- info: 'FP.Adapters.IEEESquareRootTests.zero32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.zero32

/-- info: 'FP.Adapters.IEEESquareRootTests.subnormal_input_normal32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.subnormal_input_normal32

/-- info: 'FP.Adapters.IEEESquareRootTests.signed_zero32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.signed_zero32

/-- info: 'FP.Adapters.IEEESquareRootTests.relative64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.relative64

/-- info: 'FP.Adapters.IEEESquareRootTests.mixed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.mixed64

/-- info: 'FP.Adapters.IEEESquareRootTests.exact64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.exact64

/-- info: 'FP.Adapters.IEEESquareRootTests.zero64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.zero64

/-- info: 'FP.Adapters.IEEESquareRootTests.subnormal_input_normal64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.subnormal_input_normal64

/-- info: 'FP.Adapters.IEEESquareRootTests.signed_zero64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.signed_zero64

/-- info: 'FP.Adapters.IEEESquareRootTests.normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEESquareRootTests.normalization

/-- info: 'FP.Adapters.IEEECorrelated.closed_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelated.closed_profile

/-- info: 'FP.Adapters.IEEECorrelated.relative_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelated.relative_slack

/-- info: 'FP.Adapters.IEEECorrelated.both_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelated.both_slack

/-- info: 'FP.Adapters.IEEECorrelated.strong_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelated.strong_profile

/-- info: 'FP.Adapters.IEEECorrelated.exact_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelated.exact_profile

/-- info: 'FP.Adapters.IEEECorrelated.binary_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelated.binary_closed

/-- info: 'FP.Adapters.IEEECorrelatedTests.closed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelatedTests.closed32

/-- info: 'FP.Adapters.IEEECorrelatedTests.strict_slack32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelatedTests.strict_slack32

/-- info: 'FP.Adapters.IEEECorrelatedTests.exact32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelatedTests.exact32

/-- info: 'FP.Adapters.IEEECorrelatedTests.native32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelatedTests.native32

/-- info: 'FP.Adapters.IEEECorrelatedTests.closed64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelatedTests.closed64

/-- info: 'FP.Adapters.IEEECorrelatedTests.strict_slack64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelatedTests.strict_slack64

/-- info: 'FP.Adapters.IEEECorrelatedTests.exact64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelatedTests.exact64

/-- info: 'FP.Adapters.IEEECorrelatedTests.native64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelatedTests.native64

/-- info: 'FP.Adapters.IEEECorrelatedTests.half_grid_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelatedTests.half_grid_closed

/-- info: 'FP.Adapters.IEEECorrelatedTests.half_grid_strict_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FP.Adapters.IEEECorrelatedTests.half_grid_strict_false

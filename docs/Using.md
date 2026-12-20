# Using FP in another project

FP is a Lake dependency. Its proofs become available through Lean imports;
the source files and this guide help people and agents find the right theorem.
Use the exact toolchain from `lean-toolchain` (currently Lean 4.33.1).

For backend-neutral algorithm proofs and FP/FloatLib bindings, see
[Reusing an abstract numerical-analysis proof](Adapters.md).

## A local project

For sibling directories `FP/` and `Analysis/`, put this in `Analysis/lakefile.toml`:

```toml
name = "Analysis"
version = "0.2.0"
defaultTargets = ["Analysis"]

[[require]]
name = "FP"
path = "../FP"

[[lean_lib]]
name = "Analysis"
```

Copy `FP/lean-toolchain` to `Analysis/lean-toolchain`, create `Analysis/Analysis.lean`,
and put `import FP` in it. In `Analysis/`, run:

```sh
lake update
lake exe cache get
lake build
```

Commit the resulting `lake-manifest.json`. Keep FP's mathlib revision when
adding dependencies; changing it is a toolchain/dependency migration that
requires rebuilding the proofs.

For a published copy, replace the local `path` with `git` and `rev` fields:

```toml
[[require]]
name = "FP"
git = "https://github.com/tunnellm/lean-ieee754.git"
rev = "v0.2.0"
```

This selects FP `v0.2.0`. Before the tag is available, use the local path above.
Commit the manifest produced by `lake update`
to retain the resolved commit and dependency revisions. To adopt another
version, use a published release tag or a full commit hash. To inspect
the public repository’s main branch, run

```sh
git ls-remote https://github.com/tunnellm/lean-ieee754.git refs/heads/main
```

Update the selected revision when adopting a reviewed newer version. Lake's
[dependency documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
explains both forms.

## Find the theorem you need

Names below are fully qualified. Importing the indicated module is sufficient.
Use `#check` or Lean's hover information for the exact hypotheses and result.

| Task | Import | Entry point |
| --- | --- | --- |
| Select a mode and result view | `FP.Adapters.Arithmetic` | `FP.Adapters.Arithmetic`, `atSite`, `RichBinding.apply`, `finiteOnly`. See the [mode and schedule guide](Adapters.md#select-rounding-and-observations). |
| Use the scoped binary software contract | `FP.Adapters.Version` | `FP.Adapters.Binding.conformance` covers binary32 and binary64. See [mixed-format FMA and sticky narrowing](../examples/consumer/Examples/Binding.lean). |
| Share proofs with word and flag reports | `NumericalAdapterCore` | `NumericalAdapters.ReportedOp.Supplier` selects an operation. See [nine proofs on two backends](../examples/adapters/portable/rich/README.md). |
| Prove bounds on rich executions | `FPAdapter` | `FP.Adapters.Selected.sum_bound`, `Dot.separate_bound`, `Dot.fused_bound`, `Horner.separate_bound`, `Horner.fused_bound`, `Mixed.bound` |
| Prove flag and projection agreement | `NumericalAdapters.Trajectory` | `Logged.Match.bind`, `fold`, `tree`, `branch`, `observe`, `finite` |
| Typed provider bindings | `FP.Adapters.Bindings` | `NumericalAdapters.FPBackend.Bindings` supplies `add`, `sub`, `mul`, `div`, `sqrt`, `fma` and `convert`. See [adapter guide](Adapters.md) for the portable interface and FloatLib. |
| Rich FP word and flag observations | `FP.Adapters.RichIEEE` | `reader` preserves IEEE classes, NaN payloads and zero signs. `encoding` recovers the original word from the datum. `operation` exposes the stored word and local exception flags and agrees with `Interchange.decode?` on the finite projection. |
| Typed casts and accumulation | `NumericalAdapters.MixedSum` | `transfer`, `bound`, `mixed`. Each input is converted before addition. The output conversion consumes the computed sum. |
| Explicit reduction schedules | `NumericalAdapters.TreeDot`, `NumericalAdapters.BlockDot` | `TreeDot.mixed` preserves the supplied leaves and binary tree. `BlockDot.decoded_execution` starts the outer accumulator with the first block. |
| Independently consumable neutral core | `NumericalAdapterCore` | [Lake package](../packages/numerical-adapters/README.md); mathlib-only dependency, canonical shared sources, checked on both pinned toolchains |
| Invariant-derived input and storage evidence | `NumericalAdapters.RangeInvariants` | `recurrence_evidence`, `affine_preserve`; the bounded example rounds the affine expression once, derives quantitative margins, and keeps exact subnormal/zero, no-flush and flag evidence separate |
| Per-site exact, relative and mixed composition | `NumericalAdapters.Heterogeneous` | `Evidence.toMixed`, `kernel_execution`, `fold_execution`; labelled suppliers retain each branch and floor at computed operands, with finite readback and local budgets |
| Neutral Horner analysis and execution | `NumericalAdapters.HornerExecution` | `HornerAnalysis.mixed_execution_gamma`, `relative_execution_gamma`; independent suppliers, separate multiply and add, retained residuals and gamma-size hypotheses |
| Fused Horner | `NumericalAdapters.FusedHorner` | [Binary32 example](../examples/consumer/Examples/FusedHorner.lean) of `mixed_execution_gamma` with one rounding per trailing coefficient |
| Interval-certified FMA fold | `NumericalAdapters.FusedRange` | `checkStep_sound`, `checkFold_sound`, `checked_execution_gamma` |
| Interval-certified FP software execution | `FP.Adapters.FusedRange` | `FP.Adapters.FusedHorner.checked_execution_gamma` for any valid interchange format |
| Typed postprocessing | `NumericalAdapters.Postprocess` | `compose`, `transfer`, `bound`, `affine_mixed` |
| Necessary error budgets for zero results | `NumericalAdapters.ZeroOutput` | `Providers.Binding.floor_of_zero`, `Providers.Binding.not_relative_of_zero` |
| Tridiagonal LU | `NumericalAdapters.Tridiagonal` | `lu_transfer` for guarded execution and `mixed_step_transfer` for the local defect |
| Guarded binary expression execution | `NumericalAdapters.Expression` | `Expression.transfer`, `audit`, `mixed`; supply the operation type and semantics, preserve the expression tree and guards on computed children |
| Backend-neutral error profiles | `NumericalAdapters.Profiles` | `NumericalAdapters.Profiles.MixedProfile.relative_of_separated`, `RelativeProfile.inverse`; exact/relative/mixed contracts use `NumericalAdapters.Error` and preserve per-site budgets |
| Conditional elementary-function providers | `NumericalAdapters.Elementary` | `selected_relative`, `selected_mixed`, `exp_log_transfer`; supply the elementary guarantee and visited domain/range guards, preserve the product stage |
| Conditional statistical error samples | `NumericalAdapters.Statistics` | `relative_experiment`, `mixed_normalized_experiment`, `second_moment_of_bound`; means and cross moments need a probability model, normalized mixed errors need denominator margins |
| Explicit first-order remainder coefficients | `NumericalAdapters.FirstOrder` | `gamma_capped_coefficient`, `gamma_budget`, `product_remainder`, `execution`; floors require separate domination, increasing-precision parameters do not certify arithmetic families |
| Compensated schedules and correction defects | `NumericalAdapters.Compensated` | `block_transfer`, `pair_fold_transfer`, `correction_mixed`, `fold_error_bound`; preserve correction orientation and visited guards, exactness and termination remain separate |
| Vector, matrix and complex budgets | `NumericalAdapters.Budgets` | `decoded_components`, `norm_one`, `norm_two`, `matrix_two_budget`, `complex_mixed_bound`; preserve per-component floors and norm/dimension factors |
| Reduction schedules and local budgets | `NumericalAdapters.Reduction` | `eval_transfer`, `local_error`, `sequentialDot_transfer`; preserve leaf order and initialization, budget rounded leaves and visited additions separately |
| One kernel with exact, relative and mixed profiles | `NumericalAdapters.ProfileKernel` | `exact_kernel`, `relative_kernel`, `mixed_kernel`; reuse the forward proof, two-sided magnitude bounds retain both floors, storage invariant can discharge the product guard |
| Cancellation-controlled lower bounds and invariants | `NumericalAdapters.LowerRange` | `sum_lower`, `separated_sub_lower`, `quotient_lower`, `normal_storage_of_lower`, `fold_storage_of_invariant`; require rounded feedback and per-site margins |
| Separate input, storage and underflow certificates | `NumericalAdapters.Normality` | `checkRoundingInput_sound`, `checkStorage_sound`, `relative_of_input_or_exact`, `UnderflowOn.checked`; exact subnormals, rounded zero and flag events remain distinct |
| Shared exact/stored interval and loop certificates | `NumericalAdapters.Range` | `checkSite_sound`, `checkDiv_sound`, `checkSqrt_sound`, `checkSumFold_sound`; retain additive budgets and destination cast limits, failed checks are inconclusive |
| Sequence, recurrence, tree and matrix-entry transfer | `NumericalAdapters.Schedule` | `Schedule.RefinesOn.sequence`, `finFold_transfer`, `recurrence_transfer`, `tree_transfer`, `matrix_entries`; preserve visited guards and operation order |
| Finite decoding projection and separate flag agreement | `NumericalAdapters.Outcomes` | `DecodeProjection.realizes`, `OutcomeAgreementOn.flags_equal`, `no_flags`; projected value agreement does not imply flag agreement |
| Guarded decisions, swaps and domain exits | `NumericalAdapters.Decisions` | `Decisions.On.branch_transfer`, `compareExchange`, `shortAnd`, `stop_iff`; representation retains any sign/class metadata needed by the predicate |
| Typed casts and composed rounding budgets | `FP.Adapters.Casts` | `Casts.RealizesOn.compose`, `exact`, `mixed_profile_compose`; source/destination decoders and both visited guards remain explicit |
| Single-rounding FMA and fused dot schedules | `FP.Adapters.Fused` | `Fused.execution_mixed`, `dot_transfer`, `countedDot_count`, `bounded_product_residual`; each fused step is one site, residual exactness requires representability |
| Representability-backed exact operations and correction | `FP.Adapters.ExactOperations` | `ExactOperations.subtraction`, `scaling`, `correction_exact_of_grid`, `execution`; include gradual underflow and prove per-site grid closure |
| Two-input perturbation and completion witnesses | `FP.Adapters.InputPerturbations` | `InputPerturbations.completed_add`, `execution_sub`; equal relative witnesses give two-input bounds, while arbitrary input perturbations do not imply exact cancellation |
| FP correlated nearest-even witnesses | `FP.Adapters.IEEECorrelated` | `closed_profile`, `both_slack`, `exact_profile`, `binary_closed`; retain disjoint branches, strict budget slack and per-site upper guards |
| Correlated strict/closed underflow witnesses | `FP.Adapters.Correlated` | `CorrelatedProfile.execution`, `CorrelatedWitness.strict_both_of_slack`; retain disjoint witnesses and half-grid endpoint conditions |
| Computed-denominator and inverse-factor transfer | `FP.Adapters.ComputedError` | `ComputedError.execution_from_forward`, `execution_from_inverse`, `factor_of_inverse`; generic budget is `u/(1-u)`, sharp budget needs its own supplier |
| Square-root profiles and normalization bounds | `FP.Adapters.SquareRoot` | `SquareRoot.model_sqrt`, `execution_mixed`, `normalization_denominator_of_sq`; exact zero and normal-result threshold are separate |
| Quotient profiles and denominator transport | `FP.Adapters.Division` | `Division.model_div`, `execution_mixed`, `mixed_quotient_transport`; nonzero, quotient range and quantitative denominator bounds stay separate |
| Rounded product profiles | `FP.Adapters.Multiplication` | `Multiplication.model_mul`, `execution_relative`, `execution_mixed`; rounding guard applies to the exact product |
| Cancellation-sensitive subtraction profiles | `FP.Adapters.Subtraction` | `Subtraction.relative_profile`, `cancellation_zero`, `execution_mixed`; operand normality does not bound a difference away from zero |
| Exact-small-grid addition profiles | `FP.Adapters.Addition` | `Addition.relative_profile`, `zero_left`, `execution_mixed`; small-grid closure and normal bounds are separate obligations |
| Four-mode guarded quantum budgets | `NumericalAdapters.Modes` | `ModeQuantumOn.execution`, `relative_bound`; nearest-even uses half a quantum, directed modes one quantum |
| Finite nearest relations and selector policies | `NumericalAdapters.Nearest` | `FiniteNearestAdapter.transfer`, `selected_off_ties`, `selected_of_policy`; correspondence, finite guards and tie evidence stay explicit |
| FP nearest-even product profiles | `FP.Adapters.IEEEMultiplication` | `relative_profile`, `strong_profile`, `mixed_profile`, `execution_exact`; exact-product guards and retained underflow term |
| FP nearest-even quotient profiles | `FP.Adapters.IEEEDivision` | `strong_profile`, `mixed_profile`, `execution_exact`; nonzero denominator and quotient range are separate |
| FP nearest-even square-root profiles | `FP.Adapters.IEEESquareRoot` | `strong_profile`, `mixed_profile`, `execution_zero`, `execution_normalization`; nonnegative input, finite rounding and denominator lower bounds stay explicit |
| Stored FP nearest-even subtraction | `FP.Adapters.IEEESubtraction` | `relative_profile`, `execution_relative`, `execution_tiny_exact`, `cancellation_zero`; pulls back addition laws through exact negation |
| Stored FP nearest-even addition | `FP.Adapters.IEEEAddition` | `relative_profile`, `execution_relative`, `execution_tiny_exact`; subnormal operands allowed, exact lattice branch and finite upper guard |
| Concrete FP four-mode suppliers | `FP.Adapters.IEEEModes` | `mixed_quantum`, `normal_quantum`, `execution_mixed`, `execution_relative`; explicit mode, finite upper guard and retained underflow term |
| Concrete FP nearest-even suppliers | `FP.Adapters.IEEENearest` | `represents`, `run_nearest`, `any_choice_off_ties`; includes zero/subnormals, excludes overflow, preserves selector tie conditions |
| IEEE nearest-even scalar adapters | `FP.Adapters.IEEE` | `FP.Adapters.binary32_mixed_adapter`, `FP.Adapters.binary64_relative_adapter` |
| Binary and Higham format coordinates | `NumericalAdapters.BinaryParameters` | `NumericalAdapters.BinaryParameters.higham_maxFinite`, `NumericalAdapters.BinaryParameters.binary64_constants` |
| FP format and hypothesis-profile instances | `FP.Adapters.Parameters` | `FP.Adapters.formatParameters_safe`, `FP.Adapters.binary32_parameterized_mixed`, `FP.Adapters.binary64_parameterized_relative` |
| Per-site exact, relative, mixed and inverse profiles | `FP.Adapters.Profiles` | `FP.Adapters.MixedProfile.relative_of_separated`, `FP.Adapters.RelativeProfile.inverse` |
| FP completion with IEEE agreement | `FP.Adapters.IEEECompletion` | `binary_realizes`, `divide_realizes`, `sqrt_positive_realizes`, `binary_mixed`; relative completion needs normal or exact-result evidence, mixed execution retains underflow |
| Guarded completion for total analysis models | `FP.Adapters.Completion` | `FP.Adapters.relativeCompletion_error`, `FP.Adapters.zeroLeftAddition_agrees` |
| Gamma size guards and precision caps | `FP.Adapters.Accumulation` | `FP.Adapters.gamma_le_of_size_cap`, `NumericalAdapters.BinaryParameters.count_valid_iff` |
| Zero-or-normal affine rounding inputs | `FP.Range.AffineRelative` | `FP.Range.checkZeroOrNormal_sound`, `FP.Range.checkAffineRelative_sound` |
| Separately rounded affine vector ranges | `FP.Range.Affine` | `FP.Range.checkAffine_sound`, `FP.Range.checkAffineVector_sound` |
| Ordered fold invariants and transfer | `NumericalAdapters.Fold` | `NumericalAdapters.foldGuards_of_invariant`, `NumericalAdapters.foldl_transfer` |
| Concrete Horner execution | `FP.Adapters.Horner.execution_refines`, `mixed_execution_gamma`, `relative_execution_gamma` | Finite coefficient decoding, visited site guards, and explicit gamma-size condition; separate multiply then add |
| Binary32/64 Horner consumers | `FP.Adapters.HornerIEEE.binary32_mixed`, `binary64_mixed`, `binary32_relative_domain`, `binary64_relative_domain` | Mixed bounds retain underflow; relative bounds use the coefficient/argument invariant in `FP.Range.HornerDomain` |
| Separate multiply/add Horner bounds | `FP.Adapters.Horner` | `FP.Adapters.Horner.relative_gamma_bound`, `FP.Adapters.Horner.mixed_polynomial_gamma`, `FP.Adapters.Horner.polynomial_degree_le` |
| Bounded Horner domain, including a zero argument | `FP.Range.HornerDomain` | `FP.Range.HornerDomain.binary32_domain`, `FP.Range.HornerDomain.binary64_domain` |
| Guarded scalar execution transfer | `NumericalAdapters.Scalar` | `NumericalAdapters.RealizesOn.transfer_mulAdd` |
| Exact stored representations and container lifts | `NumericalAdapters.Representation` | `NumericalAdapters.storeFunction_rep`, `NumericalAdapters.storeMatrix_rep`, `NumericalAdapters.storeComplex_rep` |
| Relative or mixed scalar contracts | `FP.Adapters.Scalar` | `FP.Adapters.RelativeContracts.mulAdd_witness`, `FP.Adapters.MixedContracts.mulAdd_bound` |
| Traditional dot-product backward stability | `FP.InnerProduct` | `FP.traditional_innerProduct_backward` |
| Forward error from a mixed backward bound | `FP.MixedBackward` | `FP.MixedBackwardStable.forward` |
| Sequential or pairwise summation | `FP.IEEE.Software.TotalReductionBounds` | `FP.IEEE.Software.sequentialSum_mixed_of_certificate`, `FP.IEEE.Software.pairwiseSum_mixed_of_certificate` |
| IEEE dot-product accuracy with a range certificate | `FP.IEEE.Software.TotalReductionBounds` | `FP.IEEE.Software.dot_mixed_of_certificate` |
| Compensated summation accuracy | `FP.IEEE.Software.CompensatedRangeCorollaries` | `FP.IEEE.Software.compensatedSum_of_range_certificate` |
| Compensated dot-product accuracy | `FP.IEEE.Software.CompensatedRangeCorollaries` | `FP.IEEE.Software.compensatedDot_of_range_certificate` |
| Division error | `FP.IEEE.Software.Division` | `FP.IEEE.Software.mixedDiv_even_mixed_error` |
| Square-root error | `FP.IEEE.Software.Sqrt` | `FP.IEEE.Software.mixedSqrt_even_mixed_error` |
| Outward-rounded finite intervals | `FP.IEEE.Software.Intervals` | `FP.IEEE.Software.enclose_sound` |

The [downstream example package](../examples/consumer/README.md) demonstrates
actual theorem applications, including proofs for every input in a domain.

For detailed statements and qualifications, use the references for
[arithmetic](Arithmetic.md), [reductions](Reductions.md),
[compensation](Compensated.md), and [proof foundations](Foundations.md).

## Read and write floating-point text

With `import FP`, open `FP.IEEE` and `FP.IEEE.Software`. Use
`parseDecimal32 .nearestEven "-0.125"` or `parseHex64 .towardPositive "0x1.8p-1"`.
Both return an optional result. Malformed input and oversized NaN payloads
return `none`. Range exceptions instead produce a word with local flags.
Each parser consumes the entire string. Both accept signed infinities,
quiet NaNs and signaling NaNs, with optional unsigned decimal payloads
in parentheses for NaNs.

* `formatDecimal32 mode 9 w` requests nine significant decimal digits.
  `parse_formatDecimal32` and `parse_formatDecimal64` recover every finite
  word at 9 and 17 digits respectively, or more, when each direction
  uses either nearest mode. The word can round-trip even when a conversion
  raises inexact.
* `formatHex64 mode none w` emits an exact hexadecimal representation.
  `formatHex_exact` recovers the finite word with clear flags for every
  pair of modes. `some n` requests exactly `n` hexadecimal digits after
  the point. Rounding can carry into a leading 2.
* The two formatters above emit signaling NaNs as `snan(payload)` with clear flags.
  Parsing that text preserves sign and payload, quiets the result and
  raises invalid.
* For basic NaN text use `formatDecimalBasic32` or `formatHexBasic64`.
  Both formats have both functions. These emit bare `nan` and `snan`
  with the original sign. Reading restores a zero payload and signals
  invalid only for `snan`. See [binding details](Binding.md).

## Give a new agent this context

Place the following in the consuming project's `AGENTS.md`, adjusting the
dependency path for a local checkout or `.lake/packages/FP` for a Git dependency:

```markdown
This project uses the FP Lean library for floating-point error analysis.
Its source is at ../FP. Start with ../FP/docs/Using.md and ../FP/README.md.
Read the relevant topical reference linked there and ../FP/IEEE754Coverage.md
before adding floating-point models or error lemmas.
Search existing declarations and check their types in Lean; reuse the library
through imports. Use Lean MCP when available to check theorem applications.

Keep the chosen format, rounding mode, evaluation order, and algorithm explicit.
Discharge finite/range hypotheses or use the executable interval certificates.
Preserve underflow terms and any gamma-bound size assumptions. A failed range
certificate does not establish that the computation overflows.

Do not add sorry, admit, custom axioms, or native_decide to establish results.
State any remaining algorithm assumptions explicitly. Check the resulting
theorems and their axiom dependencies. Run lake build in this project.
```

## Build an algorithm-level proof

First describe the mathematical algorithm and its precise floating-point
evaluation schedule, including the format, rounding mode, and operation order.
Relate the stored values to the mathematical inputs through decoding.

Apply scalar and reduction theorems to obtain local error bounds. Combine
those bounds using the vector, matrix, or recurrence structure of the algorithm.
Prove the required range conditions, nonzero denominators, and size hypotheses;
use an executable certificate where a suitable checker is available.

For proofs that permit gradual underflow, use mixed absolute/relative bounds.
Pure relative results have stronger hypotheses. Keep these conditions explicit
in the final theorem so that it can be applied to any computation satisfying
the specified operation contracts and evaluation schedule.

A standalone two-backend Horner example, with pinned build commands and both
error profiles, is described in [the adapter consumer guide](../examples/adapters/horner/README.md).

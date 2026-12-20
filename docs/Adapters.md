# Use an abstract proof with floating-point operations

## Pick the import

| Your proof needs | Import | Lake dependency |
| --- | --- | --- |
| A portable algorithm theorem | `NumericalAdapterCore` | [numerical-adapters](../packages/numerical-adapters/README.md) |
| FP word operations | `FPAdapter` | [fp-numerical-adapter](../packages/fp-adapter/README.md) |
| FloatLib operations | `FloatLibNumericalAdapter` | [floatlib-numerical-adapter](../packages/floatlib-adapter/README.md) |
| The FP library including its suppliers | `FP` | [FP](Using.md) |

Use one backend per binding project. The same analysis source works on the two
pinned Lean versions. For a smaller import choose a module directly, such as
`NumericalAdapters.Casts`, `NumericalAdapters.Reduction` or
`NumericalAdapters.Statistics`. The modules of the neutral package use mathlib.
The namespaces `FP.ReductionTree` and `FP.Range` preserve existing names.

## Select rounding and observations

Use `FP.Adapters.Arithmetic` for a new FP proof. Choose the destination
format and rounding mode once. The seven fields are `add`, `sub`, `mul`,
`div`, `sqrt`, `fma`, and `convert S` for source format `S`.

```lean
import FP.Adapters.Arithmetic
open FP.IEEE FP.Adapters NumericalAdapters

noncomputable def upward : Arithmetic fp32 := ⟨.towardPositive⟩

example (a b : fp32.Word) :
    (upward.add.apply (a,b)).finiteOnly =
      fp32.decode? (upward.add.finiteOnly.run (a,b)) :=
  upward.finite_add a b
```

* `upward.add.apply (a,b)` returns an `Outcome`. Its `word` can feed another
  site. Its `observed` field distinguishes normal, subnormal, signed zero,
  infinity and NaN. For FP the NaN carries its sign, signaling bit and payload.
  `flags` is a local report. `none` means the supplier lacks that evidence.
* To pass a rich result `r` to a unary site, use
  `upward.sqrt.operation.resume r`. It feeds `r.word` forward and combines
  the two flag reports. Use `Logged.bind` when order, repeated or shared
  sites, or a branch matters. `Logged.finish` includes incoming flags.
  Extracting just the word does not carry the earlier flags.
* `r.finiteOnly` returns `Option ℝ` from the same execution. Both zeros
  project to zero. Infinity and NaN project to `none`. A finite value may
  still have raised overflow through saturation. An exceptional intermediate
  does not automatically terminate a raw execution.
* `upward.add.finiteOnly` opts into the existing `Providers.Binary` proof
  interface. An existing `Providers.Binding` stays usable on its own.
  `Binding.withReader` adds a proved observation and leaves flags unknown.
  A supplier can use `Unit` for unavailable payloads.
* For per-site choices, pass a `ModePlan` to `Arithmetic.atSite`. Use
  `ModePlan.set` to override a uniform plan. A partial supplier uses
  `ModeProvider.lookup`, which returns `none` on unsupported selectors.
  The [downstream selector example](../examples/consumer/Examples/Selected.lean)
  switches all seven fields and demonstrates both views.

| Supplier | Verified selectors | Result evidence |
| --- | --- | --- |
| FP `Arithmetic` | `nearestEven`, `nearestAway`, `towardZero`, `towardPositive`, `towardNegative` | Raw word, class, NaN details, signed zero, five flags and guarded numerical profiles |
| Legacy FP `FPBackend.Bindings` | Nearest-even | Guarded finite decoding and numerical profiles |
| [FloatLib rich adapter](../packages/floatlib-adapter/Supplier.md) | Nearest-even and three directed modes. Nearest-away is rejected. | Raw word, class, signed zero, NaN details, all five flags and same-execution finite projection. Guarded numerical profiles use nearest-even. |
| [Rational grid](../examples/adapters/portable/grid/shared/GridProof.lean) | Downward FMA | Rational storage, finite projection and reader, no flag evidence |

### Check a supplier's evidence

For a supplier that reports all exceptions, implement
[`ReportedOp`](../NumericalAdapters/ReportedOp.lean) with a reader and
one function from the site inputs to a word and a complete flag set.
`op.record i s` emits the execution at site `i`. By `ReportedOp.observed`,
reading this one-event log gives exactly `op.rich.apply s`. Supply
`op.Refines spec` to justify the output relation and exception predicates.
Use `ReportedOp.Supplier` when the evidence depends on rounding mode.
Its `lookup` returns `none` for unsupported requests and `selected`
connects each mode in a supported plan to its result and event evidence.

Attach `op.Profile rep` when you have a numerical theorem for that
execution. The `binding` field's finite view uses the very same word.
`Profile.transfer` applies a separately proved error bound within its
domain. Suppliers with partial numerical coverage can expose additional
modes for raw execution without promising the same bounds in every mode.
Use `ReportedOp.numerical`, `bitwise` and `same_flags` independently.
See the [mode and equivalence examples](../NumericalAdapters/ReportedOpTests.lean).

For FP, import [ReportedIEEE](../FP/Adapters/ReportedIEEE.lean). For example,
`(ReportedIEEE.binary fp32 .add).supplier` supports all five modes.
The `mixed`, `div`, `fma`, `sqrt` and `convert` families take explicit source
and destination formats. `Family.selected` recovers the software word, flags,
finite projection and reader laws. The flags are unique across results allowed
by the reference relation. Use `Family.profile` with a matching `Selected.Site`
and a proof of execution equality to reuse its domain and range guards.
See the [FP examples](../FP/Adapters/ReportedIEEETests.lean).

For a new supplier, derive the reader's finite projection with
`Observation.Reader.ofLaws`. Use `Classifies` and `SignAgrees` to recover
the sign of zero and infinity. A NaN needs separate evidence for kind and
payload. `SelectsNaNOn.result` combines the selected operand, quieting,
result sign and payload transfer at the same guarded site. To compare
actual storage with a reference encoding, prove `Encoding.Agrees`.
The [counterexamples](../NumericalAdapters/ObservationLawsTests.lean)
show how these obligations can fail independently.

`Reports flags expected` means the supplier has a report and each of the
five signals is set exactly when its reference predicate holds.
`RichOp.ReportsOn.thenOp` checks the second operation's guard on the word
returned by the first. For a saved environment, `Reports.restore` selects
which signals to restore and keeps the others unchanged.

Use `Logged.ReportsTrace` to attach independent conditions to successive
occurrences of a site. Its `branch` theorem uses only the chosen continuation.
Its `finish` theorem identifies the incoming flags and the executed
occurrences that account for a raised signal. See the
[repeated-site example](../NumericalAdapters/FlagLawsTests.lean).

### Choose a proof for the actual schedule

`FP.Adapters.Selected.Site.total` gives the total word and flag specification.
For the numerical result, supply operand representation and the guard on the
actual exact argument. Use `Site.mixed` with gradual underflow,
`Site.relative` at zero or above the normal lower margin, and
`Site.exact_value` for representable results. `ModeProfile.u` and
`ModeProfile.eta` are the format unit roundoff and half the least subnormal
for the two nearest modes. The directed budgets double both quantities.
The range obligation uses `Spec.OverflowWithMode` for the selected mode.

| Proof | Import or example | What the theorem retains |
| --- | --- | --- |
| Sequential and tree sums | `FP.Adapters.SelectedSum` | First-leaf start for nonempty sequential sums, explicit padding, tree-local budget and visited flags |
| Dot products | `FP.Adapters.SelectedDot` | Zero seed, separate product and addition or one FMA, distinct guards and additive terms |
| Horner | `FP.Adapters.SelectedHorner` | Input intervals, one or two roundings per coefficient, corresponding gamma size hypothesis and residual |
| Mixed sum | `FP.Adapters.SelectedMixed` | Exact binary32 widening, binary64 accumulation and the computed input to final narrowing |
| Triangular solve | [SelectedSolve](../examples/adapters/portable/triangular/fp/SelectedSolve.lean) | Masked products, computed pivots, matrix-level outcome and backward error under loop and size guards |

Horner's rational checker uses the selected budgets and a conservative
strict magnitude threshold of `2^emax` for all modes. Each successful
check implies the mode-specific range guard. Failure leaves the question
open. Changing evaluation order requires the matching transfer theorem.

### Additional certificates

* `Bracket` in `NumericalAdapters.Faithful` measures spacing between
  neighboring endpoints. Exact inputs have coincident endpoints.
  `FP.Adapters.IEEEFaithful` proves all five modes choose an endpoint.
  A correctly rounded site gives no general correctly rounded algorithm.
* `NumericalAdapters.Enclosure` computes rational corner bounds, including
  signed products and division with an interval excluding zero.
  `FP.Adapters.Directed.supplier` rounds outward and rejects overflow.
* `NumericalAdapters.Safety` checks individual properties of recorded
  sites. `FP.Adapters.Selected.Safety` records actual software operations.
  Finite, free of a particular flag, free of subnormal results and free of
  nonzero-to-zero rounding are independent checks. These are trace checks,
  with no claim about a hardware flush mode.
* `NumericalAdapters.Outcome` separates `Numerical`, `Bitwise` and
  `SameFlags` in `NumericalAdapters.Equivalence`. `Agreement.resume`
  requires both continuations to preserve the chosen raw and payload
  relations. `Selected.same_binary` compares same-format mixed and direct
  operations on finite inputs, including their flags.

## Write a proof against a contract

This complete Lean example proves that the stored result of any supplied
conversion has a mixed error bound. The input and output types can differ.

```lean
import NumericalAdapterCore

open NumericalAdapters

example {A B : Type*} {src : A → Option ℝ} {dst : B → Option ℝ}
    (p : Providers.Cast src dst) {u e : ℝ}
    (law : Profiles.MixedProfile id p.model p.guard (fun _ => u) (fun _ => e))
    {a : A} {x : ℝ} (ha : src a = some x) (hg : p.guard x) :
    ∃ y, dst (p.run a) = some y ∧ Error.MixedError u e x y :=
  p.transfer law ha hg
```

For FP, supply `FPBackend.Bindings.convert fp64 fp32` and
`FPBackend.Bindings.convert_mixed fp64 fp32` with `FP.IEEE` open.
For FloatLib, supply `FloatLibBackend.Bindings.convert src dst hdst`
and `FloatLibBackend.Bindings.convert_mixed src dst hdst` where
`hdst : dst.isIEEE = true`. The destination sets the error budget.
`convert_relative` and `convert_exact` apply to the corresponding restricted
guards. See [FP](../NumericalAdapters/FPBindingTests.lean) and
[FloatLib](../packages/floatlib-adapter/BindingsTests.lean) for checked calls.

For an entire algorithm, the [mixed sum example](../examples/consumer/Examples/MixedSum.lean)
converts each input, adds it to the current accumulator, then converts the
final computed sum. `MixedSum.transfer` proves decoding agreement.
`MixedSum.mixed` propagates conversion and addition errors along exact prefixes
and applies the last conversion to the computed accumulator. A caller with its
own accumulation theorem can use `Casts.RealizesOn.finish` directly.

## Certify a fused loop from input bounds

For Horner evaluation with one FMA per trailing coefficient,
`FusedRange.checkFold p X S coeffs` computes an output interval from the
argument interval, the leading coefficient interval and the remaining
coefficient intervals in execution order. It bounds the exact fused
expression before charging one rounding allowance. Reuse the resulting
interval for the next accumulator. A return value of `none` leaves the
range question open.

Use `FusedRange.checked_execution_gamma` with a ternary supplier, a mixed
profile at the parameters in `p`, and a proof that the strict threshold
implies the supplier's guard. Supply decoded inputs, their enclosures,
a successful check and the gamma size condition. The conclusion gives
decoding, final containment and the polynomial error bound together.

For nearest-even FP software operations, the
[interchange theorem](../FP/Adapters/FusedRange.lean)
`FP.Adapters.FusedHorner.checked_execution_gamma` supplies the rounding
law and derives the rational parameters from the word format with
`FP.Range.Params.ofFormat`. It works with both `fp32` and `fp64`.

* [Binary32 quadratic](../examples/consumer/Examples/FusedHorner.lean)
  proves the certificate once for all arguments and coefficients of
  magnitude at most one. The proof uses `decide +kernel` on rational
  intervals. It needs no intermediate guard from the caller.
* [Integer rounding on rational inputs](../examples/adapters/portable/grid/README.md)
  uses the same theorem with a different representation, rounding rule and
  error budget. This standalone package shows how to supply your own operations.

## Compose a computed result with another operation

Use `Postprocess.compose first next` when the second operation reads the
first stored result. Its guard checks `next.guard (first.model x)`.
`Postprocess.bound` needs a gain bounding how much the exact second
operation changes between the exact and rounded first results.
`Postprocess.affine_mixed` supplies the resulting mixed profile for
`a * y + b`, including the effect of translation under cancellation.
The [scaled example](../examples/adapters/portable/grid/shared/GridProof.lean)
changes the output type from rationals to integers.

For a nonzero exact value `x` decoded after rounding as zero, a mixed
budget needs at least `(1 - u) * |x|` of absolute allowance.
`Providers.Binding.floor_of_zero` gives this lower bound, and
`Providers.Binding.not_relative_of_zero` rules out a relative profile
with `u < 1` when the guard admits that site.
[Binary32 and binary64 regressions](../FP/Adapters/ZeroOutputTests.lean)
check the zero result, inexact and underflow flags on normal inputs.

## Establish the algorithm's domain

Start with the [triangular-solve example](../examples/adapters/portable/triangular/README.md).
Its mathematical proof and domain proof are shared unchanged by FP and FloatLib,
with binary32 and binary64 entry points. It proves a backward-error result from
local arithmetic laws; it does not assume the final error bound.

1. **Keep the analysis independent of storage.** Import `NumericalAdapterCore`
   in the shared proof. State the rounding contracts, evaluation order, input
   domain, and mathematical hypotheses that the theorem actually needs.
2. **Choose operation suppliers in a binding file.** Depend on the
   [FP adapter](../packages/fp-adapter/README.md) or
   [FloatLib adapter](../packages/floatlib-adapter/README.md). Request individual
   `Providers.Binary`, `Unary`, `Ternary`, or `Cast` bindings. Each supplies a
   selected operation, its mathematical rounding function, a guard, and a proof
   of finite decoding. Request its error profile separately.
3. **Prove guards along the computed execution.** Initialize an invariant,
   prove that rounded steps preserve it, then extract each visited site's
   range and domain conditions. Include cancellation, casts, zero cases, and
   computed division denominators. Normal input values alone do not establish
   normal intermediates.
4. **Apply the shared analysis and transfer.** Use the suppliers' rounding laws
   and the invariant-derived guards. `Instantiation.transfer_theorem` separates
   the abstract contract, input domain, and execution interpretation. More
   specific kernels already combine these steps; reuse them when their
   evaluation schedule matches.

`Expression.relational_transfer` composes operation rules over represented
scalars, vectors, matrices, or recursive blocks. Its guards refer to the
computed operands of the same expression, preserving the operation order.

For example, the triangular bindings expose `mixed32`, `mixed64`, `relative32`,
and `relative64` in `Demo.lean`. The mixed entry points accept arbitrary stored
2×2 upper-triangular matrices and right-hand sides whose decodings satisfy the
stated bounded domain. The relative entry points additionally require an
explicit separation condition on the off-diagonal entry. Their shared domain
proof derives the operation ranges, nonzero pivots, and gamma-size condition.

Run `lake build` in `examples/adapters/portable/triangular/fp/`, then in
`examples/adapters/portable/triangular/floatlib/`. Use each directory's pinned
Lean version, and build different pins sequentially: they currently share the
canonical core's build cache. `abstract/` checks the shared proof without
installing either floating-point backend.

## Check what the supplier guarantees

The legacy finite bindings select nearest-even. For a binary arithmetic
result, FMA or conversion, FP uses an open overflow threshold and FloatLib
uses a closed maximum-finite bound. To reuse one domain argument, show that
its envelope suffices for each supplier. A failed guard leaves the execution
unproved. Division also needs a nonzero computed divisor. Square root needs
a nonnegative input and the supplier's range evidence.

`Option ℝ` cannot distinguish zero signs or transport NaN payloads and
exception flags. Use the rich API above or prove `OutcomeAgreementOn` explicitly.
Legacy `FourMode` covers nearest-even and the three directed modes. `Mode` also includes nearest-away. A new selector
needs a matching execution proof, even when both selectors are nearest at ties.

Choose the strength the algorithm can justify. Exact results imply relative
contracts. Relative contracts can be used with a nonnegative additive allowance.
A mixed contract with a positive floor cannot establish the same pure-relative
conclusion without additional work. A proved nonzero lower margin can instead
convert that floor to a larger relative budget `u + eta/margin`; any gamma-size
condition must then hold for that budget. At zero, use a separate exact branch.
Exact representable subnormals may satisfy an exact profile.

For an abstract library requiring a global relative law, guarded completion can
supply an analysis function and prove agreement at visited sites. Preserve any
explicit selector or witness-agreement requirements. Completion does not prove
global IEEE relative rounding, inverse-error laws, statistical assumptions,
conditioning estimates, or nonbreakdown.
If a source theorem also requires nominal inverse error, supply its sharp local
law independently; `Completion.zeroLeftAddition_inverse` completes that law
without inflating its budget. A forward law alone gives only `u/(1-u)`.

| Needed rule | Start here |
| --- | --- |
| Independent operation bindings and profiles | `Providers`, `Profiles`, `ProfileStrengthening`, `Heterogeneous` |
| Mixed-precision sums and final rounding | `MixedSum.mixed`, `Casts.RealizesOn.finish` |
| Explicitly grouped products and sums | `TreeDot.transfer`, `TreeDot.mixed` |
| First-product dots within blocks and first-block accumulation | `BlockDot.decoded_execution`, `BlockDot.OuterGuards` |
| Ordered reductions and fixed trees | `Reduction.eval_transfer`, `Reduction.local_error`, `Schedule.tree_transfer` |
| Selectors, modes and outcomes | `Nearest`, `Modes`, `Outcomes` |
| Dot, norm, and normalization | `SequentialDot`, `VectorKernels`, `ComponentBudgets` |
| Division, casts, computed denominators | `Division`, `SquareRoot`, `Casts`, `ComputedError`, `Correlated` |
| Conditioned system perturbations from an action error | `ConditionedSystems` |
| Invariants and finite loops | `RangeInvariants`, `Schedule`, `StateError` |
| Copying, blocks, and recursive circuits | `StateUpdates`, `DependentSchedule`, `SiteComposition`, `Circuit` |
| Decisions and supplied execution witnesses | `Selection`, `FirstStop`, `Replay` |
| Contract completion and theorem application | `Completion`, `Instantiation` |

### Shared proofs with operation reports

The [rich consumer](../examples/adapters/portable/rich/README.md) builds
the same nine proofs with FP and FloatLib. Use `Selection` for a supported
reported operation and `Operation` to attach its guarded numerical profile.
Each algorithm still accepts only the operations it executes.

[ReportedHorner](../NumericalAdapters/ReportedHorner.lean) accepts the
certified operations returned by `supplier.supply`. Use `separate mul add`
for two sites per trailing coefficient and `fused fma` for one. Both
produce a [ReportedSchedule](../NumericalAdapters/ReportedSchedule.lean).
Its `log` holds the result word and ordered events. The `valid` proof
relates each event to the supplier's predicate on that invocation.
`finish` includes incoming sticky flags even for an empty coefficient list.
Use `separate_bound` or `fused_bound` with matching profiles, decoded inputs,
per-step guards and the schedule's size inequality for a numerical result.

Choose the Horner theorem that matches the loop. For `n` trailing coefficients,
`HornerAnalysis.mixed_execution_gamma` uses separate multiply and add guards
and requires `2 * n * u < 1`. The [binary32 FMA example](../examples/consumer/Examples/FusedHorner.lean)
uses `FusedHorner.mixed_execution_gamma` with `n * u < 1`. At each computed
prefix, guard the single fused expression `acc * x + c`. Both mixed bounds
retain an underflow residual. Count executed steps even with leading zeros.

[ReportedSum](../NumericalAdapters/ReportedSum.lean) starts a nonempty
sequential sum with the first leaf. A tree visits the left subtree before
the right. [ReportedDot](../NumericalAdapters/ReportedDot.lean) starts
sequential chains at the supplied zero. Use `separate_gamma` for a product
followed by an addition, with `2 * n * u < 1`, and `fused_bound` for one
FMA per pair, with `n * u < 1`. Both retain underflow terms. For a tree
of rounded products use `tree_bound`. Its budget counts repeated leaves
and additions according to the supplied tree.

[ReportedMixed.run](../NumericalAdapters/ReportedMixed.lean) widens each input,
adds it to the running accumulator and narrows once, even on empty input.
For binary32 inputs and a binary64 accumulator, pass `ReportedIEEE.widen`
(FP) or `FloatLibBackend.Rich.widen` (FloatLib) to `ReportedMixed.bound`.
Each proves exact decoding and clear local flags for every finite input
in every supported mode. Supply the addition and narrowing profiles separately.
The final range guard applies to the computed accumulator, which can differ
from the exact sum. Without numerical guards, the ordered log and sticky
flag theorem still apply, including for exceptional inputs.

[ReportedTriangular](../NumericalAdapters/ReportedTriangular.lean) runs
upper triangular back substitution in reverse row order. Choose whether
masked columns execute with zero or are skipped. A skipped operation
raises no flags. Executing a product with zero can still raise invalid
on an infinite operand. Each recorded visit retains its operands and word.
[TriangularAnalysis](../NumericalAdapters/TriangularAnalysis.lean) checks
division against the actual numerator and supplied nonzero pivot.
`backward` bounds matrix and right-hand-side perturbations with
`(2 * n + 2) * u < 1` and keeps a residual for underflow and any
difference between the pivot and the diagonal. `relative_backward`
removes this residual for diagonal pivots under relative site contracts.

For tridiagonal LU, `Tridiagonal.lu_transfer` follows division, multiplication
and subtraction with a nonzero previous computed pivot. Use
`Tridiagonal.mixed_step_transfer` for a local defect bound. A global stability
result needs additional reasoning about the sequence of pivots.

Use [TreeDot](../NumericalAdapters/TreeDot.lean) for a dot product with separate
products and a fixed addition tree. The exact target is the sum over the leaf
list. Repeated indices contribute once per occurrence. For an ordinary dot
prove that the leaves cover the intended indices once. Explicit zero nodes
have no multiplication or leaf error. Every internal addition is charged,
including additions to a zero node. A sequential proof cannot be substituted
without an agreement theorem.

Preserve formats, rounding modes, and the actual arithmetic schedule. A
multiply followed by add has two rounding sites; FMA has one. First-product
and zero-seeded dots are different schedules. Retain local underflow residuals
when accumulating error with `StateError`; linear accumulation requires the
corresponding gain bounds. A failed range certificate does not prove overflow.
See [Using.md](Using.md) for the wider theorem map and
[IEEE754Coverage.md](../IEEE754Coverage.md) for the specification scope.

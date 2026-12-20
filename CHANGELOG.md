# Changelog

## 0.2.0

- Added the [scoped binary32 and binary64 software contract](IEEE754Coverage.md)
  and its proof, `FP.Adapters.Binding.conformance`. This includes integer
  conversions, remainder, scaling, exponent operations, ordering, neighboring
  values, decimal and hexadecimal text, edition queries and sticky flags.
  Independent review of the written-standard mapping remains open.
- Added a [pinned SoftFloat comparison](tests/softfloat/README.md) of
  result words and local flags, including checks for both NaN policies.
- Built [nine shared numerical proofs](examples/adapters/portable/rich/README.md)
  with word and exception reports from FP and FloatLib. FloatLib supports
  four rounding directions and explicitly rejects nearest-away.

- Added selectable deterministic arithmetic for binary32 and binary64,
  including nearest-away, with per-site overrides and guarded error profiles.
- Added rich observations, signed zeros, NaN classification and payloads,
  ordered flags, explicit finite projection and a bridge to finite bindings.
- Proved schedule-specific results for sums, dot products, Horner,
  mixed-precision accumulation and the portable triangular solve.
- Added per-site faithful rounding, outward interval operations, independent
  safety checks and separate numerical, bitwise and flag comparisons.
- Retained the previous nearest-even entry points. See the
  [migration guide](docs/Adapters.md#select-rounding-and-observations).

## 0.1.0 — 2026-09-15

Initial research release of the FP numerical-analysis toolkit for Lean 4.33.1.
The mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`; transitive
dependency revisions are recorded in `lake-manifest.json`.

- Traditional relative and mixed-error models, with backward/forward bounds
  for dot products and sequential/pairwise summation.
- Explicit binary32/binary64 interchange representations and executable
  integer/rational reference arithmetic, with formal result/flag refinement
  for add, subtract, multiply, divide, FMA, and square root.
- Gradual-underflow-aware nearest-even numerical bounds and rational interval
  certificates that discharge intermediate range conditions.
- TwoSum and TwoProduct results, compensated summation and Dot2 analysis,
  and domain certificates for compensated accuracy and enclosures.
- Optional finite/nonoverflow bridges to Lean's native floating-point logical
  model, principal-theorem axiom guards, and kernel-checked boundary examples.
- A public import aggregate, downstream examples, and reuse/contribution guides.

The 0.1.0 release covered part of the binary software interface. The current
scope and review limits appear in [IEEE754Coverage.md](IEEE754Coverage.md).
The API may change before 1.0. Pin a release commit for reproducible downstream proofs.

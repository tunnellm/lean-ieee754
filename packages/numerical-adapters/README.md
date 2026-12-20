# Numerical adapters core

This Lake package provides mathematical contracts and execution-transfer rules
for numerical-analysis proofs. Its only dependency is mathlib. The FP and
FloatLib operation suppliers are separate packages.

Use `import NumericalAdapterCore` for the public core, or import a specific
`NumericalAdapters` module listed in this package's Lake configuration. The
canonical sources live at the repository root; this package compiles them
directly.

From another Lake project:

```toml
[[require]]
name = "numerical-adapters"
path = "/path/to/checkout/packages/numerical-adapters"
```

Use Lean 4.33.1 with the package's pinned mathlib version. A consumer on Lean
4.34.0 can declare its own mathlib dependency at
`5ed2965256430c3649e86755f9576b54eca72435`; the same core source is checked on
both pins.

The core retains finite decoding, operation guards, evaluation order, local
underflow allowances and gamma-size hypotheses. Exact and relative sites have
zero additive allowance; a mixed bound needs a valid positive separation
margin before it yields relative error. Input normality, stored normality,
no-flush properties and exception flags are separate obligations.

For a first proof, follow the [adapter guide](../../docs/Adapters.md).
`NumericalAdapterCore` includes the analysis modules from `NumericalAdapters`
and the typed providers, execution rules and kernels. You can use
`MixedSum` for a conversion before every addition and one output conversion,
`BlockDot` for ordered two-level reductions, and `Outcomes` for separate
observable agreement. The Lake package uses the repository's root sources,
so keep the checkout layout intact.

# FP numerical adapter

Use `import FPAdapter` after declaring a dependency on this Lake package:

```toml
[[require]]
name = "fp-numerical-adapter"
path = "/path/to/checkout/packages/fp-adapter"
```

The package depends on the neutral core and FP, with the existing Lean 4.33.1
and mathlib pin. It shares the canonical repository sources.

## Selected operations

Choose `FP.Adapters.Arithmetic fp32` or `FP.Adapters.Arithmetic fp64`
with any of the five deterministic modes. Each operation exposes the raw
word, rich classification and local flags through `apply`. Use
`finiteOnly` to project the result or to get a finite proof provider.
See [mode selection and schedules](../../docs/Adapters.md#select-rounding-and-observations)
for site guards, mixed budgets, accumulation and examples.

## Legacy finite bindings

`NumericalAdapters.FPBackend` exposes `Add`, `Sub`, `Mul`, `Div`,
`Sqrt` and `FMA` suppliers, their exact/relative/mixed profiles, and finite
execution refinement. These entrypoints select nearest-even rounding.
`binary32` and `binary64` supply the corresponding interchange formats.

`NumericalAdapters.FPBackend.Bindings` packages each operation as a neutral
provider: `add`, `sub`, `mul`, `div`, `sqrt`, `fma`, `convert`. Each has a `_mixed`
law; `relative` and `exact` refine its guard for the corresponding `_relative`
and `_exact` laws, while keeping the stored execution unchanged.

For separate multiplication and addition, use `nearestEvenExecution`,
`nearestEvenModel`, and either `noOverflowGuards` with
`nearestEven_mixed_contracts`, or `safeGuards` with
`nearestEven_relative_contracts`. Supply the resulting contracts to the core
kernel, fold, or Horner theorem. FMA has a separate single-rounding contract.

The guards remain explicit. Relative multiplication/division/sqrt/FMA profiles
require their stated zero/normal or exactness evidence. Stored addition and
subtraction have stronger operation-specific relative profiles, including
exact tiny results. Mixed profiles retain the additive underflow allowance.
The refinement concerns decoded values of FP's specified word operations.

## Cross-format conversion

Use `Bindings.convert S D` with the source and destination formats.
Both interchange formats must be valid. The exact input magnitude must be strictly below the destination overflow threshold.
`convert_mixed` uses the destination unit roundoff and additive floor.
`convert_relative` and `convert_exact` need the stronger site evidence.
See the [shared proof](../../docs/Adapters.md) for how to apply the provider.

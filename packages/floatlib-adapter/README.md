# FloatLib numerical adapter

Use `import FloatLibNumericalAdapter` after declaring this dependency:

```toml
[[require]]
name = "floatlib-numerical-adapter"
path = "/path/to/checkout/packages/floatlib-adapter"
```

The package uses the neutral core and pinned FloatLib revision
`7fc753899afed9562018fe09f336403b179eedbd`, with Lean 4.34.0 and its mathlib
pin. Its arithmetic comes from FloatLib.
See the [supplier audit](Supplier.md) for status-bearing operations,
rounding support and differences in NaN handling.

`NumericalAdapters.FloatLibBackend` exposes `Add`, `Sub`, `Mul`, `Div`,
`Sqrt`, and `FMA` exact/relative/mixed profiles and finite execution
refinement. These entrypoints use nearest-even rounding. `binary32` and
`binary64` select the formats.

`NumericalAdapters.FloatLibBackend.Bindings` supplies individual neutral
providers (`add`, `sub`, `mul`, `div`, `sqrt`, `fma`, `convert`) and their `_mixed` laws.
Use `relative` or `exact` with the matching `_relative` or `_exact` law to
refine the guard while preserving the stored execution.

Use `execution`, `model`, `rangeGuards`, `realizes` and
`mixed_contracts` to supply a separately rounded multiply/add kernel or fold.
Use `relativeGuards`, `relative_realizes` and `relative_contracts` for the
zero-or-normal relative profile. Individual operation profiles also accept
native representability evidence through `Strong`. FMA uses a separate
single-rounding contract.

Native binary operation sites use a conservative closed maxFinite bound;
division also requires a nonzero denominator, and square root a nonnegative
input. Mixed profiles retain `Model.underflowErrorAt`. The relative add/sub
entrypoints here require the declared normal-or-exact condition; they do not
claim FP's stronger stored-operand tiny-addition profile automatically.

## Word and status results

`NumericalAdapters.FloatLibBackend.Rich` provides `binary`, `sqrt`, `fma`
and `convert`. Choose a supported direction with `Family.run` for the
executable word and local flags. Use `Family.supplier.lookup` for a neutral
mode request. Nearest-away returns `none`. The other four directions include
the word and flag proof. `Family.selected` connects these results to
the reader and finite projection for a site in a mode plan.

`binaryProfile`, `sqrtProfile`, `fmaProfile` and `castProfile` connect
nearest-even reports to the guarded bindings below. Directed numerical
bounds require additional profiles. See [supplier laws](Supplier.md)
and [examples](ReportedTests.lean).

## Cross-format conversion

Use `Bindings.convert src dst hdst` with the source and destination formats.
Supply `hdst : dst.isIEEE = true` and an input magnitude at most the destination maximum finite value.
`convert_mixed` uses the destination unit roundoff and additive floor.
`convert_relative` and `convert_exact` need the stronger site evidence.
See the [shared proof](../../docs/Adapters.md) for how to apply the provider.

# Choose an example

Start with the [rational rounding example](adapters/portable/grid/README.md).
It defines executable arithmetic, proves its rounding law, and uses that law
to bound polynomial evaluation. The [triangular solve](adapters/portable/triangular/README.md)
shows how to prove a result before choosing any arithmetic implementation.

Both projects use the local numerical adapters and mathlib. From the
repository root, build them with the core's pinned Lean version.

```sh
python3 scripts/check_adapters.py --core-only
```

To work directly in Lean, run `lake build` in either
[grid/lean433](adapters/portable/grid/lean433) or
[triangular/abstract](adapters/portable/triangular/abstract).
Their Lake dependencies require neither FP nor FloatLib.

## Using a concrete floating-point implementation

The [FP consumer](consumer/README.md) uses the public FP package. Its
[quadratic example](consumer/Examples/FusedHorner.lean) proves an error
bound from input ranges with one fused multiply-add per step.

The portable examples share their algorithm proofs between implementations.
Choose the `fp` directory for local IEEE arithmetic. Only the `floatlib`
directories require the external FloatLib package.

| Shared proof | Computation |
| --- | --- |
| [Words and flags](adapters/portable/rich/README.md) | Nine proofs for sums, dot products, Horner, mixed accumulation and a triangular solve |
| [Horner](adapters/portable/horner/shared/HornerProof.lean) | Separate multiplication and addition |
| [Affine](adapters/portable/affine/shared/AffineProof.lean) | Affine evaluation with explicit arithmetic contracts |
| [Triangular solve](adapters/portable/triangular/shared/TriangularProof.lean) | Backward error for a descending solve |

See the [adapter guide](../docs/Adapters.md) for writing your own supplier.

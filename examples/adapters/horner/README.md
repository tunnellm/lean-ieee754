# Horner adapters: FP and FloatLib

This case study evaluates a polynomial with a separately rounded multiply,
then add, at each Horner step. A single abstract error proof is instantiated
for binary32 and binary64 in two backends.

Generate the standalone consumers from this repository:

```sh
python3 examples/adapters/horner/package.py --out /tmp/horner-consumers
cd /tmp/horner-consumers/fp
lake update
lake exe cache get
lake build
cd ../floatlib
lake update
lake exe cache get
lake build
```

The exporter requires a new output directory. The generated projects include
only the required source closure, licenses, a source-hash index, and this guide.
Each has its own toolchain and pinned dependencies: FP uses Lean 4.33.1;
FloatLib uses Lean 4.34.0. They do not require a common dependency version.
For an existing pinned checkout, the exporter also accepts
`--local-fp-mathlib PATH` and `--local-floatlib PATH`; it checks their revisions.

Each project builds `Consumer.lean` from the same demo checked in the portable
example. Import `Consumer` and use `PortableHornerFP` on FP or
`PortableHornerFloatLib` on FloatLib. Both expose `mixed32`, `mixed64`,
`relative32`, `relative64`, `hybrid32` and `hybrid64`. The shared analysis
is in `HornerProof.lean`.

The demos use a leading coefficient and at most five trailing coefficients
in [1,2], in descending order, with argument zero or in [1/2,1].
The operation count is twice the trailing list length. The gamma bound
requires `2 * length * u < 1`. Mixed results retain additive underflow errors.
For another input domain use `NumericalAdapters.HornerAnalysis` and prove
the guards at each computed intermediate. A fused Horner step has one rounding site and requires its own proof.

The demo checks axiom dependencies of its major results. It establishes
finite decoded values of specified operations. No hardware or compiler
correspondence is implied.

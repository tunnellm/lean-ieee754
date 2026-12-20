# Portable numerical-analysis examples

The shared proofs use only `NumericalAdapterCore` and other shared proof files.
Each example has Lake consumers for FP and FloatLib, with binary32/64 specializations.

- [Words and flags](rich/README.md) combines guarded numerical bounds with
  exception reports for nine schedules and exercises supplier-specific
  special values, missing evidence and unsupported modes.
- [Horner proof](horner/shared/HornerProof.lean): separate multiply/add rounding,
  coefficients and leading value in [1,2], argument zero or in [1/2,1], at most
  five steps. Initialization and preservation derive visited guards. Relative,
  mixed and margin-based bounds reuse the same polynomial analysis; a labelled
  zero-argument execution also retains exact/relative/mixed evidence per site.
- [Affine proof](affine/shared/AffineProof.lean): one rounding of `s/2 + 2` per
  step, with states in [1,6]. The mixed error stays below `2*(5*u + eta)` for any
  iteration count; the relative specialization gives `10*u`. Each rounding
  input and stored output has a proved positive margin.
- [Triangular solve](triangular/README.md): a descending solve with separate
  dot/subtract/divide operations. An arbitrary-dimension backward-error proof
  is instantiated on a bounded 2×2 domain. The mixed theorem retains an absolute
  residual; a stronger separation condition gives an exact perturbed system
  through the relative profile.

Run `lake build` in each example's `fp/` or `floatlib/` directory.
The FP consumers pin Lean 4.33.1; FloatLib pins 4.34.0.
They share proof source files and depend on the declared backend packages.
The `packagesDir` settings share dependency caches within the checkout; omit
them to give a copied consumer its own cache.
Build different pins sequentially because they currently share the canonical
core's build cache. From the repository root, `python3 scripts/check_adapters.py`
checks source sharing and dependency boundaries, builds all eight consumers, and
checks the neutral regression and axiom guards at both pins.

The Horner `quarter32/64` and `eighth32/64` entrypoints use proved separation
margins of 1/4 and 1/8. Their relative budgets are `u + 4*eta` and `u + 8*eta`;
the gamma-size hypothesis uses the chosen budget. These are consequences of a
mixed contract on the stated domain.

The affine bindings take stored constants together with proofs that they decode
to 1/2 and 2, plus an initial value in [1,6]. Coefficient/input decoding remains
explicit throughout. These are quantified domain theorems.

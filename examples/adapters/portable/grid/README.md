# A rounding backend using only the numerical adapters and mathlib

[Grid.lean](shared/Grid.lean) implements a fused multiply-add on rationals.
It floors the exact expression once. For example, multiplying 1/2 by 3/2
and adding 1/2 gives 1 after rounding. Flooring the product before adding
would give 0. The kernel checks the stored computation.

The supplier guarantees a mixed profile with relative coefficient zero and
absolute allowance one on the domain where the exact expression has magnitude
below 64. The output stage maps a rational to an integer by flooring
`y / 2 + 1 / 4` and has its own guard on the computed input.

[GridProof.lean](shared/GridProof.lean) applies the package to two problems.

* `Grid.evaluate` uses a rational interval certificate for the polynomial
  with coefficients 1, 1/2 and −1 in descending order. For every rational
  input with magnitude at most 2, the final result lies in [−9, 7] and
  has absolute error at most `|x| + 1`.
* `Grid.scaled` feeds one fused result to the integer output stage. The
  scale factor halves the first error allowance, so the combined absolute
  bound is 3/2.

Both Lake projects build the same sources. Run these commands sequentially
from this directory because the two toolchains share the core build cache.

```sh
(cd lean433 && lake build)
(cd lean434 && lake build)
```

# Differential checks against Berkeley SoftFloat

Run from the repository root on Linux x86-64 with the pinned Lean toolchain,
GCC, GNU Make and coreutils, curl, unzip, and Python 3.10 or later.

```sh
lake build FP FP.Verification fp
sh tests/softfloat/run.sh
```

The oracle is John Hauser's January 2018 [SoftFloat Release 3e archive](https://www.jhauser.us/arithmetic/SoftFloat-3e.zip).
The script verifies SHA-256
`21130ce885d35c1fe73fc1e1bf2244178167e05c6747cad5f450cc991714c746`
before extraction. It uses the release's `Linux-x86_64-GCC` make target with
`8086-SSE` specialization, `SOFTFLOAT_FAST_INT64`, `INLINE_LEVEL=5`,
`SOFTFLOAT_FAST_DIV32TO16`, `SOFTFLOAT_FAST_DIV64TO32`, and `-O2`.
The option for round to odd is disabled. Source, build artifacts, and corpus
files live in a temporary directory. On failure the script reports the
directory and preserves the available input and outputs.

## Coverage

The operands are integer representations of raw interchange words. The
drivers call FP's Lean software operations and the C library directly.
Each row configures nearest-even, nearest-away, toward zero, toward positive,
or toward negative, using SoftFloat's named constants. For remainder and the
predicates, the selected mode has no effect. SoftFloat detects tininess after
rounding. The harness includes values near the boundary where the result
word can round up to the minimum normal while the unbounded-exponent,
precision-rounded value is still tiny.
For example, in binary32 nearest-even, both
`fma(minSubnormal, -1/2, minNormal)` and
`fma(minSubnormal, -1/4, minNormal)` return `0x00800000`.
The first raises underflow and inexact, and the second raises only inexact.

| Family | Cases in binary32 and binary64 |
| --- | --- |
| Arithmetic | Same-format addition, subtraction, multiplication, division, square root, fused multiply-add and IEEE remainder |
| Float casts | Binary32 → binary64, binary64 → binary32 |
| Integral rounding | With and without reporting inexact |
| Integer conversions | Both directions for signed and unsigned 32- and 64-bit words, float-to-integer with and without reporting inexact |
| Comparisons | Quiet and signaling equality, less-than, and less-or-equal, plus the signaling-NaN query |

Toward-zero integer conversion uses SoftFloat's explicit-mode entry points.
Its separate `_r_minMag` entry points are alternate interfaces for that mode.

The corpus crosses signed zeros, subnormal endpoints, normal neighbors,
small finite values, maximum finite values, signed infinities and NaNs
pairwise. FMA has a separate ternary cross-product for exceptional cases
and directed cases for one-rounding cancellation, tininess and overflow.
Targeted cases exercise halfway points, narrowing boundaries, exact
subnormals, rounded signed zeros, and integer range boundaries. A fixed
SplitMix64 sequence supplements the curated cases with reproducible
full-width words. The report prints the corpus SHA-256 and results by
format and mode.

## Comparisons and policy

Both drivers return a word and a local five-bit mask. The mask is inexact
`0x01`, underflow `0x02`, overflow `0x04`, divide-by-zero `0x08`,
and invalid `0x10`. SoftFloat's mask is reset for each row. The comparator
checks mask equality on every case, including invalid conversions, NaN
arithmetic, and quiet and signaling predicates. Signed zeros, infinities,
ordinary integer results, Boolean results, and floating-point casts are
checked bit for bit. The casts include NaN sign, quieting and high-bit
payload alignment.

`softfloat_flag_infinite` is SoftFloat's name for the divide-by-zero bit.

For other NaN results, the checker verifies each side's raw word against
its own policy. FP chooses the first signaling NaN, otherwise the first
quiet NaN, and sets the quiet bit. SoftFloat 3e's 8086-SSE propagation
prefers a left NaN over a right NaN on a pair. In FMA it combines the
NaN from the multiplicands with the addend in that order, and an invalid
zero-times-infinity product supplies the default NaN on the left.
FP uses a positive default quiet NaN and 8086-SSE uses a negative default
quiet NaN. The comparison checks the selected sign and payload as well as
quieting.

For invalid float-to-integer conversions FP returns zero for a NaN,
otherwise the endpoint in the direction of the input's sign. The 8086-SSE
specialization returns the signed minimum or unsigned maximum. Both
expected integer words are checked explicitly.

## Recorded run

On Linux x86-64 with Lean 4.33.1, GCC 13.3.0 and Python 3.12.3,
`sh tests/softfloat/run.sh` checked 170,540 cases with zero unexplained
mismatches. Each mode had 16,945 binary32 and 17,163 binary64 cases
across 29 operation variants. Both formats exercised all five flags.
There were 163,340 identical results, 3,260 NaN word differences
and 3,940 invalid integer word differences. Every differing word matched
its implementation's documented policy and all flag masks agreed.
The corpus SHA-256 was
`2fe9a9899c6fe71caecd1504564b7fcecbb32805e1c514f6971118cd129d0f31`.

## Scope limits

SoftFloat 3e exposes no direct binary32/binary64 entry points for FP's
heterogeneous single-rounding arithmetic, identity casts, remaining
comparison predicates, or the independent operations for sign manipulation,
classification beyond the signaling-NaN query, neighboring values,
`scaleB`, `logB`, `totalOrder`, and `totalOrderMag`. Text parsing and
formatting, other integer widths, and other binary and decimal formats are
outside this comparison. FP's environment and sticky/flag-group composition
are checked by Lean theorems. The harness exercises local masks for isolated
operations. Its finite corpus provides execution evidence for the specific
revision, specialization, and cases above.

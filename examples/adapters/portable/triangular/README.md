# A shared triangular-solve proof

The same abstract proof is compiled with FP and FloatLib, for binary32 and
binary64. Each backend has mixed and relative entry points:
`mixed32`, `mixed64`, `relative32`, and `relative64` in its `Demo.lean`.

Run `lake build` in `fp/` or `floatlib/` with that directory's pinned toolchain.
Build the backends sequentially: the canonical core sources currently share a
build directory across toolchain versions. `abstract/` builds the mathematical
proof and its regression/axiom checks without either backend.

`shared/TriangularProof.lean` defines a descending triangular solve for arbitrary
dimension. Each row uses a zero-seeded masked dot with separate product and
accumulator rounding, then one subtraction and one division. It proves guarded
representation transfer and componentwise matrix/RHS backward stability from
local rounding laws. The bound uses `gamma u (2*n+2)` with `(2*n+2)*u < 1`.
The mixed result retains a separate absolute row residual, including the
pivot-scaled division error. The relative result yields an exact perturbed
system. No final accuracy conclusion is assumed as a binding premise.

`shared/TriangularDomain.lean` specializes the domain proof to two rows. The
matrix is upper triangular, both diagonal and RHS entries lie in `[1,2]`, and
the off-diagonal lies in `[-1/4,0]`. With exact rounding of zero and budgets at
most `1/1000`, it derives every visited rounding input's upper range, nonzero
pivots, and the gamma-size condition. Tiny nonzero off-diagonal entries are
allowed in the mixed result.

The relative result additionally requires that off-diagonal to be zero or at
most `-1/16`. Every visited exact rounding input is then proved to be zero or
have magnitude at least `1/256`. The bindings establish the original relative
rounding budget on those sites; they do not discard a mixed underflow term.

The backend `Demo.lean` files supply the four requested operation providers,
finite decoding, format bounds and rounding laws. Both compile the identical
shared analysis and domain files through Lake `srcDir`; neither copies or
rewrites those proofs. Input matrices and RHS values are arbitrary stored
values whose decodings satisfy the stated domain, rather than a list of
concrete numerical test cases.

These are numerical value theorems for the selected backend operations. They
do not establish hardware execution or constitute an independent IEEE audit.

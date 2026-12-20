"""Build a raw-word corpus, run both drivers, and check words and local flags."""

from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
from pathlib import Path
import subprocess
import sys


MODES = ("even", "away", "zero", "up", "down")
BINARY = ("add", "sub", "mul", "div", "rem")
PREDICATES = ("eq", "eq-sig", "lt", "lt-sig", "le", "le-sig")
UNARY = ("sqrt", "round", "round-exact", "cast", "is-signaling")
INTEGER_TYPES = ("i32", "i64", "u32", "u64")
INVALID = 16


@dataclass(frozen=True)
class Format:
    width: int
    fraction: int

    @property
    def sign(self):
        return 1 << (self.width - 1)

    @property
    def quiet(self):
        return 1 << (self.fraction - 1)

    @property
    def infinity(self):
        return self.sign - (1 << self.fraction)

    @property
    def bias(self):
        return self.infinity >> (self.fraction + 1)

    def power(self, exp):
        """Raw word for a positive, normal power of two."""
        assert 0 < exp + self.bias < self.infinity >> self.fraction
        return (exp + self.bias) << self.fraction

    def is_nan(self, word):
        return (word & (self.sign - 1)) > self.infinity

    def is_signaling(self, word):
        return self.is_nan(word) and not word & self.quiet


FORMATS = {32: Format(32, 23), 64: Format(64, 52)}


@dataclass(frozen=True)
class Case:
    width: int
    op: str
    mode: str
    words: tuple

    def line(self):
        operands = (*self.words, *(0,) * (3 - len(self.words)))
        return " ".join(map(str, (self.width, self.op, self.mode, *operands)))

    def __str__(self):
        return " ".join((str(self.width), self.op, self.mode, *(hex(x) for x in self.words)))


def random_words(width):
    """SplitMix64 with explicit wrapping; independent of Python's PRNG."""
    mask = (1 << 64) - 1
    state = 0xF10A7C0DE ^ width
    while True:
        state = (state + 0x9E3779B97F4A7C15) & mask
        word = (state ^ (state >> 30)) * 0xBF58476D1CE4E5B9 & mask
        word = (word ^ (word >> 27)) * 0x94D049BB133111EB & mask
        yield (word ^ (word >> 31)) & ((1 << width) - 1)


def integer_sources(ty):
    width = int(ty[1:])
    mask = (1 << width) - 1
    powers = (1 << p for p in (23, 24, 25, 31, 32, 52, 53, 54, 63, 64))
    return sorted({(s * (p + d)) & mask for s in (-1, 1)
                   for p in (0, *powers) for d in (-2, -1, 0, 1, 2)})


def cast_boundaries():
    """Binary64 inputs on and around binary32 conversion boundaries."""
    f = FORMATS[64]
    centers = (
        f.power(-150),  # halfway between zero and the least subnormal
        f.power(-149),
        f.power(-126) - (1 << 29),  # midpoint between subnormal and normal
        f.power(-126) - (1 << 28),  # midpoint in the unbounded-exponent format
        f.power(-126),
        f.power(0) + (1 << 28),  # midpoint between one and its successor
        f.power(128) - (1 << 29),  # max finite binary32
        f.power(128) - (1 << 28),  # nearest overflow midpoint
        f.power(128),  # directed overflow boundary
    )
    boundaries = [(word + delta) | sign for word, delta, sign in
                  product(centers, (-1, 0, 1), (0, f.sign))]
    # Payload bits on both sides of the binary32 truncation point.
    for quiet, payload, sign in product((0, f.quiet), (1, (1 << 29) | 1), (0, f.sign)):
        boundaries.append(f.infinity | quiet | payload | sign)
    return boundaries


def cases_for(f):
    one = f.power(0)
    half = f.power(-1)
    quarter = f.power(-2)
    two = f.power(1)
    normal = 1 << f.fraction
    inf = f.infinity
    qnan = inf | f.quiet | 3
    snan = inf | 5
    signs = (0, f.sign)
    palette = (0, 1, 2, normal - 1, normal, normal + 1, half, one - 1, one, one + 1,
               one + (normal >> 1), two, two + (normal >> 2), inf - 1, inf, qnan, snan)
    words = [w | sign for w, sign in product(palette, signs)]
    # Signed/unsigned conversion limits, with neighbors on either side.
    integer_limits = [(center + d) | sign for center, d, sign in
                      product((half, *(f.power(e) for e in (31, 32, 63, 64))), (-1, 0, 1), signs)]
    # In binary64 these include half-steps that cross the integer bounds.
    if f.width == 64:
        integer_limits += [(f.power(e) - (1 << (52 - e)) + d) | sign
                           for e, d, sign in product((31, 32), (-1, 0, 1), signs)]
    rng = random_words(f.width)
    random_triples = [tuple(next(rng) for _ in range(3)) for _ in range(96)]
    random_inputs = [a for a, _, _ in random_triples]
    pairs = [(a, b) for a, b, _ in random_triples]
    # Half-ULP ties on both sides of a binade, an upper midpoint, and tiny rounding.
    for sign in signs:
        pairs += [(a | sign, b) for a, b in (
            (one, f.power(-f.fraction - 1)), (one + 1, f.power(-f.fraction - 1)),
            (one, f.power(-f.fraction - 2)), (inf - 1, f.power(f.bias - f.fraction - 1)),
            (normal, one - 1), (normal - 1, one + 1), (1, half), (1, two),
            (inf - 1, one + 1), (inf - 1, half))]
        pairs += [(a | sign, b | sign) for a, b in
                  ((one, half), (normal, two), (two + (normal >> 1), one),
                   (f.power(2) + (normal >> 2), one))]

    ternary = list(product((0, f.sign, one, inf, inf | f.sign, qnan, snan | f.sign), repeat=3))
    ternary += random_triples
    for sign in signs:
        ternary += [(a | sign, b, c | sign) for a, b, c in (
            (one + 1, one - 1, f.sign | one),  # fused cancellation
            (inf - 1, two, f.sign | (inf - 1)),  # product alone overflows
            (1, f.sign | half, normal), (1, f.sign | quarter, normal),  # min-normal carry
            (1, half, 0), (inf - 1, one, f.power(f.bias - f.fraction - 1)),
            (qnan | f.sign, inf | f.quiet | 27, snan))]

    for mode in MODES:
        for op in UNARY:
            extra = cast_boundaries() if op == "cast" and f.width == 64 else []
            for a in (*words, *integer_limits, *random_inputs, *extra):
                yield Case(f.width, op, mode, (a,))
        for op in (*BINARY, *PREDICATES):
            for a, b in (*product(words, repeat=2), *pairs):
                yield Case(f.width, op, mode, (a, b))
        for a, b, c in ternary:
            yield Case(f.width, "fma", mode, (a, b, c))
        for ty in INTEGER_TYPES:
            for a in (*words, *integer_limits, *random_inputs):
                yield Case(f.width, f"to-{ty}", mode, (a,))
                yield Case(f.width, f"to-{ty}-exact", mode, (a,))
            mask = (1 << int(ty[1:])) - 1
            for a in (*integer_sources(ty), *(r & mask for r in random_inputs)):
                yield Case(f.width, f"from-{ty}", mode, (a,))


def softfloat_nan(f, words):
    """8086-SSE pairwise rule, including the intermediate NaN in FMA."""
    def propagate(a, b):
        chosen = a if f.is_nan(a) else b
        return chosen | f.quiet

    default = f.sign | f.infinity | f.quiet
    if len(words) != 3:
        present = [w for w in words if f.is_nan(w)]
        return (present[0] | f.quiet) if present else default
    a, b, c = words
    if f.is_nan(a) or f.is_nan(b):
        return propagate(propagate(a, b), c)
    if {a & (f.sign - 1), b & (f.sign - 1)} == {0, f.infinity}:
        return propagate(default, c)
    return (c | f.quiet) if f.is_nan(c) else default


def fp_nan(f, words):
    """FP selects the first signaling operand, then the first quiet operand."""
    selected = next((w for w in words if f.is_signaling(w)), None)
    if selected is None:
        selected = next((w for w in words if f.is_nan(w)), f.infinity)
    return selected | f.quiet


def check(case, fp, sf):
    """Return a comparison class, or raise with the exact violated expectation."""
    value, flags = fp
    reference, ref_flags = sf
    if flags != ref_flags:
        raise ValueError("local exception masks differ")
    f = FORMATS[case.width]
    if case.op.startswith("to-") and flags & INVALID:
        ty = case.op.split("-")[1]
        width = int(ty[1:])
        signed = ty[0] == "i"
        high_bit = 1 << (width - 1)
        min_word = high_bit if signed else 0
        max_word = (high_bit if signed else (1 << width)) - 1
        a = case.words[0]
        expected = 0 if f.is_nan(a) else min_word if a & f.sign else max_word
        sentinel = min_word if signed else max_word
        if (value, reference) != (expected, sentinel):
            raise ValueError(f"invalid integer policies expect {(hex(expected), hex(sentinel))}")
        return "invalid integer policy" if value != reference else "exact cross-check"
    if case.op in (*BINARY, "sqrt", "fma", "round", "round-exact"):
        if flags & INVALID or any(f.is_nan(w) for w in case.words):
            expected = fp_nan(f, case.words)
            sentinel = softfloat_nan(f, case.words)
            if (value, reference) != (expected, sentinel):
                raise ValueError(f"NaN policies expect {(hex(expected), hex(sentinel))}")
            return "NaN policy" if value != reference else "exact cross-check"
    if value != reference:
        raise ValueError("result words differ")
    return "exact cross-check"


def parse_output(path):
    with path.open(encoding="ascii") as output:
        for index, line in enumerate(output, start=1):
            columns = line.split()
            if len(columns) != 2 or any(not c.isdecimal() for c in columns):
                raise ValueError(f"invalid {path.name} output at row {index}: {line!r}")
            word, flags = map(int, columns)
            if word >= 1 << 64 or flags >= 32:
                raise ValueError(f"out-of-range {path.name} output at row {index}: {line!r}")
            yield word, flags


def main():
    sf_driver, scratch, *fp_command = sys.argv[1:]
    rows = list(dict.fromkeys(row for f in FORMATS.values() for row in cases_for(f)))
    corpus = "\n".join(row.line() for row in rows) + "\n"
    digest = sha256(corpus.encode("ascii")).hexdigest()
    if digest != "2fe9a9899c6fe71caecd1504564b7fcecbb32805e1c514f6971118cd129d0f31":
        raise ValueError(f"corpus changed, review coverage and expected counts: {digest}")
    scratch = Path(scratch)
    input_path = scratch / "corpus.txt"
    input_path.write_text(corpus, encoding="ascii")
    outputs = {}
    for label, command in (("softfloat", [sf_driver]), ("fp", fp_command)):
        output_path = scratch / f"{label}.txt"
        with input_path.open("rb") as inputs, output_path.open("wb") as output:
            subprocess.run(command, stdin=inputs, stdout=output, check=True)
        outputs[label] = parse_output(output_path)
    counts = Counter()
    observed_flags = Counter()
    mismatches = 0
    for row, fp, sf in zip(rows, outputs["fp"], outputs["softfloat"], strict=True):
        try:
            counts[check(row, fp, sf)] += 1
            observed_flags[row.width] |= fp[1]
        except ValueError as error:
            mismatches += 1
            print(f"{row} | FP {fp[0]:#x}/{fp[1]:#04x} "
                  f"SoftFloat {sf[0]:#x}/{sf[1]:#04x} | {error}", file=sys.stderr)
    print(f"Corpus SHA-256 {digest}")
    for width in FORMATS:
        by_mode = Counter(row.mode for row in rows if row.width == width)
        print(f"binary{width} ({len({row.op for row in rows if row.width == width})} operations)"
              f" cases per mode: {dict(by_mode)}, observed flag bits: {observed_flags[width]:#04x}")
        if observed_flags[width] != 31:
            print(f"binary{width} did not exercise all five flags", file=sys.stderr)
    for label, count in sorted(counts.items()):
        print(f"{label}: {count}")
    print(f"{len(rows)} cases, {mismatches} mismatches")
    return int(mismatches != 0 or any(observed_flags[w] != 31 for w in FORMATS))


if __name__ == "__main__":
    raise SystemExit(main())

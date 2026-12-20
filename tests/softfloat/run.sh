#!/bin/sh
set -eu

cd "$(dirname "$0")/../.."
test_dir="$PWD/tests/softfloat"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/fp-softfloat.XXXXXX")
cleanup() {
    if [ "$1" -eq 0 ]; then
        rm -rf -- "$scratch"
    else
        printf 'Differential test artifacts: %s\n' "$scratch" >&2
    fi
}
trap 'cleanup "$?"' EXIT

export LC_ALL=C MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=1
ulimit -v 33554432

url=https://www.jhauser.us/arithmetic/SoftFloat-3e.zip
sha=21130ce885d35c1fe73fc1e1bf2244178167e05c6747cad5f450cc991714c746
curl --fail --silent --show-error --location --retry 2 --max-time 60 \
    --output "$scratch/SoftFloat-3e.zip" "$url"
(
    cd "$scratch"
    printf '%s  SoftFloat-3e.zip\n' "$sha" | sha256sum --check --strict
    unzip -q SoftFloat-3e.zip
)

upstream="$scratch/SoftFloat-3e"
build="$upstream/build/Linux-x86_64-GCC"
timeout 300 make -s -j2 -C "$build" SPECIALIZE_TYPE=8086-SSE \
    SOFTFLOAT_OPTS='-DINLINE_LEVEL=5 -DSOFTFLOAT_FAST_DIV32TO16 -DSOFTFLOAT_FAST_DIV64TO32'
gcc -std=c11 -O2 -Wall -Wextra -Werror -I "$upstream/source/include" \
    "$test_dir/driver.c" "$build/softfloat.a" -o "$scratch/softfloat-driver"
python3 -B "$test_dir/compare.py" "$scratch/softfloat-driver" "$scratch" \
    timeout 300 lake env lean -j2 --run "$test_dir/Driver.lean"

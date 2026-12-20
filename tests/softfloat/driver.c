#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "softfloat.h"

static int rounding_mode(const char *name)
{
    if (!strcmp(name, "even")) return softfloat_round_near_even;
    if (!strcmp(name, "away")) return softfloat_round_near_maxMag;
    if (!strcmp(name, "zero")) return softfloat_round_minMag;
    if (!strcmp(name, "up")) return softfloat_round_max;
    if (!strcmp(name, "down")) return softfloat_round_min;
    return -1;
}

/* Interpret the unsigned protocol words as signed two's-complement integers. */
static int32_t signed32(uint32_t x)
{
    return x <= INT32_MAX ? (int32_t)x : -1 - (int32_t)(UINT32_MAX - x);
}

static int64_t signed64(uint64_t x)
{
    return x <= INT64_MAX ? (int64_t)x : -1 - (int64_t)(UINT64_MAX - x);
}

/* Instantiate the same operation table for both of SoftFloat's raw word types. */
#define DRIVER(W, OTHER)                                                       \
static bool eval##W(const char *op, uint64_t x, uint64_t y, uint64_t z,          \
                    uint64_t *out)                                            \
{                                                                             \
    float##W##_t a = {(uint##W##_t)x};                                         \
    float##W##_t b = {(uint##W##_t)y};                                         \
    float##W##_t c = {(uint##W##_t)z};                                         \
    uint_fast8_t m = softfloat_roundingMode;                                    \
    if (!strcmp(op, "add")) *out = f##W##_add(a, b).v;                          \
    else if (!strcmp(op, "sub")) *out = f##W##_sub(a, b).v;                     \
    else if (!strcmp(op, "mul")) *out = f##W##_mul(a, b).v;                     \
    else if (!strcmp(op, "div")) *out = f##W##_div(a, b).v;                     \
    else if (!strcmp(op, "fma")) *out = f##W##_mulAdd(a, b, c).v;               \
    else if (!strcmp(op, "sqrt")) *out = f##W##_sqrt(a).v;                     \
    else if (!strcmp(op, "rem")) *out = f##W##_rem(a, b).v;                     \
    else if (!strcmp(op, "round")) *out = f##W##_roundToInt(a, m, false).v;     \
    else if (!strcmp(op, "round-exact")) *out = f##W##_roundToInt(a, m, true).v;\
    else if (!strcmp(op, "cast")) *out = f##W##_to_f##OTHER(a).v;               \
    else if (!strcmp(op, "eq")) *out = f##W##_eq(a, b);                        \
    else if (!strcmp(op, "eq-sig")) *out = f##W##_eq_signaling(a, b);           \
    else if (!strcmp(op, "lt")) *out = f##W##_lt_quiet(a, b);                   \
    else if (!strcmp(op, "lt-sig")) *out = f##W##_lt(a, b);                     \
    else if (!strcmp(op, "le")) *out = f##W##_le_quiet(a, b);                   \
    else if (!strcmp(op, "le-sig")) *out = f##W##_le(a, b);                     \
    else if (!strcmp(op, "is-signaling")) *out = f##W##_isSignalingNaN(a);     \
    else if (!strcmp(op, "from-i32")) *out = i32_to_f##W(signed32(x)).v;        \
    else if (!strcmp(op, "from-i64")) *out = i64_to_f##W(signed64(x)).v;        \
    else if (!strcmp(op, "from-u32")) *out = ui32_to_f##W((uint32_t)x).v;       \
    else if (!strcmp(op, "from-u64")) *out = ui64_to_f##W(x).v;                 \
    else if (!strcmp(op, "to-i32")) *out = (uint32_t)f##W##_to_i32(a, m, false);\
    else if (!strcmp(op, "to-i64")) *out = (uint64_t)f##W##_to_i64(a, m, false);\
    else if (!strcmp(op, "to-u32")) *out = f##W##_to_ui32(a, m, false);         \
    else if (!strcmp(op, "to-u64")) *out = f##W##_to_ui64(a, m, false);         \
    else if (!strcmp(op, "to-i32-exact"))                                      \
        *out = (uint32_t)f##W##_to_i32(a, m, true);                             \
    else if (!strcmp(op, "to-i64-exact"))                                      \
        *out = (uint64_t)f##W##_to_i64(a, m, true);                             \
    else if (!strcmp(op, "to-u32-exact")) *out = f##W##_to_ui32(a, m, true);    \
    else if (!strcmp(op, "to-u64-exact")) *out = f##W##_to_ui64(a, m, true);    \
    else return false;                                                        \
    return true;                                                              \
}

DRIVER(32, 64)
DRIVER(64, 32)

int main(void)
{
    char line[128];
    softfloat_detectTininess = softfloat_tininess_afterRounding;
    while (fgets(line, sizeof line, stdin)) {
        unsigned width;
        char op[32], mode[8], extra;
        uint64_t a, b, c, value;
        if (sscanf(line, "%u %31s %7s %" SCNu64 " %" SCNu64 " %" SCNu64 " %c",
                   &width, op, mode, &a, &b, &c, &extra) != 6) {
            fprintf(stderr, "invalid differential input: %s", line);
            return EXIT_FAILURE;
        }
        int m = rounding_mode(mode);
        if (m < 0) {
            fprintf(stderr, "unrecognized rounding mode: %s\n", mode);
            return EXIT_FAILURE;
        }
        softfloat_roundingMode = m;
        softfloat_exceptionFlags = 0;
        bool ok = (width == 32 && eval32(op, a, b, c, &value)) ||
                  (width == 64 && eval64(op, a, b, c, &value));
        if (!ok) {
            fprintf(stderr, "unrecognized format or operation: %s", line);
            return EXIT_FAILURE;
        }
        printf("%" PRIu64 " %u\n", value, (unsigned)softfloat_exceptionFlags);
    }
    return ferror(stdin) || fflush(stdout) == EOF ? EXIT_FAILURE : EXIT_SUCCESS;
}

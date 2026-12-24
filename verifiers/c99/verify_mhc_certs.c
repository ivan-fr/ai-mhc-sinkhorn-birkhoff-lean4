/*
 * Strict ISO C99 Zero-Float Verifier for DeepSeek mHC Birkhoff-Sinkhorn Certificates.
 *
 * Compiles cleanly under:
 *   cc -std=c99 -Wall -Wextra -Wpedantic -pedantic-errors -Werror -O2
 *
 * ZERO floating-point types or operations (no float/double/long double).
 * ZERO compiler extensions (no __int128): uses portable 128-bit & big-uint arithmetic
 * built solely on standard <stdint.h> uint64_t / uint32_t.
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ===================== Portable Big Unsigned Integer (base 2^32) ===================== */

#define BIG_WORDS 48

typedef struct {
    uint32_t w[BIG_WORDS];
} BigU;

static void big_zero(BigU *a) {
    memset(a->w, 0, sizeof(a->w));
}

static void big_from_u64(BigU *a, uint64_t v) {
    big_zero(a);
    a->w[0] = (uint32_t)(v & 0xFFFFFFFFu);
    a->w[1] = (uint32_t)(v >> 32);
}

static int big_is_zero(const BigU *a) {
    int i;
    for (i = 0; i < BIG_WORDS; ++i) {
        if (a->w[i] != 0) return 0;
    }
    return 1;
}

static int big_cmp(const BigU *a, const BigU *b) {
    int i;
    for (i = BIG_WORDS - 1; i >= 0; --i) {
        if (a->w[i] < b->w[i]) return -1;
        if (a->w[i] > b->w[i]) return 1;
    }
    return 0;
}

static int big_add(BigU *out, const BigU *a, const BigU *b) {
    uint64_t carry = 0;
    int i;
    for (i = 0; i < BIG_WORDS; ++i) {
        uint64_t s = (uint64_t)a->w[i] + (uint64_t)b->w[i] + carry;
        out->w[i] = (uint32_t)(s & 0xFFFFFFFFu);
        carry = s >> 32;
    }
    return carry != 0;
}

static int big_sub(BigU *out, const BigU *a, const BigU *b) {
    uint64_t borrow = 0;
    int i;
    for (i = 0; i < BIG_WORDS; ++i) {
        uint64_t av = (uint64_t)a->w[i];
        uint64_t bv = (uint64_t)b->w[i] + borrow;
        if (av >= bv) {
            out->w[i] = (uint32_t)(av - bv);
            borrow = 0;
        } else {
            out->w[i] = (uint32_t)((((uint64_t)1 << 32) + av) - bv);
            borrow = 1;
        }
    }
    return borrow != 0;
}

static int big_mul_u32(BigU *out, const BigU *a, uint32_t m) {
    uint64_t carry = 0;
    int i;
    for (i = 0; i < BIG_WORDS; ++i) {
        uint64_t p = (uint64_t)a->w[i] * (uint64_t)m + carry;
        out->w[i] = (uint32_t)(p & 0xFFFFFFFFu);
        carry = p >> 32;
    }
    return carry != 0;
}

static int big_mul(BigU *out, const BigU *a, const BigU *b) {
    BigU res;
    int i, j;
    big_zero(&res);
    for (i = 0; i < BIG_WORDS; ++i) {
        if (a->w[i] == 0) continue;
        uint64_t carry = 0;
        for (j = 0; j < BIG_WORDS; ++j) {
            if (b->w[j] == 0 && carry == 0) continue;
            if (i + j >= BIG_WORDS) {
                if (b->w[j] != 0 || carry != 0) return 1;
                continue;
            }
            uint64_t cur = (uint64_t)res.w[i + j] + (uint64_t)a->w[i] * (uint64_t)b->w[j] + carry;
            res.w[i + j] = (uint32_t)(cur & 0xFFFFFFFFu);
            carry = cur >> 32;
        }
        if (carry != 0) return 1;
    }
    *out = res;
    return 0;
}

static void big_shl1(BigU *a) {
    uint32_t carry = 0;
    int i;
    for (i = 0; i < BIG_WORDS; ++i) {
        uint32_t next_c = a->w[i] >> 31;
        a->w[i] = (a->w[i] << 1) | carry;
        carry = next_c;
    }
}

static void big_shl_bits(BigU *a, int bits) {
    int k;
    for (k = 0; k < bits; ++k) big_shl1(a);
}

static void big_shr64(BigU *out, const BigU *a) {
    int i;
    big_zero(out);
    for (i = 0; i + 2 < BIG_WORDS; ++i) {
        out->w[i] = a->w[i + 2];
    }
}

static int big_low64_nonzero(const BigU *a) {
    return (a->w[0] != 0) || (a->w[1] != 0);
}

static int big_parse_dec(BigU *out, const char *s) {
    big_zero(out);
    if (!s || !isdigit((unsigned char)*s)) return 0;
    while (isdigit((unsigned char)*s)) {
        BigU tmp, dig;
        if (big_mul_u32(&tmp, out, 10u)) return 0;
        big_from_u64(&dig, (uint64_t)(*s - '0'));
        if (big_add(out, &tmp, &dig)) return 0;
        ++s;
    }
    return 1;
}

static int big_pow_u32(BigU *out, uint32_t base, uint32_t exp) {
    BigU b;
    big_from_u64(out, 1u);
    big_from_u64(&b, (uint64_t)base);
    while (exp > 0) {
        if (exp & 1u) {
            if (big_mul(out, out, &b)) return 1;
        }
        exp >>= 1;
        if (exp > 0) {
            if (big_mul(&b, &b, &b)) return 1;
        }
    }
    return 0;
}

/* Exact division: q = floor(num / den), rem = num % den. Returns 0 on success. */
static int big_divmod(BigU *q_out, BigU *r_out, const BigU *num, const BigU *den) {
    BigU q, r;
    int bit;
    if (big_is_zero(den)) return 1;
    big_zero(&q);
    big_zero(&r);
    for (bit = BIG_WORDS * 32 - 1; bit >= 0; --bit) {
        big_shl1(&r);
        r.w[0] |= (num->w[bit / 32] >> (bit % 32)) & 1u;
        if (big_cmp(&r, den) >= 0) {
            big_sub(&r, &r, den);
            q.w[bit / 32] |= ((uint32_t)1u << (bit % 32));
        }
    }
    if (q_out) *q_out = q;
    if (r_out) *r_out = r;
    return 0;
}

/* ===================== Minimal Strict JSON Parser (Zero Float) ===================== */

typedef enum { J_OBJ, J_ARR, J_STR, J_INT } JKind;

typedef struct JVal JVal;

typedef struct {
    char *key;
    JVal *val;
} JKV;

struct JVal {
    JKind kind;
    char *str;      /* for J_STR and exact decimal string of J_INT */
    int neg;        /* for J_INT */
    JVal **items;   /* for J_ARR */
    size_t len;
    JKV *kvs;       /* for J_OBJ */
};

typedef struct {
    const char *p;
} Parser;

static void skip_ws(Parser *ps) {
    while (*ps->p && isspace((unsigned char)*ps->p)) ++ps->p;
}

static char *dup_range(const char *a, size_t n) {
    char *s = (char *)malloc(n + 1);
    if (!s) exit(2);
    memcpy(s, a, n);
    s[n] = '\0';
    return s;
}

static JVal *parse_val(Parser *ps);

static char *parse_str_raw(Parser *ps) {
    const char *start;
    if (*ps->p != '"') return NULL;
    ++ps->p;
    start = ps->p;
    while (*ps->p && *ps->p != '"') {
        if (*ps->p == '\\' && ps->p[1]) ps->p += 2;
        else ++ps->p;
    }
    if (*ps->p != '"') return NULL;
    {
        char *s = dup_range(start, (size_t)(ps->p - start));
        ++ps->p;
        return s;
    }
}

static JVal *parse_val(Parser *ps) {
    skip_ws(ps);
    if (*ps->p == '{') {
        JVal *v = (JVal *)calloc(1, sizeof(JVal));
        v->kind = J_OBJ;
        ++ps->p;
        skip_ws(ps);
        if (*ps->p == '}') { ++ps->p; return v; }
        for (;;) {
            char *k;
            JVal *child;
            skip_ws(ps);
            k = parse_str_raw(ps);
            if (!k) return NULL;
            skip_ws(ps);
            if (*ps->p != ':') return NULL;
            ++ps->p;
            child = parse_val(ps);
            if (!child) return NULL;
            v->kvs = (JKV *)realloc(v->kvs, (v->len + 1) * sizeof(JKV));
            v->kvs[v->len].key = k;
            v->kvs[v->len].val = child;
            v->len++;
            skip_ws(ps);
            if (*ps->p == ',') { ++ps->p; continue; }
            if (*ps->p == '}') { ++ps->p; break; }
            return NULL;
        }
        return v;
    }
    if (*ps->p == '[') {
        JVal *v = (JVal *)calloc(1, sizeof(JVal));
        v->kind = J_ARR;
        ++ps->p;
        skip_ws(ps);
        if (*ps->p == ']') { ++ps->p; return v; }
        for (;;) {
            JVal *child = parse_val(ps);
            if (!child) return NULL;
            v->items = (JVal **)realloc(v->items, (v->len + 1) * sizeof(JVal *));
            v->items[v->len++] = child;
            skip_ws(ps);
            if (*ps->p == ',') { ++ps->p; continue; }
            if (*ps->p == ']') { ++ps->p; break; }
            return NULL;
        }
        return v;
    }
    if (*ps->p == '"') {
        JVal *v = (JVal *)calloc(1, sizeof(JVal));
        v->kind = J_STR;
        v->str = parse_str_raw(ps);
        if (!v->str) return NULL;
        return v;
    }
    if (*ps->p == '-' || isdigit((unsigned char)*ps->p)) {
        JVal *v = (JVal *)calloc(1, sizeof(JVal));
        const char *start;
        v->kind = J_INT;
        if (*ps->p == '-') { v->neg = 1; ++ps->p; }
        start = ps->p;
        if (!isdigit((unsigned char)*ps->p)) return NULL;
        while (isdigit((unsigned char)*ps->p)) ++ps->p;
        /* Strictly reject floating-point numbers! */
        if (*ps->p == '.' || *ps->p == 'e' || *ps->p == 'E') {
            fprintf(stderr, "ERROR: floating-point literal rejected in certificate JSON\n");
            return NULL;
        }
        v->str = dup_range(start, (size_t)(ps->p - start));
        return v;
    }
    return NULL;
}

static const JVal *obj_get(const JVal *obj, const char *key) {
    size_t i;
    if (!obj || obj->kind != J_OBJ) return NULL;
    for (i = 0; i < obj->len; ++i) {
        if (strcmp(obj->kvs[i].key, key) == 0) return obj->kvs[i].val;
    }
    return NULL;
}

static int j_to_u64(const JVal *v, uint64_t *out) {
    uint64_t acc = 0;
    const char *p;
    if (!v || v->kind != J_INT || v->neg) return 0;
    for (p = v->str; *p; ++p) {
        acc = acc * 10u + (uint64_t)(*p - '0');
    }
    *out = acc;
    return 1;
}

static int j_to_i64(const JVal *v, int64_t *out) {
    uint64_t mag = 0;
    const char *p;
    if (!v || v->kind != J_INT) return 0;
    for (p = v->str; *p; ++p) {
        mag = mag * 10u + (uint64_t)(*p - '0');
    }
    *out = v->neg ? -(int64_t)mag : (int64_t)mag;
    return 1;
}

static int j_to_big(const JVal *v, BigU *out) {
    if (!v || v->kind != J_INT || v->neg) return 0;
    return big_parse_dec(out, v->str);
}

static int parse_rat_u(const JVal *arr, BigU *num, BigU *den) {
    if (!arr || arr->kind != J_ARR || arr->len != 2) return 0;
    if (!j_to_big(arr->items[0], num)) return 0;
    if (!j_to_big(arr->items[1], den)) return 0;
    return !big_is_zero(den);
}

static int parse_hex_u32(const JVal *v, uint32_t *out) {
    unsigned long val;
    char *end = NULL;
    if (!v || v->kind != J_STR) return 0;
    if (strncmp(v->str, "0x", 2) != 0 && strncmp(v->str, "0X", 2) != 0) return 0;
    val = strtoul(v->str + 2, &end, 16);
    if (!end || *end != '\0') return 0;
    *out = (uint32_t)val;
    return 1;
}

/* ===================== Exact BF16 & Dyadic 2^64 Verification ===================== */

static int decode_bf16_pos(uint32_t code, BigU *num, BigU *den) {
    uint32_t e = (code >> 7) & 0xFFu;
    uint32_t m = code & 0x7Fu;
    if (code >= 0x7F80u) return 0;
    if (e == 0) {
        big_from_u64(num, m);
        big_from_u64(den, 1u);
        big_shl_bits(den, 133);
    } else if (e >= 134u) {
        big_from_u64(num, 128u + m);
        big_shl_bits(num, (int)(e - 134u));
        big_from_u64(den, 1u);
    } else {
        big_from_u64(num, 128u + m);
        big_from_u64(den, 1u);
        big_shl_bits(den, (int)(134u - e));
    }
    return 1;
}

static int rat_eq(const BigU *a, const BigU *b, const BigU *c, const BigU *d) {
    BigU lhs, rhs;
    if (big_mul(&lhs, a, d) || big_mul(&rhs, c, b)) return 0;
    return big_cmp(&lhs, &rhs) == 0;
}

static int rat_cmp(const BigU *a, const BigU *b, const BigU *c, const BigU *d) {
    BigU lhs, rhs;
    if (big_mul(&lhs, a, d) || big_mul(&rhs, c, b)) return 0;
    return big_cmp(&lhs, &rhs);
}

static int rat_add(BigU *rn, BigU *rd, const BigU *a, const BigU *b, const BigU *c, const BigU *d) {
    BigU t1, t2;
    if (big_mul(&t1, a, d) || big_mul(&t2, c, b)) return 0;
    if (big_add(rn, &t1, &t2)) return 0;
    if (big_mul(rd, b, d)) return 0;
    return 1;
}

static int check_bf16_rne(const BigU *xn, const BigU *xd, uint32_t code) {
    BigU vn, vd, lon, lod, hin, hid, sumLoN, sumLoD, sumHiN, sumHiD, twoX;
    int c1, c2;
    if (!decode_bf16_pos(code, &vn, &vd)) return 0;
    if (!decode_bf16_pos(code - 1u, &lon, &lod)) return 0;
    if (!decode_bf16_pos(code + 1u, &hin, &hid)) return 0;
    if (!rat_add(&sumLoN, &sumLoD, &lon, &lod, &vn, &vd)) return 0;
    if (!rat_add(&sumHiN, &sumHiD, &vn, &vd, &hin, &hid)) return 0;
    if (big_mul_u32(&twoX, xn, 2u)) return 0;
    c1 = rat_cmp(&sumLoN, &sumLoD, &twoX, xd);
    c2 = rat_cmp(&twoX, xd, &sumHiN, &sumHiD);
    if ((code & 1u) == 0u) return (c1 <= 0 && c2 <= 0);
    return (c1 < 0 && c2 < 0);
}

typedef struct {
    BigU m[4][4];
} Mat4B;

static void mat4b_transpose(Mat4B *out, const Mat4B *in) {
    int i, j;
    for (i = 0; i < 4; ++i)
        for (j = 0; j < 4; ++j)
            out->m[i][j] = in->m[j][i];
}

static int iv_row_norm4(Mat4B *nlo, Mat4B *nhi, const Mat4B *lo, const Mat4B *hi) {
    int i, j, k;
    for (i = 0; i < 4; ++i) {
        for (j = 0; j < 4; ++j) {
            BigU dhi, dlo, numL, numH, q, r;
            dhi = lo->m[i][j];
            dlo = hi->m[i][j];
            for (k = 0; k < 4; ++k) {
                if (k == j) continue;
                big_add(&dhi, &dhi, &hi->m[i][k]);
                big_add(&dlo, &dlo, &lo->m[i][k]);
            }
            if (big_is_zero(&dhi) || big_is_zero(&dlo)) return 0;
            numL = lo->m[i][j];
            big_shl_bits(&numL, 64);
            if (big_divmod(&q, &r, &numL, &dhi)) return 0;
            nlo->m[i][j] = q;
            numH = hi->m[i][j];
            big_shl_bits(&numH, 64);
            if (big_divmod(&q, &r, &numH, &dlo)) return 0;
            if (!big_is_zero(&r)) {
                BigU one;
                big_from_u64(&one, 1u);
                big_add(&q, &q, &one);
            }
            nhi->m[i][j] = q;
        }
    }
    return 1;
}

static int iv_col_norm4(Mat4B *nlo, Mat4B *nhi, const Mat4B *lo, const Mat4B *hi) {
    Mat4B tlo, thi, rlo, rhi;
    mat4b_transpose(&tlo, lo);
    mat4b_transpose(&thi, hi);
    if (!iv_row_norm4(&rlo, &rhi, &tlo, &thi)) return 0;
    mat4b_transpose(nlo, &rlo);
    mat4b_transpose(nhi, &rhi);
    return 1;
}

static int iv_matmul4(Mat4B *clo, Mat4B *chi,
                      const Mat4B *alo, const Mat4B *ahi,
                      const Mat4B *blo, const Mat4B *bhi) {
    int i, j, k;
    BigU one;
    big_from_u64(&one, 1u);
    for (i = 0; i < 4; ++i) {
        for (j = 0; j < 4; ++j) {
            BigU slo, shi, p;
            big_zero(&slo);
            big_zero(&shi);
            for (k = 0; k < 4; ++k) {
                if (big_mul(&p, &alo->m[i][k], &blo->m[k][j])) return 0;
                if (big_add(&slo, &slo, &p)) return 0;
                if (big_mul(&p, &ahi->m[i][k], &bhi->m[k][j])) return 0;
                if (big_add(&shi, &shi, &p)) return 0;
            }
            big_shr64(&clo->m[i][j], &slo);
            big_shr64(&chi->m[i][j], &shi);
            if (big_low64_nonzero(&shi)) {
                big_add(&chi->m[i][j], &chi->m[i][j], &one);
            }
        }
    }
    return 1;
}

static int parse_mat4b(const JVal *v, Mat4B *out) {
    int i, j;
    if (!v || v->kind != J_ARR || v->len != 4) return 0;
    for (i = 0; i < 4; ++i) {
        const JVal *row = v->items[i];
        if (!row || row->kind != J_ARR || row->len != 4) return 0;
        for (j = 0; j < 4; ++j) {
            if (!j_to_big(row->items[j], &out->m[i][j])) return 0;
        }
    }
    return 1;
}

static int mat4b_eq(const Mat4B *a, const Mat4B *b) {
    int i, j;
    for (i = 0; i < 4; ++i)
        for (j = 0; j < 4; ++j)
            if (big_cmp(&a->m[i][j], &b->m[i][j]) != 0) return 0;
    return 1;
}

/* ===================== Signed 64-bit Exact Rational for Dual-Newton ===================== */

static int64_t i64_gcd(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

typedef struct {
    int64_t n;
    int64_t d;
} Q64;

static Q64 q64_mk(int64_t n, int64_t d) {
    Q64 r;
    int64_t g;
    if (d < 0) { n = -n; d = -d; }
    g = i64_gcd(n, d);
    r.n = n / g;
    r.d = d / g;
    return r;
}

static Q64 q64_add(Q64 a, Q64 b) { return q64_mk(a.n * b.d + b.n * a.d, a.d * b.d); }
static Q64 q64_sub(Q64 a, Q64 b) { return q64_mk(a.n * b.d - b.n * a.d, a.d * b.d); }
static Q64 q64_mul(Q64 a, Q64 b) { return q64_mk(a.n * b.n, a.d * b.d); }

/* ===================== Main Certificate Verification ===================== */

static int fail(const char *msg) {
    fprintf(stderr, "C99 VERIFIER FAIL: %s\n", msg);
    return 1;
}

int main(int argc, char **argv) {
    const char *path = (argc > 1) ? argv[1] : "data/mhc_certificates.json";
    FILE *fp = fopen(path, "rb");
    char *buf;
    long fsz;
    Parser ps;
    JVal *root;
    size_t i;
    const char *expected_keys[9] = {
        "schema_version", "paper", "reference_spec", "birkhoff_bushell_exact",
        "star_exact_lower_bound", "positive_dyadic_witnesses", "hardware_precision",
        "bvn24_s4_permutations", "dual_newton_3x3_cramer"
    };

    if (!fp) return fail("cannot open certificate file");
    fseek(fp, 0, SEEK_END);
    fsz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    buf = (char *)malloc((size_t)fsz + 1);
    if (!buf) return fail("oom");
    if (fread(buf, 1, (size_t)fsz, fp) != (size_t)fsz) return fail("read error");
    buf[fsz] = '\0';
    fclose(fp);

    ps.p = buf;
    root = parse_val(&ps);
    if (!root || root->kind != J_OBJ) return fail("invalid JSON root");
    skip_ws(&ps);
    if (*ps.p != '\0') return fail("trailing garbage in JSON");

    /* Strict top-level key-set check (rejects missing OR unknown keys!) */
    if (root->len != 9) return fail("unexpected number of top-level keys");
    for (i = 0; i < 9; ++i) {
        if (!obj_get(root, expected_keys[i])) return fail("missing required top-level key");
    }

    /* 0. Reference spec */
    {
        const JVal *sp = obj_get(root, "reference_spec");
        uint64_t n = 0, tmax = 0, L = 0;
        const JVal *ord = obj_get(sp, "iteration_order");
        if (!j_to_u64(obj_get(sp, "expansion_rate_n"), &n) || n != 4) return fail("spec n != 4");
        if (!j_to_u64(obj_get(sp, "sinkhorn_t_max"), &tmax) || tmax != 20) return fail("spec t_max != 20");
        if (!j_to_u64(obj_get(sp, "depth_L"), &L) || L != 60) return fail("spec L != 60");
        if (!ord || ord->kind != J_STR || strcmp(ord->str, "T_r(T_c(M))") != 0) return fail("spec order");
    }

    /* 1. Exact Birkhoff-Bushell rational ceilings */
    {
        const JVal *bb = obj_get(root, "birkhoff_bushell_exact");
        if (!bb || bb->kind != J_ARR || bb->len != 3) return fail("birkhoff_bushell_exact count != 3");
        for (i = 0; i < bb->len; ++i) {
            const JVal *c = bb->items[i];
            uint64_t n = 0, kap = 0, t = 0, m = 0;
            BigU p, q, a, b, a2, b2, lhs, rhs, tmp, ubN, ubD;
            if (!j_to_u64(obj_get(c, "n"), &n) || n != 4) return fail("bb n");
            if (!j_to_u64(obj_get(c, "kappa"), &kap) || kap < 2) return fail("bb kappa");
            if (!j_to_u64(obj_get(c, "t"), &t) || t < 1) return fail("bb t");
            if (!j_to_u64(obj_get(c, "exponent_2t_minus_1"), &m) || m != 2 * t - 1) return fail("bb exp");
            if (!parse_rat_u(obj_get(c, "certified_col_sum_ub"), &ubN, &ubD)) return fail("bb ub");
            if (big_pow_u32(&p, (uint32_t)(kap - 1), (uint32_t)m)) return fail("bb pow p");
            if (big_pow_u32(&q, (uint32_t)(kap + 1), (uint32_t)m)) return fail("bb pow q");
            big_add(&a, &q, &p);
            big_sub(&b, &q, &p);
            if (big_mul(&a2, &a, &a) || big_mul(&b2, &b, &b)) return fail("bb sq");
            /* Check (4 * a^2) * ubD <= ubN * (a^2 + 3 * b^2) */
            if (big_mul_u32(&tmp, &a2, 4u) || big_mul(&lhs, &tmp, &ubD)) return fail("bb lhs");
            if (big_mul_u32(&tmp, &b2, 3u) || big_add(&tmp, &a2, &tmp) || big_mul(&rhs, &ubN, &tmp)) return fail("bb rhs");
            if (big_cmp(&lhs, &rhs) > 0) return fail("Birkhoff-Bushell bound violated");
        }
    }

    /* 2. Exact Star O(1/t) lower bound */
    {
        const JVal *st = obj_get(root, "star_exact_lower_bound");
        BigU sN, sD, lbN, lbD, decN, decD, p80, p81, lhs, rhs, t1, t2, diff;
        BigU exp28, exp27, exp80, exp81;
        uint64_t n = 0, tmax = 0, L = 0;
        if (!j_to_u64(obj_get(st, "n"), &n) || n != 4) return fail("star n");
        if (!j_to_u64(obj_get(st, "t_max"), &tmax) || tmax != 20) return fail("star t_max");
        if (!j_to_u64(obj_get(st, "L"), &L) || L != 60) return fail("star L");
        if (!parse_rat_u(obj_get(st, "single_layer_col0_exact"), &sN, &sD)) return fail("star single");
        if (!parse_rat_u(obj_get(st, "composite_60layer_col0_lb"), &lbN, &lbD)) return fail("star comp_lb");
        if (!parse_rat_u(obj_get(st, "decay_ratio_exact"), &decN, &decD)) return fail("star decay");
        big_from_u64(&exp28, 28u); big_from_u64(&exp27, 27u);
        big_from_u64(&exp80, 80u); big_from_u64(&exp81, 81u);
        if (!rat_eq(&sN, &sD, &exp28, &exp27)) return fail("star single != 28/27");
        if (!rat_eq(&decN, &decD, &exp80, &exp81)) return fail("star decay != 80/81");
        if (big_pow_u32(&p80, 80u, 60u) || big_pow_u32(&p81, 81u, 60u)) return fail("star pow60");
        /* Check lbN * 81^60 < lbD * (4 * 81^60 - 3 * 80^60) */
        if (big_mul(&lhs, &lbN, &p81)) return fail("star lhs");
        if (big_mul_u32(&t1, &p81, 4u) || big_mul_u32(&t2, &p80, 3u) || big_sub(&diff, &t1, &t2)) return fail("star diff");
        if (big_mul(&rhs, &lbD, &diff)) return fail("star rhs");
        if (big_cmp(&lhs, &rhs) >= 0) return fail("star 60-layer lower bound failed");
    }

    /* 3. Strictly positive 2^64-dyadic monotone interval witnesses */
    {
        const JVal *ps_sec = obj_get(root, "positive_dyadic_witnesses");
        const JVal *cases = obj_get(ps_sec, "cases");
        uint64_t sc = 0;
        if (!j_to_u64(obj_get(ps_sec, "dyadic_scale_exp2"), &sc) || sc != 64) return fail("dyadic scale != 64");
        if (!cases || cases->kind != J_ARR || cases->len != 3) return fail("positive cases != 3");
        for (i = 0; i < cases->len; ++i) {
            const JVal *c = cases->items[i];
            Mat4B init, lo, hi, nlo, nhi, exp20lo, exp20hi, exp60lo, exp60hi;
            Mat4B p2l, p2h, p4l, p4h, p8l, p8h, p16l, p16h, p32l, p32h, p48l, p48h, p12l, p12h, p60l, p60h;
            BigU lb1N, lb1D, lb60N, lb60D, c0, lhs, rhs;
            int step, r, col;
            if (!parse_mat4b(obj_get(c, "init_num"), &init)) return fail("pos init_num");
            for (r = 0; r < 4; ++r)
                for (col = 0; col < 4; ++col)
                    if (big_is_zero(&init.m[r][col])) return fail("non-positive entry in strictly positive witness");
            if (!parse_mat4b(obj_get(c, "b20_lo"), &exp20lo) || !parse_mat4b(obj_get(c, "b20_hi"), &exp20hi))
                return fail("pos b20");
            if (!parse_mat4b(obj_get(c, "p60_lo"), &exp60lo) || !parse_mat4b(obj_get(c, "p60_hi"), &exp60hi))
                return fail("pos p60");
            if (!parse_rat_u(obj_get(c, "col0_1layer_lb"), &lb1N, &lb1D)) return fail("pos lb1");
            if (!parse_rat_u(obj_get(c, "col0_60layer_lb"), &lb60N, &lb60D)) return fail("pos lb60");
            lo = init; hi = init;
            for (step = 0; step < 20; ++step) {
                if (!iv_col_norm4(&nlo, &nhi, &lo, &hi)) return fail("iv_col_norm4");
                if (!iv_row_norm4(&lo, &hi, &nlo, &nhi)) return fail("iv_row_norm4");
            }
            if (!mat4b_eq(&lo, &exp20lo) || !mat4b_eq(&hi, &exp20hi)) return fail("b20 mismatch");
            if (!iv_matmul4(&p2l, &p2h, &lo, &hi, &lo, &hi)) return fail("p2");
            if (!iv_matmul4(&p4l, &p4h, &p2l, &p2h, &p2l, &p2h)) return fail("p4");
            if (!iv_matmul4(&p8l, &p8h, &p4l, &p4h, &p4l, &p4h)) return fail("p8");
            if (!iv_matmul4(&p16l, &p16h, &p8l, &p8h, &p8l, &p8h)) return fail("p16");
            if (!iv_matmul4(&p32l, &p32h, &p16l, &p16h, &p16l, &p16h)) return fail("p32");
            if (!iv_matmul4(&p48l, &p48h, &p32l, &p32h, &p16l, &p16h)) return fail("p48");
            if (!iv_matmul4(&p12l, &p12h, &p8l, &p8h, &p4l, &p4h)) return fail("p12");
            if (!iv_matmul4(&p60l, &p60h, &p48l, &p48h, &p12l, &p12h)) return fail("p60");
            if (!mat4b_eq(&p60l, &exp60lo) || !mat4b_eq(&p60h, &exp60hi)) return fail("p60 mismatch");
            /* Check lb1N * 2^64 < c0_20 * lb1D */
            big_zero(&c0);
            for (r = 0; r < 4; ++r) big_add(&c0, &c0, &lo.m[r][0]);
            lhs = lb1N; big_shl_bits(&lhs, 64);
            big_mul(&rhs, &c0, &lb1D);
            if (big_cmp(&lhs, &rhs) >= 0) return fail("pos 1-layer lb failed");
            /* Check lb60N * 2^64 < c0_60 * lb60D */
            big_zero(&c0);
            for (r = 0; r < 4; ++r) big_add(&c0, &c0, &p60l.m[r][0]);
            lhs = lb60N; big_shl_bits(&lhs, 64);
            big_mul(&rhs, &c0, &lb60D);
            if (big_cmp(&lhs, &rhs) >= 0) return fail("pos 60-layer lb failed");
        }
    }

    /* 4. Hardware precision counterexamples */
    {
        const JVal *hw = obj_get(root, "hardware_precision");
        /* 4a. BF16 benign row-norm drift */
        const JVal *bf = obj_get(hw, "bf16_benign_row_drift");
        const JVal *in_hex = obj_get(bf, "in_hex");
        const JVal *in_ex = obj_get(bf, "in_exact");
        const JVal *out_hex = obj_get(bf, "out_hex");
        const JVal *out_ex = obj_get(bf, "out_exact");
        uint32_t sum_code = 0;
        BigU sumN, sumD, expSumN, expSumD, accN, accD, normN, normD, expNormN, expNormD, lb60N, lb60D;
        BigU pNum, pDen, lhs, rhs;
        BigU inN[4], inD[4];
        int k;
        if (!in_hex || in_hex->len != 4 || !in_ex || in_ex->len != 4) return fail("bf16 in len");
        if (!out_hex || out_hex->len != 4 || !out_ex || out_ex->len != 4) return fail("bf16 out len");
        big_from_u64(&accN, 0u); big_from_u64(&accD, 1u);
        for (k = 0; k < 4; ++k) {
            uint32_t code = 0;
            BigU eN, eD, tmpN, tmpD;
            if (!parse_hex_u32(in_hex->items[k], &code)) return fail("bf16 in hex");
            if (!decode_bf16_pos(code, &inN[k], &inD[k])) return fail("bf16 decode");
            if (!parse_rat_u(in_ex->items[k], &eN, &eD)) return fail("bf16 in exact");
            if (!rat_eq(&inN[k], &inD[k], &eN, &eD)) return fail("bf16 in mismatch");
            rat_add(&tmpN, &tmpD, &accN, &accD, &inN[k], &inD[k]);
            accN = tmpN; accD = tmpD;
        }
        if (!parse_hex_u32(obj_get(bf, "sum_hex"), &sum_code)) return fail("bf16 sum hex");
        if (!decode_bf16_pos(sum_code, &sumN, &sumD)) return fail("bf16 sum decode");
        if (!parse_rat_u(obj_get(bf, "sum_exact"), &expSumN, &expSumD)) return fail("bf16 sum exact");
        if (!rat_eq(&sumN, &sumD, &expSumN, &expSumD)) return fail("bf16 sum mismatch");
        if (!check_bf16_rne(&accN, &accD, sum_code)) return fail("bf16 sum RNE failed");

        big_from_u64(&normN, 0u); big_from_u64(&normD, 1u);
        for (k = 0; k < 4; ++k) {
            uint32_t ocode = 0;
            BigU oN, oD, eN, eD, qN, qD, tmpN, tmpD;
            if (!parse_hex_u32(out_hex->items[k], &ocode)) return fail("bf16 out hex");
            if (!decode_bf16_pos(ocode, &oN, &oD)) return fail("bf16 out decode");
            if (!parse_rat_u(out_ex->items[k], &eN, &eD)) return fail("bf16 out exact");
            if (!rat_eq(&oN, &oD, &eN, &eD)) return fail("bf16 out mismatch");
            big_mul(&qN, &inN[k], &sumD);
            big_mul(&qD, &inD[k], &sumN);
            if (!check_bf16_rne(&qN, &qD, ocode)) return fail("bf16 quotient RNE failed");
            rat_add(&tmpN, &tmpD, &normN, &normD, &oN, &oD);
            normN = tmpN; normD = tmpD;
        }
        if (!parse_rat_u(obj_get(bf, "normalized_row_sum_exact"), &expNormN, &expNormD)) return fail("bf16 norm sum");
        if (!rat_eq(&normN, &normD, &expNormN, &expNormD)) return fail("bf16 norm sum mismatch");
        if (big_cmp(&expNormN, &expNormD) <= 0) return fail("bf16 norm sum <= 1");
        if (!parse_rat_u(obj_get(bf, "composite_60layer_lb"), &lb60N, &lb60D)) return fail("bf16 lb60");
        /* Check lb60N * 1024^60 < lb60D * 1031^60 (using certified expNormN/expNormD = 1031/1024) */
        {
            uint64_t rn64 = 0, rd64 = 0;
            if (!j_to_u64(obj_get(bf, "normalized_row_sum_exact")->items[0], &rn64)) return fail("bf16 rn64");
            if (!j_to_u64(obj_get(bf, "normalized_row_sum_exact")->items[1], &rd64)) return fail("bf16 rd64");
            if (big_pow_u32(&pNum, (uint32_t)rn64, 60u) || big_pow_u32(&pDen, (uint32_t)rd64, 60u)) return fail("bf16 pow60");
            if (big_mul(&lhs, &lb60N, &pDen) || big_mul(&rhs, &lb60D, &pNum)) return fail("bf16 cmp");
            if (big_cmp(&lhs, &rhs) >= 0) return fail("bf16 60-layer amplification bound failed");
        }

        /* 4b. FP8 E4M3FN delta=7 Taylor e^7 > 1024 */
        {
            const JVal *fp8 = obj_get(hw, "fp8_e4m3fn_delta7_underflow");
            uint32_t mcode = 0;
            uint64_t delta = 0, order = 0, strict_lb = 0;
            BigU mN, mD, fN, fD, tN, tD, fact, termN, acc, tmp, lbB, rhs2;
            uint64_t k2;
            if (!parse_hex_u32(obj_get(fp8, "min_pos_hex"), &mcode) || mcode != 1u) return fail("fp8 min_pos_hex");
            if (!parse_rat_u(obj_get(fp8, "min_pos_exact"), &mN, &mD)) return fail("fp8 min_pos");
            if (!parse_rat_u(obj_get(fp8, "flush_threshold_exact"), &fN, &fD)) return fail("fp8 flush");
            {
                BigU one, c512, c1024;
                big_from_u64(&one, 1u); big_from_u64(&c512, 512u); big_from_u64(&c1024, 1024u);
                if (!rat_eq(&mN, &mD, &one, &c512)) return fail("fp8 min_pos != 1/512");
                if (!rat_eq(&fN, &fD, &one, &c1024)) return fail("fp8 flush != 1/1024");
            }
            if (!j_to_u64(obj_get(fp8, "delta"), &delta) || delta != 7) return fail("fp8 delta");
            if (!j_to_u64(obj_get(fp8, "taylor_order"), &order) || order != 12) return fail("fp8 order");
            if (!j_to_u64(obj_get(fp8, "taylor_e7_strict_lb"), &strict_lb)) return fail("fp8 lb");
            if (!parse_rat_u(obj_get(fp8, "taylor_e7_exact"), &tN, &tD)) return fail("fp8 taylor");
            /* Compute 12! * sum_{k=0}^{12} 7^k / k! exactly */
            big_from_u64(&fact, 1u);
            for (k2 = 2; k2 <= order; ++k2) big_mul_u32(&fact, &fact, (uint32_t)k2);
            big_zero(&acc);
            for (k2 = 0; k2 <= order; ++k2) {
                BigU p7, kf, qk, rk;
                uint64_t j;
                big_pow_u32(&p7, (uint32_t)delta, (uint32_t)k2);
                big_from_u64(&kf, 1u);
                for (j = 2; j <= k2; ++j) big_mul_u32(&kf, &kf, (uint32_t)j);
                big_divmod(&qk, &rk, &fact, &kf);
                big_mul(&termN, &p7, &qk);
                big_add(&acc, &acc, &termN);
            }
            if (!rat_eq(&acc, &fact, &tN, &tD)) return fail("fp8 taylor exact mismatch");
            big_from_u64(&lbB, strict_lb);
            big_mul(&rhs2, &lbB, &tD);
            if (big_cmp(&tN, &rhs2) <= 0) return fail("fp8 taylor <= strict_lb");
            /* Verify FP8 delta=6 minimality using certified e_ub >= 31967/11760 */
            {
                BigU eUN, eUD, c31967, c11760, pUN, pUD, rhsM;
                uint64_t eu64 = 0, ed64 = 0, ds = 0;
                if (!parse_rat_u(obj_get(fp8, "e_rational_ub"), &eUN, &eUD)) return fail("fp8 e_ub");
                big_from_u64(&c31967, 31967u); big_from_u64(&c11760, 11760u);
                if (rat_cmp(&eUN, &eUD, &c31967, &c11760) < 0) return fail("fp8 e_ub < 31967/11760");
                if (!j_to_u64(obj_get(fp8, "delta_survives"), &ds)) return fail("fp8 delta_survives");
                if (!j_to_u64(obj_get(fp8, "e_rational_ub")->items[0], &eu64)) return fail("fp8 eu64");
                if (!j_to_u64(obj_get(fp8, "e_rational_ub")->items[1], &ed64)) return fail("fp8 ed64");
                if (big_pow_u32(&pUN, (uint32_t)eu64, (uint32_t)ds) ||
                    big_pow_u32(&pUD, (uint32_t)ed64, (uint32_t)ds)) return fail("fp8 min pow");
                if (big_mul(&rhsM, &lbB, &pUD)) return fail("fp8 min mul");
                if (big_cmp(&pUN, &rhsM) >= 0) return fail("fp8 delta_survives failed");
            }
            (void)tmp;
        }

        /* 4b2. Contrast Model B: sequential BF16 row contraction (1023/1024 -> < 9431/10000) */
        {
            const JVal *bseq = obj_get(hw, "bf16_sequential_row_contraction");
            const JVal *s_in = obj_get(bseq, "in_hex");
            const JVal *s_ps = obj_get(bseq, "partial_sums_hex");
            const JVal *s_out = obj_get(bseq, "out_hex");
            BigU siN[4], siD[4], psN[3], psD[3], expSN, expSD, snN, snD, expNN, expND, ubN, ubD;
            uint32_t pcode[3];
            int k2;
            if (!bseq || !s_in || s_in->len != 4 || !s_ps || s_ps->len != 3 || !s_out || s_out->len != 4)
                return fail("bf16 seq schema");
            for (k2 = 0; k2 < 4; ++k2) {
                uint32_t c = 0;
                if (!parse_hex_u32(s_in->items[k2], &c) || !decode_bf16_pos(c, &siN[k2], &siD[k2]))
                    return fail("bf16 seq in");
            }
            for (k2 = 0; k2 < 3; ++k2) {
                BigU aN, aD;
                if (!parse_hex_u32(s_ps->items[k2], &pcode[k2]) ||
                    !decode_bf16_pos(pcode[k2], &psN[k2], &psD[k2])) return fail("bf16 seq ps");
                if (k2 == 0) rat_add(&aN, &aD, &siN[0], &siD[0], &siN[1], &siD[1]);
                else rat_add(&aN, &aD, &psN[k2 - 1], &psD[k2 - 1], &siN[k2 + 1], &siD[k2 + 1]);
                if (!check_bf16_rne(&aN, &aD, pcode[k2])) return fail("bf16 seq sum RNE");
            }
            if (!parse_rat_u(obj_get(bseq, "sum_exact"), &expSN, &expSD)) return fail("bf16 seq sum_exact");
            if (!rat_eq(&psN[2], &psD[2], &expSN, &expSD)) return fail("bf16 seq sum mismatch");
            big_from_u64(&snN, 0u); big_from_u64(&snD, 1u);
            for (k2 = 0; k2 < 4; ++k2) {
                uint32_t oc = 0;
                BigU oN, oD, qN, qD, tN, tD;
                if (!parse_hex_u32(s_out->items[k2], &oc) || !decode_bf16_pos(oc, &oN, &oD))
                    return fail("bf16 seq out");
                big_mul(&qN, &siN[k2], &psD[2]);
                big_mul(&qD, &siD[2], &psN[2]);
                if (!check_bf16_rne(&qN, &qD, oc)) return fail("bf16 seq quot RNE");
                rat_add(&tN, &tD, &snN, &snD, &oN, &oD);
                snN = tN; snD = tD;
            }
            if (!parse_rat_u(obj_get(bseq, "normalized_row_sum_exact"), &expNN, &expND)) return fail("bf16 seq nsum");
            if (!rat_eq(&snN, &snD, &expNN, &expND)) return fail("bf16 seq nsum mismatch");
            if (!parse_rat_u(obj_get(bseq, "composite_60layer_ub"), &ubN, &ubD)) return fail("bf16 seq ub60");
            {
                uint64_t rn64 = 0, rd64 = 0;
                BigU pN, pD, l, r;
                if (!j_to_u64(obj_get(bseq, "normalized_row_sum_exact")->items[0], &rn64)) return fail("seq rn");
                if (!j_to_u64(obj_get(bseq, "normalized_row_sum_exact")->items[1], &rd64)) return fail("seq rd");
                if (big_pow_u32(&pN, (uint32_t)rn64, 60u) || big_pow_u32(&pD, (uint32_t)rd64, 60u)) return fail("seq p60");
                if (big_mul(&l, &pN, &ubD) || big_mul(&r, &pD, &ubN)) return fail("seq cmp60");
                if (big_cmp(&l, &r) >= 0) return fail("bf16 seq 60-layer contraction failed");
            }
        }

        /* 4b3. Model B2: full 4x4 fixed column-order sequential BF16 matrix (non-associativity) */
        {
            const JVal *b2 = obj_get(hw, "bf16_sequential_full_matrix_b2");
            const JVal *r2p = obj_get(b2, "row2_partial_sums_hex");
            const JVal *r3p = obj_get(b2, "row3_partial_sums_hex");
            const JVal *rsh = obj_get(b2, "row_sums_hex");
            const JVal *mn = obj_get(b2, "matrix_num_over_1024");
            const JVal *fb = obj_get(b2, "fwd_60layer_bracket");
            const JVal *bb = obj_get(b2, "bwd_60layer_bracket");
            BigU vaN, vaD, vbN, vbD, sN, sD, pN, pD, tN, tD;
            uint32_t c2[3], c3[3], rs_codes[4];
            uint64_t Mnum[4][4];
            int r2i, c2j, step;
            if (!b2 || !r2p || r2p->len != 3 || !r3p || r3p->len != 3 || !rsh || rsh->len != 4 ||
                !mn || mn->len != 4 || !fb || fb->len != 3 || !bb || bb->len != 3)
                return fail("b2 schema");
            decode_bf16_pos(0x3F81u, &vaN, &vaD);
            decode_bf16_pos(0x3F93u, &vbN, &vbD);
            for (r2i = 0; r2i < 3; ++r2i) {
                if (!parse_hex_u32(r2p->items[r2i], &c2[r2i])) return fail("b2 r2p");
                if (!parse_hex_u32(r3p->items[r2i], &c3[r2i])) return fail("b2 r3p");
            }
            /* Row 2: b+b -> c2[0], +a -> c2[1], +b -> c2[2] */
            rat_add(&sN, &sD, &vbN, &vbD, &vbN, &vbD);
            if (!check_bf16_rne(&sN, &sD, c2[0])) return fail("b2 r2 s0");
            decode_bf16_pos(c2[0], &pN, &pD);
            rat_add(&sN, &sD, &pN, &pD, &vaN, &vaD);
            if (!check_bf16_rne(&sN, &sD, c2[1])) return fail("b2 r2 s1");
            decode_bf16_pos(c2[1], &pN, &pD);
            rat_add(&sN, &sD, &pN, &pD, &vbN, &vbD);
            if (!check_bf16_rne(&sN, &sD, c2[2])) return fail("b2 r2 s2");
            /* Row 3: b+b -> c3[0], +b -> c3[1], +a -> c3[2] */
            rat_add(&sN, &sD, &vbN, &vbD, &vbN, &vbD);
            if (!check_bf16_rne(&sN, &sD, c3[0])) return fail("b2 r3 s0");
            decode_bf16_pos(c3[0], &pN, &pD);
            rat_add(&sN, &sD, &pN, &pD, &vbN, &vbD);
            if (!check_bf16_rne(&sN, &sD, c3[1])) return fail("b2 r3 s1");
            decode_bf16_pos(c3[1], &pN, &pD);
            rat_add(&sN, &sD, &pN, &pD, &vaN, &vaD);
            if (!check_bf16_rne(&sN, &sD, c3[2])) return fail("b2 r3 s2");
            for (r2i = 0; r2i < 4; ++r2i) {
                if (!parse_hex_u32(rsh->items[r2i], &rs_codes[r2i])) return fail("b2 rsh");
            }
            if (rs_codes[0] != 0x408Fu || rs_codes[1] != 0x408Fu ||
                rs_codes[2] != c2[2] || rs_codes[3] != c3[2]) return fail("b2 rs_codes");
            for (r2i = 0; r2i < 4; ++r2i) {
                const JVal *rowv = mn->items[r2i];
                if (!rowv || rowv->kind != J_ARR || rowv->len != 4) return fail("b2 row");
                decode_bf16_pos(rs_codes[r2i], &pN, &pD);
                for (c2j = 0; c2j < 4; ++c2j) {
                    uint32_t expected_code = 0;
                    BigU qN, qD;
                    if (!j_to_u64(rowv->items[c2j], &Mnum[r2i][c2j])) return fail("b2 entry");
                    if (Mnum[r2i][c2j] == 231u) expected_code = 0x3E67u;
                    else if (Mnum[r2i][c2j] == 233u) expected_code = 0x3E69u;
                    else if (Mnum[r2i][c2j] == 264u) expected_code = 0x3E84u;
                    else if (Mnum[r2i][c2j] == 266u) expected_code = 0x3E85u;
                    else return fail("b2 unexpected entry");
                    big_mul(&qN, (r2i == c2j) ? &vaN : &vbN, &pD);
                    big_mul(&qD, (r2i == c2j) ? &vaD : &vbD, &pN);
                    if (!check_bf16_rne(&qN, &qD, expected_code)) return fail("b2 quot RNE");
                }
            }
            /* Compute exact 60th integer matrix power using BigU */
            {
                BigU P[4][4], T[4][4], d60, fwdMax, bwdMax, flB, fhB, fdB, blB, bhB, bdB, lhs2, rhs2;
                uint64_t fl = 0, fh = 0, fd = 0, bl = 0, bh = 0, bd = 0;
                for (r2i = 0; r2i < 4; ++r2i)
                    for (c2j = 0; c2j < 4; ++c2j)
                        big_from_u64(&P[r2i][c2j], (r2i == c2j) ? 1u : 0u);
                for (step = 0; step < 60; ++step) {
                    int k3;
                    for (r2i = 0; r2i < 4; ++r2i) {
                        for (c2j = 0; c2j < 4; ++c2j) {
                            BigU accB, prodB;
                            big_zero(&accB);
                            for (k3 = 0; k3 < 4; ++k3) {
                                if (big_mul_u32(&prodB, &P[r2i][k3], (uint32_t)Mnum[k3][c2j])) return fail("b2 mul");
                                if (big_add(&accB, &accB, &prodB)) return fail("b2 add");
                            }
                            T[r2i][c2j] = accB;
                        }
                    }
                    for (r2i = 0; r2i < 4; ++r2i)
                        for (c2j = 0; c2j < 4; ++c2j)
                            P[r2i][c2j] = T[r2i][c2j];
                }
                big_zero(&fwdMax); big_zero(&bwdMax);
                for (r2i = 0; r2i < 4; ++r2i) {
                    BigU rsB, csB;
                    big_zero(&rsB); big_zero(&csB);
                    for (c2j = 0; c2j < 4; ++c2j) {
                        big_add(&rsB, &rsB, &P[r2i][c2j]);
                        big_add(&csB, &csB, &P[c2j][r2i]);
                    }
                    if (big_cmp(&rsB, &fwdMax) > 0) fwdMax = rsB;
                    if (big_cmp(&csB, &bwdMax) > 0) bwdMax = csB;
                }
                big_from_u64(&d60, 1u);
                big_shl_bits(&d60, 600); /* 1024^60 = 2^600 */
                if (!j_to_u64(fb->items[0], &fl) || !j_to_u64(fb->items[1], &fh) || !j_to_u64(fb->items[2], &fd))
                    return fail("b2 fb");
                if (!j_to_u64(bb->items[0], &bl) || !j_to_u64(bb->items[1], &bh) || !j_to_u64(bb->items[2], &bd))
                    return fail("b2 bb");
                big_from_u64(&flB, fl); big_from_u64(&fhB, fh); big_from_u64(&fdB, fd);
                big_from_u64(&blB, bl); big_from_u64(&bhB, bh); big_from_u64(&bdB, bd);
                if (big_mul(&lhs2, &flB, &d60) || big_mul(&rhs2, &fwdMax, &fdB) || big_cmp(&lhs2, &rhs2) >= 0)
                    return fail("b2 fwd lo");
                if (big_mul(&lhs2, &fwdMax, &fdB) || big_mul(&rhs2, &fhB, &d60) || big_cmp(&lhs2, &rhs2) >= 0)
                    return fail("b2 fwd hi");
                if (big_mul(&lhs2, &blB, &d60) || big_mul(&rhs2, &bwdMax, &bdB) || big_cmp(&lhs2, &rhs2) >= 0)
                    return fail("b2 bwd lo");
                if (big_mul(&lhs2, &bwdMax, &bdB) || big_mul(&rhs2, &bhB, &d60) || big_cmp(&lhs2, &rhs2) >= 0)
                    return fail("b2 bwd hi");
                (void)tN; (void)tD;
            }
        }

        /* 4c. Exact minimal BF16 underflow thresholds: FTZ Delta=88/87, IEEE gradual Delta=93/92 */
        {
            const JVal *bfu = obj_get(hw, "bf16_exact_underflow_thresholds");
            BigU eLN, eLD, eUN, eUD, c685, c252, c31967, c11760;
            uint64_t eln = 0, eld = 0, eun = 0, eud = 0;
            uint64_t ftz_e = 0, ftz_u = 0, ftz_s = 0, ieee_e = 0, ieee_u = 0, ieee_s = 0;
            uint32_t h_norm = 0, h_sub = 0;
            BigU mnN, mnD, msN, msD, one, p2;
            if (!bfu) return fail("bf16_exact_underflow_thresholds missing");
            if (!parse_rat_u(obj_get(bfu, "e_rational_lb"), &eLN, &eLD)) return fail("bfu e_lb");
            if (!parse_rat_u(obj_get(bfu, "e_rational_ub"), &eUN, &eUD)) return fail("bfu e_ub");
            big_from_u64(&c685, 685u); big_from_u64(&c252, 252u);
            big_from_u64(&c31967, 31967u); big_from_u64(&c11760, 11760u);
            if (rat_cmp(&eLN, &eLD, &c685, &c252) > 0) return fail("bfu e_lb > 685/252");
            if (rat_cmp(&eUN, &eUD, &c31967, &c11760) < 0) return fail("bfu e_ub < 31967/11760");
            if (!j_to_u64(obj_get(bfu, "e_rational_lb")->items[0], &eln) ||
                !j_to_u64(obj_get(bfu, "e_rational_lb")->items[1], &eld) ||
                !j_to_u64(obj_get(bfu, "e_rational_ub")->items[0], &eun) ||
                !j_to_u64(obj_get(bfu, "e_rational_ub")->items[1], &eud)) return fail("bfu e u64");
            if (!parse_hex_u32(obj_get(bfu, "ftz_min_normal_hex"), &h_norm) ||
                !parse_hex_u32(obj_get(bfu, "ieee_min_subnormal_hex"), &h_sub)) return fail("bfu hex");
            if (!j_to_u64(obj_get(bfu, "ftz_exp2"), &ftz_e) ||
                !j_to_u64(obj_get(bfu, "ftz_delta_underflow"), &ftz_u) ||
                !j_to_u64(obj_get(bfu, "ftz_delta_survives"), &ftz_s) ||
                !j_to_u64(obj_get(bfu, "ieee_flush_exp2"), &ieee_e) ||
                !j_to_u64(obj_get(bfu, "ieee_delta_underflow"), &ieee_u) ||
                !j_to_u64(obj_get(bfu, "ieee_delta_survives"), &ieee_s)) return fail("bfu ints");
            if (!decode_bf16_pos(h_norm, &mnN, &mnD) || !decode_bf16_pos(h_sub, &msN, &msD))
                return fail("bfu decode");
            big_from_u64(&one, 1u);
            big_from_u64(&p2, 1u); big_shl_bits(&p2, (int)ftz_e);
            if (!rat_eq(&mnN, &mnD, &one, &p2)) return fail("bfu min normal != 2^-126");
            big_from_u64(&p2, 1u); big_shl_bits(&p2, (int)(ieee_e - 1));
            if (!rat_eq(&msN, &msD, &one, &p2)) return fail("bfu min subnormal != 2^-133");
            /* FTZ: e_lb^88 > 2^126 and e_ub^87 < 2^126 */
            {
                BigU pN, pD, rhs2;
                if (big_pow_u32(&pN, (uint32_t)eln, (uint32_t)ftz_u) ||
                    big_pow_u32(&pD, (uint32_t)eld, (uint32_t)ftz_u)) return fail("ftz u pow");
                rhs2 = pD; big_shl_bits(&rhs2, (int)ftz_e);
                if (big_cmp(&pN, &rhs2) <= 0) return fail("bf16 FTZ delta underflow failed");
                if (big_pow_u32(&pN, (uint32_t)eun, (uint32_t)ftz_s) ||
                    big_pow_u32(&pD, (uint32_t)eud, (uint32_t)ftz_s)) return fail("ftz s pow");
                rhs2 = pD; big_shl_bits(&rhs2, (int)ftz_e);
                if (big_cmp(&pN, &rhs2) >= 0) return fail("bf16 FTZ delta survives failed");
            }
            /* IEEE gradual: e_lb^93 > 2^134 and e_ub^92 < 2^134 */
            {
                BigU pN, pD, rhs2;
                if (big_pow_u32(&pN, (uint32_t)eln, (uint32_t)ieee_u) ||
                    big_pow_u32(&pD, (uint32_t)eld, (uint32_t)ieee_u)) return fail("ieee u pow");
                rhs2 = pD; big_shl_bits(&rhs2, (int)ieee_e);
                if (big_cmp(&pN, &rhs2) <= 0) return fail("bf16 IEEE delta underflow failed");
                if (big_pow_u32(&pN, (uint32_t)eun, (uint32_t)ieee_s) ||
                    big_pow_u32(&pD, (uint32_t)eud, (uint32_t)ieee_s)) return fail("ieee s pow");
                rhs2 = pD; big_shl_bits(&rhs2, (int)ieee_e);
                if (big_cmp(&pN, &rhs2) >= 0) return fail("bf16 IEEE delta survives failed");
            }
        }

        /* 4d. Permanent underflow trap */
        {
            const JVal *tr = obj_get(hw, "permanent_underflow_trap");
            const JVal *r3 = obj_get(tr, "trap_t1_row3_exact");
            uint64_t lb3 = 0, hor = 0;
            BigU aN, aD, e1, e4, e13;
            int j;
            if (!r3 || r3->kind != J_ARR || r3->len != 4) return fail("trap r3 len");
            if (!j_to_u64(obj_get(tr, "col0_permanent_strict_lb"), &lb3) || lb3 != 3) return fail("trap lb3");
            if (!j_to_u64(obj_get(tr, "verified_horizon_t"), &hor) || hor < 1) return fail("trap hor");
            big_from_u64(&e1, 1u); big_from_u64(&e4, 4u); big_from_u64(&e13, 13u);
            for (j = 0; j < 4; ++j) {
                if (!parse_rat_u(r3->items[j], &aN, &aD)) return fail("trap r3 elem");
                if (!rat_eq(&aN, &aD, (j == 0) ? &e1 : &e4, &e13)) return fail("trap r3 mismatch");
            }
        }
    }

    /* 5. BvN-24 S_4 permutations (bijectivity + 24 distinctness) */
    {
        const JVal *perms = obj_get(root, "bvn24_s4_permutations");
        uint32_t codes[24];
        size_t a, b;
        if (!perms || perms->kind != J_ARR || perms->len != 24) return fail("S4 len != 24");
        for (a = 0; a < 24; ++a) {
            const JVal *p = perms->items[a];
            uint32_t mask = 0, code = 0;
            int j;
            if (!p || p->kind != J_ARR || p->len != 4) return fail("S4 entry len != 4");
            for (j = 0; j < 4; ++j) {
                uint64_t val = 99;
                if (!j_to_u64(p->items[j], &val) || val >= 4) return fail("S4 entry out of range");
                mask |= (1u << (uint32_t)val);
                code = (code << 2) | (uint32_t)val;
            }
            if (mask != 0xFu) return fail("S4 entry not bijective");
            for (b = 0; b < a; ++b) {
                if (codes[b] == code) return fail("S4 duplicate permutation");
            }
            codes[a] = code;
        }
    }

    /* 6. Dual-Newton 3x3 Cramer exact witness */
    {
        const JVal *dn = obj_get(root, "dual_newton_3x3_cramer");
        const JVal *pmat = obj_get(dn, "col_stochastic_P_num");
        const JVal *lamJ = obj_get(dn, "damping_lam");
        const JVal *detJ = obj_get(dn, "det_exact");
        const JVal *duJ = obj_get(dn, "step_du_exact");
        const JVal *descJ = obj_get(dn, "directional_deriv_exact");
        int64_t Pden = 0, lamN = 0, lamD = 0;
        Q64 P[4][4], r[4], g[3], h00, h11, h22, h01, h02, h12, lam;
        Q64 c00, c01, c02, c11, c12, c22, det;
        int row, col;
        if (!j_to_i64(obj_get(dn, "col_stochastic_P_den"), &Pden) || Pden <= 0) return fail("dn Pden");
        if (!pmat || pmat->kind != J_ARR || pmat->len != 4) return fail("dn Pmat");
        for (row = 0; row < 4; ++row) {
            if (!pmat->items[row] || pmat->items[row]->len != 4) return fail("dn Prow");
            for (col = 0; col < 4; ++col) {
                int64_t v = 0;
                if (!j_to_i64(pmat->items[row]->items[col], &v) || v <= 0) return fail("dn P entry");
                P[row][col] = q64_mk(v, Pden);
            }
        }
        for (col = 0; col < 4; ++col) {
            Q64 cs = q64_mk(0, 1);
            for (row = 0; row < 4; ++row) cs = q64_add(cs, P[row][col]);
            if (cs.n != 1 || cs.d != 1) return fail("dn P not col-stochastic");
        }
        if (!lamJ || lamJ->len != 2 || !j_to_i64(lamJ->items[0], &lamN) || !j_to_i64(lamJ->items[1], &lamD) || lamN <= 0 || lamD <= 0)
            return fail("dn lam");
        lam = q64_mk(lamN, lamD);
        for (row = 0; row < 4; ++row) {
            r[row] = q64_mk(0, 1);
            for (col = 0; col < 4; ++col) r[row] = q64_add(r[row], P[row][col]);
        }
        for (row = 0; row < 3; ++row) g[row] = q64_sub(r[row], q64_mk(1, 1));
        h00 = q64_add(r[0], lam); h11 = q64_add(r[1], lam); h22 = q64_add(r[2], lam);
        h01 = q64_mk(0, 1); h02 = q64_mk(0, 1); h12 = q64_mk(0, 1);
        for (col = 0; col < 4; ++col) {
            h00 = q64_sub(h00, q64_mul(P[0][col], P[0][col]));
            h11 = q64_sub(h11, q64_mul(P[1][col], P[1][col]));
            h22 = q64_sub(h22, q64_mul(P[2][col], P[2][col]));
            h01 = q64_sub(h01, q64_mul(P[0][col], P[1][col]));
            h02 = q64_sub(h02, q64_mul(P[0][col], P[2][col]));
            h12 = q64_sub(h12, q64_mul(P[1][col], P[2][col]));
        }
        c00 = q64_sub(q64_mul(h11, h22), q64_mul(h12, h12));
        c01 = q64_sub(q64_mul(h02, h12), q64_mul(h01, h22));
        c02 = q64_sub(q64_mul(h01, h12), q64_mul(h02, h11));
        c11 = q64_sub(q64_mul(h00, h22), q64_mul(h02, h02));
        c12 = q64_sub(q64_mul(h01, h02), q64_mul(h00, h12));
        c22 = q64_sub(q64_mul(h00, h11), q64_mul(h01, h01));
        det = q64_add(q64_add(q64_mul(h00, c00), q64_mul(h01, c01)), q64_mul(h02, c02));
        if (det.n <= 0) return fail("dn det <= 0");
        {
            BigU detN, detD, eDetN, eDetD;
            if (!parse_rat_u(detJ, &eDetN, &eDetD)) return fail("dn det_exact");
            big_from_u64(&detN, (uint64_t)det.n);
            big_from_u64(&detD, (uint64_t)det.d);
            if (!rat_eq(&detN, &detD, &eDetN, &eDetD)) return fail("dn det mismatch");
        }
        {
            /* Verify du = -adj(H)*g / det and directional derivative g^T du < 0 via exact BigU */
            Q64 num_du[3];
            Q64 num_desc;
            num_du[0] = q64_add(q64_add(q64_mul(c00, g[0]), q64_mul(c01, g[1])), q64_mul(c02, g[2]));
            num_du[1] = q64_add(q64_add(q64_mul(c01, g[0]), q64_mul(c11, g[1])), q64_mul(c12, g[2]));
            num_du[2] = q64_add(q64_add(q64_mul(c02, g[0]), q64_mul(c12, g[1])), q64_mul(c22, g[2]));
            if (!duJ || duJ->kind != J_ARR || duJ->len != 3) return fail("dn step_du len");
            for (row = 0; row < 3; ++row) {
                const JVal *pair = duJ->items[row];
                int neg_exp;
                BigU eN, eD, cN, cD, dN, dD;
                if (!pair || pair->kind != J_ARR || pair->len != 2) return fail("dn du pair");
                if (pair->items[0]->kind != J_INT || pair->items[1]->kind != J_INT || pair->items[1]->neg)
                    return fail("dn du pair types");
                neg_exp = pair->items[0]->neg;
                if (!big_parse_dec(&eN, pair->items[0]->str) || !big_parse_dec(&eD, pair->items[1]->str))
                    return fail("dn du parse");
                /* Expected du = -num_du[row] / det */
                {
                    int64_t sn = -num_du[row].n;
                    int neg_calc = (sn < 0);
                    uint64_t abs_sn = (uint64_t)(neg_calc ? -sn : sn);
                    if (abs_sn != 0 && neg_calc != neg_exp) return fail("dn du sign mismatch");
                    big_from_u64(&cN, abs_sn);
                    big_from_u64(&dN, (uint64_t)det.d);
                    big_mul(&cN, &cN, &dN);
                    big_from_u64(&cD, (uint64_t)num_du[row].d);
                    big_from_u64(&dD, (uint64_t)det.n);
                    big_mul(&cD, &cD, &dD);
                    if (!rat_eq(&cN, &cD, &eN, &eD)) return fail("dn du value mismatch");
                }
            }
            num_desc = q64_add(q64_add(q64_mul(g[0], num_du[0]), q64_mul(g[1], num_du[1])), q64_mul(g[2], num_du[2]));
            /* Directional deriv = -num_desc / det < 0 <=> num_desc > 0 */
            if (num_desc.n <= 0) return fail("dn directional deriv not strictly negative");
            if (!descJ || descJ->kind != J_ARR || descJ->len != 2 || !descJ->items[0]->neg)
                return fail("dn directional_deriv_exact not negative");
            {
                BigU eN, eD, cN, cD, dN, dD;
                if (!big_parse_dec(&eN, descJ->items[0]->str) || !big_parse_dec(&eD, descJ->items[1]->str))
                    return fail("dn desc parse");
                big_from_u64(&cN, (uint64_t)num_desc.n);
                big_from_u64(&dN, (uint64_t)det.d);
                big_mul(&cN, &cN, &dN);
                big_from_u64(&cD, (uint64_t)num_desc.d);
                big_from_u64(&dD, (uint64_t)det.n);
                big_mul(&cD, &cD, &dD);
                if (!rat_eq(&cN, &cD, &eN, &eD)) return fail("dn directional deriv value mismatch");
            }
        }
    }

    printf("C99 STRICT VERIFIER PASS (zero-float, zero-__int128): %s\n", path);
    free(buf);
    return 0;
}

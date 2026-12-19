"""Finite checks for the shared-prime construction. Run with Python 3.10+.

The decoding test uses an explicit delayed map as a stand-in for the marked
graph. It checks the recovery argument, not the infinite construction.
"""

from math import gcd


def crt(a, m, b, n):
    """Return the representative in [0, mn) for two coprime moduli."""
    a %= m
    return a + m * (((b - a) * pow(m, -1, n)) % n)


def check(p, q, L):
    r = q
    while (factor := gcd(p, r)) > 1:
        r //= factor
    s = q // r
    assert r > 1 and gcd(r, p * s) == 1
    b = 3 * L
    U, V, S, Q = r**L, r**(2 * L), s**b, q**b
    assert Q == U * V * S

    def least_digit(c, h, m):
        # h is the q-prefix, c its prescribed s-component one block ahead.
        assert (c - h) % s**m == 0
        return ((c - h) // s**m * pow(r**m, -1, S)) % S

    def check_block(m, t, c, exponent):
        # Enumerate every next r-block, then read the q-block by CRT.
        g = pow(p, exponent, r**(m + b))
        h = crt(c, s**m, g * t, r**m)
        digits = []
        for z in range(r**b):
            u = crt(c, s**(m + b), g * (t + r**m * z), r**(m + b))
            assert u % q**m == h
            digits.append(u // q**m)
        first = least_digit(c, h, m)
        assert sorted(digits) == list(range(first, Q, S))
        for size in (U, V):
            choices = [z for z, d in enumerate(digits) if d < size * S]
            assert len(choices) == size
            assert {z % size for z in choices} == set(range(size))

    # All next s-blocks over one nonzero prefix, then every phase with
    # zero s-component and both positive and negative powers of p.
    for k in range(S):
        check_block(b, r**b - 1, s**b - 1 + k * s**b, 0)
    for phase in range(b):
        m = (-phase) % b
        for exponent in (-2, 0, 3):
            check_block(m, r**m - 1, 0, exponent)

    sums = {x + y for x in range(V * S) for y in range(U * S)}
    assert sums == set(range((U + V) * S - 1))
    for carry in (0, 1):
        assert max(sums) + carry < Q

    # Two aligned T_2 blocks, with a different multiplier on each.
    leaves = [0]
    for m, exponent in ((0, -2), (b, 3)):
        g = pow(p, exponent, r**(m + b))
        leaves = [
            t + r**m * z
            for t in leaves
            for z in range(r**b)
            if crt(0, s**(m + b), g * (t + r**m * z), r**(m + b))
            // q**m < V * S
        ]
    assert len(leaves) == V**2

    n = 2 * b
    M, N = (p * s)**n, r**n

    def w(t):
        # w(t) modulo s^(m+b) depends only on t modulo r^m.
        return S * sum((t // r**i % r) * s**i for i in range(n - b))

    def encode(c, t):
        x = crt(w(t), M, t, N)
        y_p = (c - w(t)) % M
        h = 0
        for m in range(0, n, b):
            # Independent search for the smallest compatible Y digit.
            d = next(d for d in range(S) if (h + q**m * d - y_p) % s**(m + b) == 0)
            h += q**m * d
        y = crt(y_p, M, h, N)
        assert y % q**n == h
        return (x + y) % (M * N)

    def decode(total):
        c = total % M
        h = t = 0
        for m in range(0, n, b):
            h += q**m * least_digit(c - w(t), h, m)
            t = (total - h) % r**(m + b)
        return c, t

    for c in (0, 1, M // 3, M - 1):
        for t in leaves:
            assert decode(encode(c, t)) == (c, t)
    print(f"PASS  p={p} q={q} r={r} s={s} L={L}  U={U} V={V}  decoded={4 * len(leaves)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are enabled.")
    for case in ((2, 6, 1), (6, 15, 1), (5, 30, 1), (3, 6, 1),
                 (2, 12, 1), (2, 6, 2), (2, 3, 1)):
        check(*case)

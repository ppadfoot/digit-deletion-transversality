#!/usr/bin/env python3
"""Finite checks for the alternating walk. Run with Python 3.10+.

Enumerate every path of six steps for small, nonuniform edge laws.
Probabilities are rational. Only the entropy comparisons use floats.
These checks concern the finite walk identities, not the limiting theorem.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from math import fsum, gcd, isclose, log


def entropy(law):
    assert sum(law.values()) == 1
    return -fsum(float(t) * log(float(t)) for t in law.values())


def check(p, q, m):
    assert gcd(p, q) == 1
    P, Q, L = p**m, 1, 0
    while Q * q <= P:
        Q *= q
        L += 1
    assert 4 <= Q <= P < Q * q
    inv = pow(q, -1, P)

    # Generate edges by actual digit deletion, retaining selected endpoints.
    # The left and right vertices are separate copies of the residue space.
    left = (0, 1, Q - 1, P - 1)
    right = {b * pow(Q, -1, P) % P for b in (0, 1, 1 - Q, P - 2)}
    weights = {}
    for c in left:
        for u in range(Q):
            d, word = c, u
            for _ in range(L):
                word, digit = divmod(word, q)
                d = (d - digit) * inv % P
            if d in right:
                weights[c, u, d] = 1 + (2 * c + 3 * u + d) % 11
    total = sum(weights.values())
    pi = {edge: Fraction(w, total) for edge, w in weights.items()}
    marginals = (Counter(), Counter())
    for (c, u, d), mass in pi.items():
        marginals[0][c] += mass
        marginals[1][d] += mass
    assert marginals[0] != marginals[1]

    # A starting vertex and the labels must determine the entire path.
    paths = {(c, ()): (c, mass) for c, mass in marginals[0].items()}
    steps = 6
    for step in range(steps):
        side = step % 2
        following, traversed = {}, Counter()
        for (start, labels), (z, mass) in paths.items():
            for (c, u, d), weight in pi.items():
                if z != (c, d)[side]:
                    continue
                dest = (d, c)[side]
                recovered = (Q * z + u) if side else (z - u) * pow(Q, -1, P)
                assert recovered % P == dest
                prob = mass * weight / marginals[side][z]
                key = start, labels + (u,)
                assert key not in following
                following[key] = dest, prob
                traversed[c, u, d] += prob
        assert traversed == pi
        paths = following

    # Compare H(labels | start) to the sum of the one-step entropies.
    h0, h1 = map(entropy, marginals)
    h_path = entropy({key: mass for key, (_, mass) in paths.items()}) - h0
    expected = (steps // 2) * (2 * entropy(pi) - h0 - h1)
    assert isclose(h_path, expected, abs_tol=1e-12, rel_tol=0)

    final, endpoints, sums = Counter(), Counter(), Counter()
    fibers = defaultdict(set)
    for (start, labels), (end, mass) in paths.items():
        signed = sum(labels[1::2]) - sum(labels[::2])
        assert (end - start - signed) % P == 0
        assert abs(signed) < steps * Q
        fibers[signed % P].add(signed % Q)
        final[end] += mass
        endpoints[start, end] += mass
        sums[start, signed % Q] += mass
    assert final == marginals[0]
    largest = max(map(len, fibers.values()))
    assert largest <= 2 * steps + 1
    assert entropy(sums) <= entropy(endpoints) + log(largest) + 1e-12
    print(f"PASS  p={p} q={q} m={m} L={L}  paths={len(paths)}  max fiber={largest}")
    return largest


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are enabled.")
    cases = ((2, 3, 5), (3, 2, 3), (4, 9, 5), (25, 6, 2), (6, 35, 4), (35, 6, 2))
    # Include paths for which the residue modulo P leaves genuine ambiguity.
    assert max(check(*case) for case in cases) > 1

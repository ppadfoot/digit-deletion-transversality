#!/usr/bin/env python3
"""Exhaustive finite-prefix checks for Section 3. Requires Python 3.10+.

Work modulo q**n, reading digits from the least significant end.
Intersecting prefix sets gives an upper bound for prefixes of the
intersection. These finite tests make no inference about limiting dimensions.
"""

from itertools import groupby
from math import gcd


def free_words(q: int, positions) -> set[int]:
    words = {0}
    for i in positions:
        words = {w + d * q**i for w in words for d in range(q)}
    return words


def language(name: str, q: int, n: int) -> set[int]:
    """All allowed prefixes. Each has an extension by zeros."""
    if name == "parity":
        return free_words(q, range(0, n, 2)) | free_words(q, range(1, n, 2))
    assert name in ("Cantor", "no-adjacent")
    words = {0}
    for i in range(n):
        # A new 1 is allowed everywhere in the Cantor case, and only
        # after a zero in the binary shift forbidding the word 11.
        words |= {w + q**i for w in words
                  if name == "Cantor" or i == 0 or w < q ** (i - 1)}
    return words


def mask(name: str, n: int) -> list[bool]:
    active = []
    j = 1
    while len(active) < n:
        if name == "Cantor":
            # floor(j * (1 - log_3 2)), computed by integer comparisons.
            count = sum(3**i * 2**j <= 3**j for i in range(1, j + 1))
        elif name == "parity":
            count = j // 2
        else:
            count = 2 * j // 3
        active.extend(i < count for i in range(j))
        j += 1
    return active[:n]


def check(name: str, p: int, q: int, n: int) -> None:
    assert gcd(p, q) == 1
    modulus = q**n
    active = mask(name, n)
    positions = [i for i in range(n) if active[i]]
    T = free_words(q, positions)
    B = language(name, q, n)
    assert {w // q for w in B} == language(name, q, n - 1)

    def retain(w):
        return sum((w // q**i % q) * q**i for i in positions)

    # The two coordinate restrictions stay in B. Addition on disjoint
    # supports retains exactly the product count at every prefix depth.
    A = {retain(w) for w in B}
    other = {w - retain(w) for w in B}
    assert A == B & T and other <= B
    assert len(B) <= len(A) * len(other)
    disjoint_sums = {t + w for t in T for w in other}
    assert B <= disjoint_sums and max(disjoint_sums) < modulus
    def count(words, depth):
        return len({w % (q**depth) for w in words})

    for k in range(n + 1):
        assert count(disjoint_sums, k) == count(T, k) * count(other, k)

    pieces = []
    start = 0
    for enabled, group in groupby(active):
        h = len(list(group))
        pieces.append((enabled, q**start, q**h))
        start += h
    assert start == n

    # D*z = E*t + F, with E/D a positive, negative or zeroth power of p.
    maps = [(1, 1, 0), (1, p**2, -1), (p, p**2, 1), (p**2, 1, -1)]
    carries = set()
    for D, E, F in maps:
        inverse = pow(D, -1, modulus)
        images = {t: ((E * t + F) * inverse) % modulus for t in T}
        Z = set(images.values())
        assert all(count(Z, k) == count(T, k) for k in range(n + 1))
        sums = {(z + w) % modulus for z in Z for w in B}
        if (D, E, F) == (1, 1, 0):
            assert disjoint_sums <= sums

        intersection_bound = sum_bound = 1
        for enabled, low, size in pieces:
            # low = q**i and size = q**h for the piece [i,i+h).
            b_blocks = {w // low % size for w in B}
            if enabled:
                intersection_bound *= len(b_blocks)
                sum_bound *= size
                continue

            z_blocks = set()
            for t, z in images.items():
                assert t // low % size == 0
                rhs, rem = divmod(E * (t % low) + F - D * (z % low), low)
                assert rem == 0 and abs(rhs) <= abs(E) + abs(F) + D
                block = z // low % size
                assert (D * block - rhs) % size == 0
                z_blocks.add(block)
            assert len(z_blocks) <= 2 * (abs(E) + abs(F) + D) + 1

            # Compare the actual sum digit block with the two input
            # blocks and the carry contributed by all preceding digits.
            for z in Z:
                for w in B:
                    carry = ((z % low) + (w % low)) // low
                    carries.add(carry)
                    actual = ((z + w) % modulus) // low % size
                    assert actual == (z // low + w // low + carry) % size
            possible = {(a + b + c) % size for a in z_blocks for b in b_blocks
                        for c in (0, 1)}
            assert {w // low % size for w in sums} <= possible
            intersection_bound *= len(z_blocks)
            assert len(possible) <= 2 * len(z_blocks) * len(b_blocks)
            sum_bound *= len(possible)

        assert len(Z & B) <= intersection_bound
        assert len(sums) <= sum_bound
    assert carries == {0, 1}
    print(f"PASS  {name}  p={p} q={q} n={n}  "
          f"|T|={len(T)} |B|={len(B)}  maps={len(maps)}  carries=0,1")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are enabled.")
    check("Cantor", 2, 3, 11)
    check("parity", 3, 2, 13)
    check("parity", 3, 4, 7)
    check("no-adjacent", 3, 2, 11)

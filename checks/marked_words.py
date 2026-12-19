#!/usr/bin/env python3
"""Finite checks for the marked-word construction. Run with Python 3.10+.

Construct levels 1 and 2 for every input residue, including for composite
bases. A word is the sorted tuple of positions of its nonzero base-p digits.
All these digits are 1: the only nonzero seed is B_0 = 1 and the slots are
disjoint. This representation keeps the cuts exact even for very long words.
"""

from math import gcd

Word = tuple[int, ...]


def shift(word: Word, offset: int) -> Word:
    return tuple(i + offset for i in word)


def tail(word: Word, cut: int) -> Word:
    return tuple(i - cut for i in word if i >= cut)


def residue(word: Word, p: int, modulus: int) -> int:
    return sum(pow(p, i, modulus) for i in word) % modulus


def check_word(word: Word, length: int) -> None:
    assert all(0 <= i < length for i in word)
    assert all(i < k for i, k in zip(word, word[1:]))


def runs(p: int, r: int, j: int, length: int, aux: Word) -> tuple[int, dict[int, Word]]:
    """Build a representative of every allowed residue by filling actual slots."""
    base = r ** (j * (j + 1) // 2)
    span = r ** (j + 2)
    modulus = base * span
    assert residue(aux, p, base * r) == base
    m = 0
    while p**m < span:
        m += 1
    e = sum(gcd(a, span) == 1 for a in range(span))
    stride = e * ((length + e - 1) // e)
    end = 0
    starts = []
    for i in range(m):
        group = []
        for k in range(p - 1):
            pos = ((p - 1) * i + k) * stride + i
            assert pos >= end and (pos - i) % e == 0
            assert pow(p, pos, span) == pow(p, i, span)
            group.append(pos)
            end = pos + length
        starts.append(group)
    assert length <= end <= (p - 1) * m * (length + e)

    table = {}
    for x in range(span):
        digits = x
        positions = []
        for group in starts:
            digits, count = divmod(digits, p)
            for pos in group[:count]:
                positions.extend(shift(aux, pos))
        assert digits == 0
        word = tuple(positions)
        check_word(word, end)
        value = residue(word, p, modulus)
        assert value == x * residue(aux, p, modulus) % modulus
        table[value] = word
    assert set(table) == set(range(0, modulus, base))
    return end, table


def check_case(p: int, r: int, s: int, C: int, d: int) -> int:
    """Check all marked words, including every extension of each previous input."""
    assert p > 1 and r > 1 and gcd(p, r) == 1
    assert C >= 1 and d >= 1 and s >= 1 and p**C % s == 0
    initial = length = 10 * (C + 1) * (d + 1)
    cut = 0
    aux = (0,)
    marked = [()]
    checked = 0
    for j in range(2):
        n = j * (j + 1) // 2
        next_n = n + j + 1
        target = r**next_n
        run_length, table = runs(p, r, j, length, aux)
        aux = table[target]
        assert residue(aux, p, r * target) == target
        next_length = 2 * run_length + length
        next_cut = run_length + cut
        width = length - cut
        assert length >= 3**j * initial and 2 * width >= length
        assert width >= C * (next_n + d)
        inverse = pow(pow(p, width, target), -1, target)
        next_marked = []
        for t in range(target):
            core = marked[t % (r**n)]
            previous = tail(core, cut)
            high = table[(t - residue(previous, p, target)) * inverse % target]
            upper = shift(core, run_length) + shift(high, run_length + length)
            low = table[-residue(upper, p, target) % target]
            word = low + upper
            check_word(word, next_length)
            assert residue(word, p, target) == 0
            current = tail(word, next_cut)
            assert residue(current, p, target) == t
            # Compare the entire inherited p-adic prefix, including its zeros.
            assert tuple(i for i in current if i < width) == previous
            for m in range(n, next_n):
                mod = s ** (m + d)
                assert residue(current, p, mod) == residue(previous, p, mod)
            next_marked.append(word)
        assert next_marked[0] == ()  # w(0) = 0 at each finite stage.
        checked += target
        length, cut, marked = next_length, next_cut, next_marked

        # The short s-adic prefixes above vanish because L_0 is large.
        # Also test a longer, nonzero one. Input p^L_0 mod r selects the
        # high run 1 at level 1, so that its tail has value exactly p^L_0.
        if s > 1:
            t0 = pow(p, initial, r)
            if j == 0:
                assert tail(marked[t0], cut) == (initial,)
            h = 1
            while pow(p, initial, s**h) == 0:
                h += 1
            assert h > d and length - cut >= C * h
            for t in range(t0, len(marked), r):
                assert residue(tail(marked[t], cut), p, s**h) == pow(p, initial, s**h)

    print(f"p={p}, q={r*s}, r={r}, s={s}, C={C}, d={d}: {checked} marked words OK")
    return checked


def main() -> None:
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are enabled.")
    # (p, r, s, C, d), with q = r*s. Include s = 1, s > 1 and s not dividing p.
    cases = [
        (2, 3, 1, 1, 3),
        (3, 2, 1, 1, 3),
        (4, 9, 1, 1, 3),
        (5, 6, 1, 1, 3),
        (2, 3, 2, 1, 3),
        (6, 5, 3, 1, 3),
        (2, 3, 4, 2, 4),
        (3, 4, 9, 2, 6),
    ]
    total = sum(check_case(*case) for case in cases)
    print(f"Passed: {total} marked words in {len(cases)} cases, two levels each.")


if __name__ == "__main__":
    main()

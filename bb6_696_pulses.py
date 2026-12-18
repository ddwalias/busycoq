"""Reproduce the one-block calculations of section 28 using Python 3.10+.

Integers encode GF(2)[y] with the constant term in bit zero. No use of the
blank-tape seed. The exhaustive loop checks both inputs and all high padding.
"""

from collections import Counter
from math import comb


def prefix(q, length):
    """Cumulative XOR through length bits, from the low end."""
    s = 1
    mask = (1 << length) - 1
    while s < length:
        q ^= (q << s) & mask
        s *= 2
    return q & mask


def column(q, v, a):
    assert q & 1 and q.bit_length() <= v and a in (0, 1)
    u = prefix(q ^ a, v)
    if not u:
        assert (q, a) == (1, 1)
        return None
    b = u >> (v - 1)
    m = (u & -u).bit_length() - 1
    assert (u ^ (u << 1)) == (q ^ a ^ (b << v))
    return u >> m, m, b


def forecast(q):
    """The end includes the emptying input. Its distance is left undefined."""
    entries = []
    while q != 1:
        a = q.bit_count() & 1
        q, m, b = column(q, q.bit_length(), a)
        assert b == 0 and (m > 0) == bool(a)
        entries.append((a, m))
    return tuple(entries) + ((1, None),)


def decode(seq):
    assert seq[-1] == (1, None)
    q = 1
    for a, m in reversed(seq[:-1]):
        assert (m > 0) == bool(a)
        q = a ^ ((q ^ (q << 1)) << m)
    return q


def cost(n):
    """Sum of the populations of x^i for 0 <= i < n."""
    return sum(1 << i.bit_count() for i in range(n))


def check(q, v, word):
    a = word[0][0]
    r = column(q, v, a)
    if len(word) == 1:
        assert r is None
        u = 0
    else:
        w, n, b = r
        assert b == 0 and n == word[0][1] and forecast(w) == word[1:]
        u = w << n
    w, m, b = column(q, v, 1 - a)
    assert b == 1 and (u ^ (w << m)) == (1 << v) - 1
    assert u.bit_count() + w.bit_count() == v
    after = forecast(w)
    assert v <= cost(len(word) - 1) + cost(len(after))
    return after


def exhaustive(limit=14):
    count = 0
    for d in range(limit + 1):
        hist = Counter()
        for mid in range(1 << max(0, d - 1)):
            q = 1 | (mid << 1) | (1 << d)
            word = forecast(q)
            assert decode(word) == q
            assert d == len(word) - 1 + sum(m for _, m in word[:-1])
            hist[len(word)] += 1
            for v in range(d + 1, limit + 2):
                check(q, v, word)
                count += 1
        expect = {k: comb(d - 1, k - 2) for k in range(2, d + 2)} if d else {1: 1}
        assert hist == expect
    print(f"Verified {1 << limit} polynomials, {count} padded words, both inputs")


def doubling(tiles, p):
    """A tile is a list of triples (chain, x exponent, local y exponent)."""
    old = tiles + [[(0, p, 0)], [(1, p, 0)]]
    result = []
    for i in range(0, len(old) - 1, 2):
        result.append(old[i] + [(c, j, m + p) for c, j, m in old[i + 1]])
    result.extend([(c, j + p, m) for c, j, m in tile] for tile in tiles)
    return result


def xpow(j):
    u = 1
    while j:
        bit = j & -j
        u ^= u << bit
        j -= bit
    return u


def example(p, tiles):
    # The first start belongs to B and the final segment is B_p.
    assert p >= 2 and tiles
    swap = tiles[0][0][0]
    exps = [[], []]
    for h, tile in enumerate(tiles):
        z = 0
        for c, j, n in tile:
            assert 1 <= j < p and 0 <= n <= p - j
            exps[c ^ swap].append((j, n + p * h))
            z ^= xpow(j) << n
        assert z == 1 ^ (1 << p)
    # Chain zero is B. Chain one is A.
    exps[1].append((p, p * len(tiles)))
    exps[0].append((p, p * (len(tiles) + 1)))
    v = p * (len(tiles) + 2)
    b, a = exps
    assert b[0][1] == 0 and a[0][1] > 0
    for terms in exps:
        assert all(j < k and n < m for (j, n), (k, m) in zip(terms, terms[1:]))
    q = 1
    for j, n in a:
        q ^= xpow(j) << n
    w = 0
    for j, n in b:
        w ^= xpow(j - 1) << n
    assert column(q, v, 0) == (w, 0, 1)
    before = forecast(q)
    assert len(before) == p + 1 and len(check(q, v, before)) == p
    print(f"P={p:4d}  tiles={len(tiles):3d}  v={v:6d}  lengths=({p+1},{p})")


if __name__ == "__main__":
    exhaustive()
    p, tiles = 1, []
    for _ in range(9):
        expected = len(tiles) + 1 + len(tiles) // 2
        tiles = doubling(tiles, p)
        p *= 2
        assert len(tiles) == expected
        example(p, tiles)

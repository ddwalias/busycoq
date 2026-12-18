"""Checks for the no-reset argument in BB6-696-rule-102.md, section 24.

Run with Python 3.10 or later, assertions enabled. Only the first 121 tests
are used as finite base cases in the argument. The other checks exercise its
identities and special cases. None of these tests decides the blank tape.
Bit i of a nonnegative integer represents the coefficient of degree i.
"""

from itertools import count


def valuation(f):
    assert f > 0
    return (f & -f).bit_length() - 1


def times_g(f, n):
    """Multiply by (1+t)^n over GF(2)."""
    assert n >= 0
    while n:
        k = n & -n
        f ^= f << k
        n -= k
    return f


def remove_g(f):
    """Extract all factors of 1+t by exact division."""
    assert f
    j = 0
    while f.bit_count() % 2 == 0:
        b = f >> 1
        k = 1
        while k < f.bit_length():
            b ^= b >> k
            k *= 2
        assert b ^ (b << 1) == f
        f = b
        j += 1
    return j, f


def homogeneous():
    d = 1
    for n in count(7):
        c = d ^ 3 ^ (1 << n)
        m = valuation(c)
        j, after = remove_g(c >> m)
        assert min(j, m) > 0
        assert after.bit_length() == n + 1 - j - m
        assert after & 1 and after.bit_count() % 2 == 1
        assert (times_g(after, j) << m) ^ 3 ^ (1 << n) == d
        yield n, d, j, m
        d = after


def reverse(a, n, j):
    """Reverse one contact from scale n to n-1, returning q and A."""
    f = times_g(a, j) ^ 1 ^ (3 << (n - 2))
    q = valuation(f)
    return q, f >> q


def reciprocal(d):
    return int(bin(d)[2:][::-1], 2)


def finite_cases():
    rows = []
    for n, d, j, m in homogeneous():
        if n > 127:
            break
        rows.append((n, d, j, m))
    assert len(rows) == 121
    assert [n for n, d, _, _ in rows if d == 1] == [7]
    for (n, d, j, m), (_, after, _, _) in zip(rows, rows[1:]):
        q, a = reverse(reciprocal(after), n + 1, j)
        assert q == n - (d.bit_length() - 1) and a == reciprocal(d)
    return rows


def all_crossings(n):
    """Enumerate all reverse prefixes through the first two high inputs.

    No initial choice of j or subsequent power-of-two form is assumed.
    Only the two coefficients which must vanish to have q>=3 are used
    for pruning. At these scales n never falls below 7 on this search.
    """
    stack = [(1, n, (), 0, None)]
    while stack:
        a, q, path, total, target = stack.pop()
        if target is not None and total >= target:
            yield path
            continue
        i = len(path)
        assert n - i > 7
        b1 = (a >> 1) & 1
        b2 = (a >> 2) & 1
        residue = b1 + 2 * (b1 ^ b2)
        for j in range(residue or 4, q - 1, 4):
            q1, a1 = reverse(a, n - i, j)
            assert q1 >= 3
            limit = target if i else n - 3 + q1
            stack.append((a1, q1, path + (j,), total + q1, limit))


def forced_path(e):
    return tuple(1 << i for i in reversed(range(e)))


def power_case(e):
    n = 1 << e
    p, r, u = n // 2, n // 4, n // 8
    a, q = 1, n
    for i, j in enumerate(forced_path(e)):
        assert 1 <= j <= q - 2
        q, a = reverse(a, n - i, j)
        assert q == (j if j >= 4 else 3 if j == 2 else p - 2)
    pairs = sum(1 << (p - (p >> i) - i) for i in range(e - 2))
    assert a == times_g(pairs, 1) ^ (1 << (p - e + 2))
    q, a = reverse(a, n - e, r - 1)
    assert q == r - 1 and valuation(a ^ 3 ^ (1 << (u - 1))) >= u - 1 + 7
    q, a = reverse(a, n - e - 1, u - 1)
    assert q == u - 1 and (times_g(a, 1) & 127) == 7
    for j in range(1, min(9, q - 1)):
        v, b = reverse(a, n - e - 2, j)
        if v >= 3:
            assert j % 4 == 2 and v == 3
            assert reverse(b, n - e - 3, 1)[0] < 3


def columns(limit):
    """Cross-check the ideal words and the two opposite input pulses."""
    pulses, resets, rights = {}, [], {}
    pos = 0
    for n, d, j, m in homogeneous():
        if pos > limit:
            break
        pulses[pos], rights[pos] = m, d
        pos += j
    w, width = 1, 7
    for z in range(limit + 1):
        a = int(z - 1 in pulses)
        b = a ^ (w.bit_count() & 1)
        assert b == int(z in pulses)
        if not a and b:
            assert w == rights[z]
        if w == 1:
            resets.append(z)
        elif z > 0:
            # A zero word after prefix XOR occurs exactly for w == input.
            assert w ^ a and w ^ (1 - a)
        u = w ^ a
        shift = 1
        while shift < width:
            u ^= u << shift
            shift *= 2
        u &= (1 << width) - 1
        m = valuation(u)
        assert m == pulses.get(z - 1, 0)
        w = u >> m
        width += b + pulses.get(z, 0) - m
    assert resets == [0]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that checks are active.")
    rows = finite_cases()
    print("Scales 7..127 with D=1:", [n for n, d, _, _ in rows if d == 1])
    for n in range(128, 513):
        expected = [forced_path(n.bit_length() - 1)] if not n & (n - 1) else []
        assert list(all_crossings(n)) == expected
    print("Complete reverse searches through the second input passed at 128..512.")
    for e in range(7, 17):
        power_case(e)
    print("Forced path and low coefficients passed for N=2^e, e=7..16.")
    columns(4096)
    print("Ideal columns 0..4096 passed. Only age zero had word 1.")

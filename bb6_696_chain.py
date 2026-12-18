"""Reproduce the variable-width counterexamples in BB6-696-rule-102.md.

Each witness has a finite nonblank initial tape. The simulator uses the
twelve transitions literally. Run with Python 3.10 or later, assertions on.
"""

from bb6_696_resets import homogeneous

MACHINE = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
FRAME29 = "111111111111111011111111100110101111"


def inv(k, size):
    """First size coefficients of (1+u)^(-k)."""
    return sum(1 << i for i in range(size) if not i & (k - 1))


def supply(times, moves, padding):
    """Polynomial for D, with independently prescribed low and high bits."""
    right = []
    retreat = deletion = 0
    for n, _, j, m in homogeneous():
        t = retreat + deletion + n - 2
        right.append((t, retreat))
        if t >= times[-1]:
            break
        retreat += j
        deletion += m
    low = 0
    for t, a in right:
        low ^= inv(t + 1, retreat + 1 - a) << a
    # The high word is in reciprocal order. Its last bit may be zero.
    high = 0
    for t, a in zip(times, moves):
        high ^= inv(t, moves[-1] + 1 - a) << a
    reverse_high = int(format(high, "0%db" % (moves[-1] + 1))[::-1], 2)
    middle = (1 << padding) - 1
    result = ((reverse_high << padding) | middle) << (retreat + 1) | low
    assert result.bit_length() == moves[-1] + 1 + padding + retreat + 1
    return result


def construct(width, k=0, a=None):
    assert width >= 5 and width % 4 != 3
    jumps = [1 << i for i in range(width.bit_length()) if width >> i & 1]
    if k:
        # Long exposure, using the generalization of section 18.
        assert k >= 4 and k.bit_count() == 1 and not width % k
        if a is None:
            a = (width // k - 1) // 2
        b = width // k - a - 1
        assert a >= 2 and b >= 1
        passes = k - 1
        p_a = (1 << (k - 1)) - 1
        p_b = sum(1 << (i * k) for i in range(a))
        p_c = sum(3 << (i * k) for i in range(b))
    else:
        # One initial through pass works for every admissible width.
        m = 1 if width & 1 else 2
        n = width - m - 2
        assert n >= 2 and not n % 2
        passes = 1
        p_a = 5
        p_b = sum(1 << i for i in range(0, n, 2))
        p_c = (1 << m) - 1
    clocks, moves = [], [0]
    t = passes
    for i, j in enumerate(jumps):
        t += j - 1
        clocks.append(t)
        if i:
            move = j - 1 - jumps[i - 1]
            assert move >= 1
            moves.append(moves[-1] + move)
    p_d = supply(clocks, moves, max(1, k))
    distance = clocks[-1] + len(jumps) - 1 + 10
    start = distance
    zeros = []
    for p, gap in zip((p_a, p_b, p_c, p_d), (passes + 1, passes, clocks[0], 0)):
        last = start + 3 * (p.bit_length() - 1)
        zeros.extend(last - 3 * i for i in reversed(range(p.bit_length())) if p >> i & 1)
        start = last + 3 * gap + 1
    c_end = zeros[-p_d.bit_count() - 1]
    gaps = [v - u - 1 for u, v in zip(zeros, zeros[1:])]
    assert all(g >= 2 and g % 3 != 1 for g in gaps)
    # Index ordinary trips and the forced bounces separately, starting at 0.
    checks = {}
    for i, j in enumerate(jumps):
        trip = 2 * (clocks[i] + 2 + i)
        checks[trip] = (c_end, j, i == len(jumps) - 1)
        c_end -= 3 * j
    expected = checks[max(checks)][0] + 1
    return distance, gaps, checks, expected


def table():
    rules = {}
    for state, row in enumerate(MACHINE.split("_")):
        for bit, token in enumerate((row[:3], row[3:])):
            if token != "---":
                rules[state, bit] = (int(token[0]), 1 if token[1] == "R" else -1,
                                     ord(token[2]) - 65)
    return rules


def run(width, k=0, a=None, cap=5_000_000):
    distance, gaps, checks, expected = construct(width, k, a)
    initial = ("0" + "1" * (distance - 1) + "0"
               + "".join("1" * g + "0" for g in gaps) + FRAME29)
    ones = {i for i, b in enumerate(initial) if b == "1"}
    rules = table()
    minimum = state = head = 0
    for step in range(cap + 1):
        if head == minimum and state == 0 and -minimum in checks:
            right, run_length, final = checks.pop(-minimum)
            anchor = expected - 3 * (1 << (width.bit_length() - 1))
            assert head < anchor < right
            assert right + 1 not in ones and anchor not in ones
            # The C block has a single solid run of the specified length.
            for pos in range(anchor + 1, right + 1):
                filled = (right - pos) % 3 == 0 and (right - pos) // 3 < run_length
                assert (pos not in ones) == filled
            assert (right - 3 * (run_length - 1) - anchor == 2) == final
        rule = rules.get((state, int(head in ones)))
        if rule is None:
            assert not checks and state == 5 and head == expected
            return step, head, -minimum
        bit, delta, state = rule
        if bit:
            ones.add(head)
        else:
            ones.discard(head)
        head += delta
        minimum = min(minimum, head)
    raise AssertionError("increase simulation cap")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that checks are active.")
    widths = [i for i in range(5, 65) if i % 4 != 3]
    small = [(w, run(w)) for w in widths]
    print("One initial pass, widths checked:", len(small))
    for k, r in [(4, 2), (4, 3), (4, 4), (8, 2), (8, 3), (16, 2)]:
        w = k * ((1 << (r + 1)) - 1)
        print("k, turns, width, (steps, position, trip):", k, r, w, run(w, k))

"""Finite diagnostics for the written proof, using Python 3.12+ and no dependencies."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations


def triples(points):
    """Generate nonconstant progressions from their two ends."""
    for x, z in combinations(sorted(points), 2):
        y, odd = divmod(x + z, 2)
        if not odd and y in points:
            yield x, y, z


def rank_mod_101(points):
    """Row reduce the midpoint equations over F_101 in increasing pivot order."""
    index = {x: j for j, x in enumerate(sorted(points))}
    pivots = {}
    for x, y, z in triples(points):
        row = [0] * len(points)
        row[index[x]], row[index[y]], row[index[z]] = 1, -2, 1
        for j in range(len(row)):
            c = row[j] % 101
            if not c:
                continue
            if j not in pivots:
                inv = pow(c, -1, 101)
                pivots[j] = [(v * inv) % 101 for v in row]
                break
            row = [(u - c * v) % 101 for u, v in zip(row, pivots[j])]
    return len(pivots)


def check_intervals():
    counts = []
    for m in (4, 14, 24):
        interval = set(range(1, m + 1))
        trials = 0
        for d in range((m - 4) // 10 + 1):
            for omitted in combinations(sorted(interval), d):
                u = interval.difference(omitted)
                # Constants and identity span a two-dimensional solution space
                # over Q once this lower bound on the rational rank is attained.
                assert rank_mod_101(u) == len(u) - 2
                assert any(i + 1 in u for i in u)
                trials += 1
        counts.append(trials)
    assert counts == [1, 15, 301]
    return sum(counts)


def geometry(t):
    assert t >= 17 and t % 2 == 1
    r = (t + 1) // 2
    short = set(range(1, 4 * t + 1))
    long = {i * t for i in short}
    middle = {i * r for i in short}
    xs = short | long | middle
    assert (len(short & long), len(short & middle), len(middle & long)) == (4, 7, 4)
    assert not short & middle & long
    assert len(xs) == 12 * t - 15
    budget = len(xs) // 32
    assert 4 * t >= 10 * budget + 4
    assert 4 * t - 2 > 3 * budget and 3 * t - 1 > 5 * budget
    assert 4 * t - budget - 1 >= 3 * t
    assert 48 * 3 * t**2 >= len(xs)**2

    bridges = []
    touches = defaultdict(set)
    for i in range(2, 3 * t + 1):
        a, b, c, e, w = i, t * i, i + t, t * (i - 1), r * i
        assert {a, c} <= short and {b, e} <= long and w in middle
        assert a + b == 2 * w == c + e
        # Subtract the two input equations on the two index scales.
        assert (c - a, b // t - e // t) == (t, 1)
        bridge = (a, b, c, e, w)
        for x in bridge:
            touches[x].add(i)
        bridges.append(bridge)
    assert len(bridges) == 3 * t - 1
    assert all(len(set(col)) == len(bridges) for col in zip(*bridges))
    assert max(map(len, touches.values())) <= 5
    return xs, short, long, budget, bridges, touches


def check_deletions(t):
    xs, short, long, budget, bridges, touches = geometry(t)
    triples_in_short = [{i, i + 1, i + 2} for i in range(1, 4*t - 1)]

    def test(missing):
        d = len(missing)
        assert missing <= xs and d <= budget
        assert any(missing.isdisjoint(triple) for triple in triples_in_short)
        intact = sum(missing.isdisjoint(bridge) for bridge in bridges)
        assert intact >= len(bridges) - 5 * d > 0
        surviving_indices = {x // t for x in long - missing}
        span = max(surviving_indices) - min(surviving_indices)
        assert span >= len(short) - d - 1 >= 3 * t
        assert 48 * span * t >= len(xs)**2

    # Use three attacks with the full budget: remove the largest values,
    # the initial bridge midpoints, or greedily hit as many live bridges as possible.
    greedy, dead = set(), set()
    for _ in range(budget):
        x = max(sorted(xs - greedy), key=lambda v: len(touches[v] - dead))
        greedy.add(x)
        dead.update(touches[x])
    attacks = [set(sorted(xs)[-budget:]), {b[-1] for b in bridges[:budget]}, greedy]
    for missing in attacks:
        assert len(missing) == budget
        test(missing)
    small = 0
    if t == 17:
        for d in (0, 1, 2):
            for missing in combinations(sorted(xs), d):
                test(set(missing))
                small += 1
    return len(bridges), len(attacks), small


def check_controls():
    # Equal pair sums alone need not constrain the labeling.
    ends = {1: 0, 3: 1, 7: 2, 9: 4}
    assert not list(triples(ends)) and rank_mod_101(ends) == 0
    assert 1 + 9 == 3 + 7 and ends[1] + ends[9] != ends[3] + ends[7]
    assert {(1, 5, 9), (3, 5, 7)} <= set(triples(set(ends) | {5}))

    xs, *_ = geometry(17)
    aps = list(triples(xs))
    assert len(xs) == 189 and (1, 2, 3) in aps

    def preserves(f):
        return all(f[x] + f[z] == 2 * f[y] for x, y, z in aps)

    def span(f):
        return max(f.values()) - min(f.values())

    reversed_labels = {x: 123 - x for x in xs}
    assert preserves(reversed_labels) and len(set(reversed_labels.values())) == len(xs)
    assert span(reversed_labels) == 1155 and 48 * span(reversed_labels) >= len(xs)**2
    perturbed = reversed_labels.copy()
    perturbed[1] += 1
    assert not preserves(perturbed)

    constant = dict.fromkeys(xs, 0)
    assert preserves(constant) and span(constant) == 0
    rational = {x: Fraction(x, 17) for x in xs}
    assert preserves(rational) and len(set(rational.values())) == len(xs)
    assert rational[1].denominator > 1 and span(rational) == Fraction(1155, 17)
    assert 48 * span(rational) < len(xs)**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The checker requires assertions; run without -O.")
    n = check_intervals()
    results = [check_deletions(t) for t in (17, 19, 31, 51, 101)]
    b, a, s = map(sum, zip(*results))
    assert (n, b, a, s) == (317, 652, 15, 17956)
    check_controls()
    print(f"PASS: {n} interval cases, {b} bridges, {a} full-budget examples, "
          f"{s} cases with at most two omissions; label and midpoint controls.")

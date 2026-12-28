"""Exact line-space certificate for the four segments in paper.tex.

Coordinates are ten times physical coordinates; projections and line
intercepts are in those same units. No floating point or external inputs.
"""
from fractions import Fraction as F
from itertools import combinations

O, D, A, N = (0, 0), (10, 0), (0, 10), (10, 10)
P, V = (5, 10), (4, 12)
CORNERS = (O, D, A, N)
EDGES = ((O, D), (O, A), (P, N), (A, V))
POINTS = sorted(set(CORNERS).union(p for e in EDGES for p in e))


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def project(n, p):
    return n[0] * p[0] + n[1] * p[1]


def hits(points, n, h):
    values = [project(n, p) for p in points]
    return min(values) <= h <= max(values)


def direction_strata():
    # The chart (1,t) omits exactly the normal (0,1), up to rescaling.
    ties = sorted({F(q[0] - p[0], p[1] - q[1])
                   for p, q in combinations(POINTS, 2) if p[1] != q[1]})
    need(len(ties) == 8, "unexpected direction partition")
    cells = [ties[0] - 1, *((s+t)/2 for s, t in zip(ties, ties[1:])),
             ties[-1] + 1]
    return [(1, t) for t in ties + cells] + [(0, 1)]


def all_offsets(n):
    levels = sorted({F(project(n, p)) for p in POINTS})
    # Outside the outermost endpoints no line meets Q.
    heights = levels + [(s+t)/2 for s, t in zip(levels, levels[1:])]
    tested = 0
    for h in heights:
        if hits(CORNERS, n, h):
            need(any(hits(edge, n, h) for edge in EDGES),
                 f"missed line with scaled normal and offset {n}, {h}")
            tested += 1
    return tested


def exterior(edge):
    # Sufficient for these four segments: both endpoints share one closed
    # outer coordinate halfplane, which then contains the whole segment.
    return any(max(p[j] for p in edge) <= 0 or min(p[j] for p in edge) >= 10
               for j in (0, 1))


def main():
    need(all(exterior(e) for e in EDGES), "exterior placement")
    squares = [sum((x-y)**2 for x, y in zip(p, q)) for p, q in EDGES]
    need(squares == [100, 100, 25, 20], "squared lengths")
    need(0 < 30-10-10-5 and squares[3] < (30-10-10-5)**2, "strict saving")
    need(all(6*P[j] == D[j]+5*V[j] for j in (0, 1)), "projection bridge")
    normals = direction_strata()
    count = sum(all_offsets(n) for n in normals)
    # Removing each edge misses the indicated line; h is scaled by 10.
    controls = [((1,-1), 10), ((0,1), 5), ((1,1), 20), ((1,1), F(25,2))]
    for j, (n, h) in enumerate(controls):
        need(hits(CORNERS, n, h), "control misses the square")
        need([i for i, e in enumerate(EDGES) if hits(e, n, h)] == [j],
             f"wrong single-edge deletion control {j}")
    print(f"[OK] Exterior; length 5/2 + 1/sqrt(5) < 3; "
          f"8 critical slopes, 9 open slope cells and the omitted normal; "
          f"{count} square-intersecting offset strata; 4 deletion controls.")


if __name__ == "__main__":
    main()

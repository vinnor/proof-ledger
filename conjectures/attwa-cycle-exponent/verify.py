"""Exact finite controls for the two-cycle co-criticality proof.

These do not instantiate Siggers's theorem or replace the asymptotic proof.
Run with Python 3.12 or later.  No packages or input files needed.
"""
from itertools import combinations, product


def require(condition):
    if not condition:
        raise AssertionError("finite control failed")


def edge(a, b):
    return min(a, b), max(a, b)


def edges(seq):
    return {edge(a, b) for a, b in zip(seq, seq[1:])}


def subsets(items):
    items = list(items)
    for i in range(len(items) + 1):
        for subset in combinations(items, i):
            yield set(subset)


def adj(E):
    d = {}
    for a, b in E:
        d.setdefault(a, set()).add(b)
        d.setdefault(b, set()).add(a)
    return d


def paths(E, source, length):
    d = adj(E)
    def rec(p):
        if len(p) == length + 1:
            yield p
        else:
            for b in d.get(p[-1], ()):
                if b not in p:
                    yield from rec(p + (b,))
    yield from rec((source,))


def mixed(F, S, ell):
    # Enumerate cycles containing a sender-only edge.
    for a, b in S - F:
        for j in range(2, ell):
            for p in paths(F | S, b, j):
                if p[-1] == a and edges(p) - S:
                    return True
    return False


def gluing():
    # The separation lemma needs girth and signal distance, not forcing.
    # Model S consists of two disjoint ell-cycles (NOT a signal sender).
    cases = 0
    for ell in range(5, 10):
        S = edges(list(range(ell)) + [0]) | edges(list(range(ell, 2*ell)) + [ell])
        shared = {(0, 1), (ell, ell+1)}
        for cross in subsets(product([0, 1], [ell, ell+1])):
            # F has auxiliary vertices on nontrivial old edges as well.
            F = shared | cross | {(i, i+2*ell) for i in range(2*ell)}
            require(not mixed(F, S, ell))
            cases += 1
        # A too-close auxiliary vertex can create a mixed ell-cycle.
        F = shared | edges([0] + list(range(2*ell, 3*ell-3)) + [2])
        require(mixed(F, S, ell))
    require(cases == 80)
    return cases


def walk_count(E, X, lo, hi):
    z = {i: int(i in X) for i in range(6)}
    count = 0
    for length in range(1, hi+1):
        u = dict.fromkeys(z, 0)
        for i, j in E:
            u[j] += z[i]
            u[i] += z[j]
        z = u
        if length >= lo:
            count += sum(z[i] for i in X)
    return count


def walks():
    # Exhaust every six-vertex graph for a fixed A,B. Take maximal reachable
    # Y outside A,B and one admissible path per Y, as in the proof.
    A, B = {0, 1}, {2, 3}
    cases = 0
    negative = False
    for E in subsets(combinations(range(6), 2)):
        Y = {}
        for b in B:
            for p in paths(E, b, 2):
                if not set(p[1:]) & (A | B):
                    Y[p[-1]] = p[::-1]
        seen = set()
        for a in A:
            left = set(Y)
            for j in range(1, 5):
                if not left:
                    break
                for p in paths(E, a, j):
                    y = p[-1]
                    if y in left:
                        left.remove(y)
                        w = p + Y[y][1:]
                        require((w[0], w[-3]) == (a, y))
                        require(w not in seen and edges(w) <= E)
                        seen.add(w)
                        negative |= len(w) != len(set(w))
        if seen:
            require(len(seen) <= walk_count(E, A | B, 2, 6))
            cases += 1
    require(negative)  # Requiring simple concatenations would be unsafe.
    require(cases == 15264)
    return cases


def check_completion():
    # All graphs on the ell-1 vertices apart from the center, all center
    # neighborhoods. Independently enumerate monochromatic ell-cycles by
    # vertex permutations and compare with the length-(ell-2) path test.
    from itertools import permutations
    cases = 0
    for ell in (5, 6):
        V = range(ell-1)
        center = ell-1
        cycles = [edges((center,) + p + (center,)) for p in permutations(V)
                  if p[0] < p[-1]]
        for E in subsets(combinations(V, 2)):
            terminal = {edge(i, p[-1]) for i in V for p in paths(E, i, ell-2)}
            for W in subsets(V):
                H = E | {(i, center) for i in W}
                by_cycle = any(c <= H for c in cycles)
                by_path = any(a in W and b in W for a, b in terminal)
                require(by_cycle == by_path)
                cases += 1
    # If paths through the center were permitted, four vertices could pass the test.
    tree = edges([0, 1, 2, 3])
    require(any(p[-1] == 3 for p in paths(tree, 0, 3)))
    require(len(tree | {(0, 1), (1, 3)}) < 5)
    require(cases == 33792)
    return cases


def powers():
    for k in range(4, 101):
        h = k-2
        require(1+h < k)                  # s*d^h = o(n)
        require(4*k-4 - 6*k < 0)          # constant projection walk ratio
        require(6*k-6 - 6 - 6*k < 0)      # centered walk ratio
        require(6*k - 6*(k-1) > 1)        # endpoint union bound
        require((2-6)*k < 0)              # ball volume ratio
    return 97


def trace_six(diagonal):
    # Small exact regression for the centered-matrix estimate. Exhaust
    # three draws with replacement from either ordered-edge law on [5].
    # Scale by D, the number of possibilities for a single draw.
    n = 5
    V = range(n)
    pairs = [(x, y) for x in V for y in V if diagonal or x != y]
    D = len(pairs)
    counts = [[0] * n for _ in V]
    for a, b in pairs:
        counts[a][b] += 1
        counts[b][a] += 1
    require(all(counts[i][j] == (2 if diagonal or i != j else 0)
                for i in V for j in V))

    # The sixth trace of a symmetric matrix is the squared Frobenius
    # norm of its cube. All intermediate computations are integers.
    total = 0
    for draws in product(pairs, repeat=3):
        M = [[-3 * c for c in row] for row in counts]
        for a, b in draws:
            M[a][b] += D
            M[b][a] += D
        sq = [[sum(x * y for x, y in zip(r, s)) for s in M] for r in M]
        total += sum(sum(x * y for x, y in zip(r, s)) ** 2
                     for r in sq for s in M)
    # Reference values obtained by grouping words by repeated indices.
    require(total == (666779296875000 if diagonal else 23904000000000))
    return total, D**9  # six scale factors, three sampling factors


if __name__ == "__main__":
    print("legal gluing controls:", gluing())
    print("nonempty walk-injection instances:", walks())
    print("completion cases:", check_completion())
    print("parameter checks:", powers())
    for diagonal in (False, True):
        num, den = trace_six(diagonal)
        print("sixth trace moment (loops=%s): %d/%d" % (diagonal, num, den))

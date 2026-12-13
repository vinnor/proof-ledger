"""Exact rational (zero-floating-point) verification script for Alon et al. Question 6.1(ii).

Pure Python 3 standard library (`fractions.Fraction`), zero external dependencies.

Verifies:
1. All 4 exact t=3 continuous-to-discrete control examples from the proof (exact quotas,
   cut counts, pairwise value gaps, and negative controls showing why dropping support or
   quota filters violates the bounds).
2. Full algorithmic simulation of Cost-Free Support Reduction + Monochromatic Cycle Rounding
   over exact `Fraction` arithmetic on:
   - Balanced 3-thief and 4-thief multi-colour fractional assignments (including ties,
     overlapping cycles, zero-value beads, and disconnected supports),
   - Composite t=6 multi-colour instance (verifying non-prime-power t),
   checking at every run:
     * exact colour quotas q_a preserved,
     * every bead assigned whole (weight 1 to a single thief),
     * every final owner lies in original positive support (hence cut count <= original cuts),
     * cycle rounding takes <= t - 1 steps,
     * |v(B_p) - V/t| <= ((t - 1) / 2) * D and pairwise gap <= (t - 1) * D <= (t - 1) * M.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def require(cond, msg="verification failed"):
    if not cond:
        raise AssertionError(msg)


def verify_four_exact_controls():
    """Reproduce all four t=3 exact enumeration controls without floating point."""
    def check_example(colours, values, words, expected_changes, expected_supported,
                      expected_fair_count, expected_cut_gap_pairs):
        n = len(colours)
        t = 3
        k_den = len(words[0])
        # Count continuous owner changes
        concat = "".join(words)
        changes = sum(1 for a, b in zip(concat, concat[1:]) if a != b)
        require(changes == expected_changes, f"changes {changes} != {expected_changes}")

        # Verify initial continuous totals are exactly balanced
        quotas = defaultdict(int)
        for c in colours:
            quotas[c] += 1
        for c in quotas:
            require(quotas[c] % t == 0)
            quotas[c] //= t

        for p in ("1", "2", "3"):
            for c, q_c in quotas.items():
                tot_c = sum(words[i].count(p) for i in range(n) if colours[i] == c)
                require(tot_c == q_c * k_den, f"initial colour {c} thief {p} unbalanced")
            val_p = sum(values[i] * words[i].count(p) for i in range(n))
            require(val_p * t == sum(values) * k_den, f"initial value thief {p} unbalanced")

        # Enumerate all supported whole-bead assignments
        choices = [sorted(set(w)) for w in words]
        all_supp = list(product(*choices))
        require(len(all_supp) == expected_supported)

        fair_pairs = []
        for assign in all_supp:
            # Check exact colour quotas
            ok = True
            for p in ("1", "2", "3"):
                for c, q_c in quotas.items():
                    if sum(1 for i in range(n) if colours[i] == c and assign[i] == p) != q_c:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            cuts = sum(1 for a, b in zip(assign, assign[1:]) if a != b)
            vals = [sum(values[i] for i in range(n) if assign[i] == p) for p in ("1", "2", "3")]
            gap = max(vals) - min(vals)
            fair_pairs.append((cuts, gap))
            # Check theorem bounds
            D = max((abs(values[i] - values[j]) for i in range(n) for j in range(n) if colours[i] == colours[j]), default=0)
            require(cuts <= changes, "supported assignment exceeded original cuts")
            require(gap <= (t - 1) * D, "fair gap exceeded (t-1)*D")

        require(len(fair_pairs) == expected_fair_count, f"fair count {len(fair_pairs)} != {expected_fair_count}")
        if expected_cut_gap_pairs is not None:
            require(sorted(fair_pairs) == sorted(expected_cut_gap_pairs),
                    f"pairs {sorted(fair_pairs)} != {sorted(expected_cut_gap_pairs)}")

    # Control 1: two independent cycles; exact value equality impossible on this support
    check_example(
        "aaabbb", [2, 0, 1, 2, 0, 1],
        ["12", "21", "33", "32", "23", "11"],
        expected_changes=6, expected_supported=16, expected_fair_count=4,
        expected_cut_gap_pairs=[(4, 3), (5, 2), (4, 2), (5, 3)],
    )
    # Control 2: three 4-cycles (> t-1); cost-free reduction finds zero-gap solutions
    check_example(
        "cacaabbcb", [0, 2, 1, 0, 1, 2, 0, 2, 1],
        ["31", "12", "22", "21", "33", "32", "23", "31", "11"],
        expected_changes=7, expected_supported=64, expected_fair_count=8,
        expected_cut_gap_pairs=None,
    )
    # Control 3: repeated positive owner within one bead
    check_example(
        "aaabbb", [2, 0, 1, 0, 0, 0],
        ["1221", "1122", "3333", "3333", "1111", "2222"],
        expected_changes=6, expected_supported=4, expected_fair_count=2,
        expected_cut_gap_pairs=[(4, 2), (4, 2)],
    )
    # Control 4: dropping support can violate the cut budget
    check_example(
        "aaaaaabbb", [0] * 9,
        ["11", "11", "22", "22", "33", "33", "11", "22", "33"],
        expected_changes=5, expected_supported=1, expected_fair_count=1,
        expected_cut_gap_pairs=[(5, 0)],
    )
    # Unsupported fair assignment 123123123 has 8 cuts > budget 6
    unsupp = "123123123"
    require(sum(1 for a, b in zip(unsupp, unsupp[1:]) if a != b) == 8 > 6)
    print("[PASS] All 4 exact t=3 enumeration & negative controls verified")


def find_kernel_vector(matrix_rows, num_vars):
    """Exact Gaussian elimination over Q; returns a nonzero kernel vector or None."""
    M = [row[:] for row in matrix_rows]
    m = len(M)
    piv_cols = []
    r = 0
    for c in range(num_vars):
        piv = next((i for i in range(r, m) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        p = M[r][c]
        M[r] = [x / p for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(num_vars)]
        piv_cols.append((r, c))
        r += 1
    piv_set = {c for _, c in piv_cols}
    free_cols = [c for c in range(num_vars) if c not in piv_set]
    if not free_cols:
        return None
    fc = free_cols[0]
    z = [F(0)] * num_vars
    z[fc] = F(1)
    for row_idx, pc in piv_cols:
        z[pc] = -M[row_idx][fc]
    return z


def find_simple_cycle(edges):
    """Find a simple cycle in bipartite graph with edges (bead_i, slot_(c,p))."""
    adj = defaultdict(list)
    for idx, (u, v) in enumerate(edges):
        adj[("b", u)].append((("s", v), idx))
        adj[("s", v)].append((("b", u), idx))
    visited = set()
    parent = {}
    parent_edge = {}
    for start in list(adj.keys()):
        if start in visited:
            continue
        stack = [(start, None, None)]
        while stack:
            node, par, pe = stack.pop()
            if node in visited:
                continue
            visited.add(node)
            parent[node] = par
            parent_edge[node] = pe
            for nxt, eidx in adj[node]:
                if eidx == pe:
                    continue
                if nxt in visited:
                    # Reconstruct simple cycle between node and nxt
                    anc = {}
                    cur = node
                    path_u = []
                    while cur is not None:
                        anc[cur] = len(path_u)
                        path_u.append(cur)
                        cur = parent[cur]
                    cur = nxt
                    path_v = []
                    while cur not in anc:
                        path_v.append(cur)
                        cur = parent[cur]
                    lca = cur
                    cyc_nodes = path_u[:anc[lca] + 1] + list(reversed(path_v))
                    # Collect edge indices along cycle
                    edge_map = {}
                    for i, (u, v) in enumerate(edges):
                        edge_map[(("b", u), ("s", v))] = i
                        edge_map[(("s", v), ("b", u))] = i
                    cyc_edges = []
                    for i in range(len(cyc_nodes)):
                        a = cyc_nodes[i]
                        b = cyc_nodes[(i + 1) % len(cyc_nodes)]
                        cyc_edges.append(edge_map[(a, b)])
                    return cyc_edges
                stack.append((nxt, node, eidx))
    return None


def run_supported_rounding(colours, values, t, f_init):
    """Execute exact Cost-Free Reduction + Cycle Rounding and verify every theorem invariant."""
    n = len(colours)
    V_tot = sum(values)
    D = max((abs(values[i] - values[j]) for i in range(n) for j in range(n) if colours[i] == colours[j]), default=0)
    M = max(values, default=0)

    # Check initial feasibility
    y = {(i, p): F(val) for (i, p), val in f_init.items() if val > 0}
    orig_support = set(y.keys())
    quotas = defaultdict(int)
    for c in colours:
        quotas[c] += 1
    for c in quotas:
        require(quotas[c] % t == 0)
        quotas[c] //= t

    for i in range(n):
        require(sum(y.get((i, p), F(0)) for p in range(t)) == 1)
    for c, q_c in quotas.items():
        for p in range(t):
            require(sum(y.get((i, p), F(0)) for i in range(n) if colours[i] == c) == q_c)
    for p in range(t):
        require(sum(values[i] * y.get((i, p), F(0)) for i in range(n)) == F(V_tot, t))

    # Phase 1: Cost-free support reduction (kernel of bead + slot + value equations)
    while True:
        keys = sorted(y.keys())
        rows = []
        for i in range(n):
            rows.append([F(1) if k[0] == i else F(0) for k in keys])
        for c in sorted(quotas.keys()):
            for p in range(t):
                rows.append([F(1) if (colours[k[0]] == c and k[1] == p) else F(0) for k in keys])
        for p in range(t):
            rows.append([F(values[k[0]]) if k[1] == p else F(0) for k in keys])
        z = find_kernel_vector(rows, len(keys))
        if z is None:
            break
        if not any(v < 0 for v in z):
            z = [-v for v in z]
        lam = min(y[keys[j]] / (-z[j]) for j in range(len(keys)) if z[j] < 0)
        require(lam > 0)
        for j, k in enumerate(keys):
            nv = y[k] + lam * z[j]
            require(nv >= 0)
            if nv == 0:
                del y[k]
            else:
                y[k] = nv

    # Phase 2: Bounded-cost monochromatic cycle rounding
    steps = 0
    while True:
        keys = sorted(y.keys())
        edges = [(i, (colours[i], p)) for (i, p) in keys]
        cyc = find_simple_cycle(edges)
        if cyc is None:
            break
        require(len(cyc) % 2 == 0, "cycle not even")
        # Verify monochromaticity and at most one occurrence per thief
        cyc_colours = {colours[keys[idx][0]] for idx in cyc}
        require(len(cyc_colours) == 1, "cycle not monochromatic")
        cyc_thieves = [keys[idx][1] for idx in cyc]
        require(len(cyc_thieves) == 2 * len(set(cyc_thieves)), "thief appeared more than once on cycle")

        min_pos = min(range(len(cyc)), key=lambda pos: y[keys[cyc[pos]]])
        delta = y[keys[cyc[min_pos]]]
        require(0 < delta <= F(1, 2), f"delta={delta} exceeds 1/2")

        # Minus on min_pos parity, plus on opposite parity
        for pos, eidx in enumerate(cyc):
            k = keys[eidx]
            sign = -1 if (pos % 2 == min_pos % 2) else 1
            nv = y[k] + sign * delta
            require(nv >= 0)
            if nv == 0:
                del y[k]
            else:
                y[k] = nv
        steps += 1

    require(steps <= t - 1, f"rounding took {steps} > {t - 1} steps")

    # Verify integrality, exact quotas, original support, and value discrepancy bounds
    require(set(y.keys()).issubset(orig_support), "support leaked")
    for k, val in y.items():
        require(val == 1, f"non-unit final weight {val}")
    for i in range(n):
        owners = [p for p in range(t) if (i, p) in y]
        require(len(owners) == 1, "bead not assigned uniquely")
    for c, q_c in quotas.items():
        for p in range(t):
            cnt = sum(1 for i in range(n) if colours[i] == c and (i, p) in y)
            require(cnt == q_c, "final colour quota violated")
    final_vals = [sum(values[i] for i in range(n) if (i, p) in y) for p in range(t)]
    for v_p in final_vals:
        require(abs(v_p - F(V_tot, t)) <= F(t - 1, 2) * D, "centered discrepancy bound violated")
    require(max(final_vals) - min(final_vals) <= (t - 1) * D <= (t - 1) * M, "pairwise gap bound violated")
    return steps, final_vals


def verify_algorithmic_instances():
    # 1. t=3, 3 colours, 9 beads (Control 2 starting point with 3 overlapping/separate cycles)
    f1 = {
        (0, 2): F(1, 2), (0, 0): F(1, 2),
        (1, 0): F(1, 2), (1, 1): F(1, 2),
        (2, 1): F(1),
        (3, 1): F(1, 2), (3, 0): F(1, 2),
        (4, 2): F(1),
        (5, 2): F(1, 2), (5, 1): F(1, 2),
        (6, 1): F(1, 2), (6, 2): F(1, 2),
        (7, 2): F(1, 2), (7, 0): F(1, 2),
        (8, 0): F(1),
    }
    s1, _ = run_supported_rounding("cacaabbcb", [0, 2, 1, 0, 1, 2, 0, 2, 1], 3, f1)

    # 2. Composite t=6 (non-prime-power!), 2 colours (12 beads), uniform 1/6 fractional start
    # Exact balanced start: every thief gets 1/6 of every bead (value sum V/6, colour sum 1 each)
    colours6 = "aaaaaabbbbbb"
    values6 = [0, 1, 4, 9, 16, 25, 2, 3, 5, 11, 17, 29]
    f6 = {(i, p): F(1, 6) for i in range(12) for p in range(6)}
    s6, _ = run_supported_rounding(colours6, values6, 6, f6)

    # 3. t=4, 3 colours (12 beads), non-uniform weights & ties
    colours4 = "aaaabbbbcccc"
    values4 = [10, 0, 5, 5, 10, 10, 0, 0, 7, 3, 7, 3]
    f4 = {(i, p): F(1, 4) for i in range(12) for p in range(4)}
    s4, _ = run_supported_rounding(colours4, values4, 4, f4)

    print(f"[PASS] Exact algorithmic rounding checks passed (steps: t=3 -> {s1}, t=4 -> {s4}, composite t=6 -> {s6})")


def main():
    verify_four_exact_controls()
    verify_algorithmic_instances()
    print("ALL ALON Q6.1(ii) EXACT RATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()

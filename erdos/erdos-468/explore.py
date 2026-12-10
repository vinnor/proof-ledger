import math
import time
import numpy as np

t0 = time.time()
NMAX = 1_000_000

# Sieve smallest prime factor to generate divisors fast without storing all lists in memory
spf = np.arange(NMAX + 1, dtype=np.int32)
for i in range(2, int(math.isqrt(NMAX)) + 1):
    if spf[i] == i:
        spf[i*i::i] = np.minimum(spf[i*i::i], i)

print(f"SPF sieve done in {time.time()-t0:.2f}s")

# Maximum possible sigma(n) for n <= 10^6 is < 5 * 10^6
MAX_VAL = 6_000_000
seen = bytearray(MAX_VAL)
first_n = np.zeros(200_001, dtype=np.int32)

total_new = 0
zeros = 0
max_new = (0, 0, 0) # (n, new, tau-1)
cov_le_n = 0 # track how many N <= current n are seen

# Actually track cov_le_n incrementally:
# Whenever n increases by 1, if seen[n] == 1, cov_le_n += 1.
# Whenever a new element s is marked seen, if s <= n, cov_le_n += 1.

checkpoints = [1000, 3000, 10000, 30000, 100000, 300000, 1000000]
cp_idx = 0

new_hist = {}
# Also track for large tau(n) what A(n)/tau(n) looks like
high_tau_records = []

spf_list = spf.tolist()

for n in range(2, NMAX + 1):
    if seen[n]:
        cov_le_n += 1
    # Factor n
    x = n
    divs = [1]
    while x > 1:
        p = spf_list[x]
        pe = p
        x //= p
        while x % p == 0:
            pe *= p
            x //= p
        # Multiply existing divs by 1, p, p^2, ..., pe
        old_len = len(divs)
        mul = p
        while mul <= pe:
            for i in range(old_len):
                divs.append(divs[i] * mul)
            mul *= p
    divs.sort()
    # Skip 1
    s = 0
    nc = 0
    for d in divs[1:]:
        s += d
        if s < MAX_VAL:
            if not seen[s]:
                seen[s] = 1
                nc += 1
                if s <= n:
                    cov_le_n += 1
                if s <= 200_000:
                    first_n[s] = n
        else:
            # shouldn't happen for NMAX=1e6
            raise ValueError(f"s={s} >= MAX_VAL at n={n}")
    total_new += nc
    if nc == 0:
        zeros += 1
    if nc > max_new[1]:
        max_new = (n, nc, len(divs) - 1)
    if len(divs) - 1 >= 100 and nc > 0:
        high_tau_records.append((n, len(divs) - 1, nc, nc / (len(divs) - 1)))
    if nc <= 10:
        new_hist[nc] = new_hist.get(nc, 0) + 1
    if cp_idx < len(checkpoints) and n == checkpoints[cp_idx]:
        print(f"n={n:7d}: |U D_m|/n={total_new/n:.5f}, cov<=n={cov_le_n/n:.5f}, zeros/n={zeros/n:.5f}, max_new={max_new} ({time.time()-t0:.1f}s)")
        cp_idx += 1

print("\nHistogram of A(n) for A(n) <= 10 at NMAX=10^6:")
for k in sorted(new_hist):
    print(f"  A(n)={k:2d}: {new_hist[k]:7d} ({new_hist[k]/NMAX:.5f})")

# Check f(N)/N quantiles at X = 50000 and X = 100000
for X in [10000, 50000, 100000]:
    arr = first_n[2:X+1]
    missing = np.sum(arr == 0)
    idx = np.arange(2, X+1)
    valid = arr > 0
    ratios = arr[valid] / idx[valid]
    qs = np.quantile(ratios, [0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.95, 0.99])
    print(f"\nX={X}: missing={missing}, quantiles [0.01..0.99]: " + ", ".join(f"{q:.3f}" for q in qs))

# Print top ratios A(n)/(tau(n)-1) among tau(n)-1 >= 100
high_tau_records.sort(key=lambda x: x[3], reverse=True)
print("\nTop A(n)/(tau-1) among tau-1 >= 100:")
for r in high_tau_records[:15]:
    print(f"  n={r[0]:7d}, tau-1={r[1]:3d}, A(n)={r[2]:2d}, ratio={r[3]:.4f}")

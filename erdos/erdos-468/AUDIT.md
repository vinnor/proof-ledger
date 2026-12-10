# Audit Manifest — Erdős Problem #468

## 1. Statement-Fidelity Checklist

Source problem: Paul Erdős and Ronald L. Graham, *Old and New Problems and Results in Combinatorial Number Theory* (1980), p. 93 (`erdosproblems.com/468`).

| Requirement | Manuscript Reference | Status |
|---|---|---|
| Divisors strictly greater than $1$ ($1 = d_0 < d_1 < \dots < d_k = n$, $s_j(n) = \sum_{i=1}^j d_i$) | Section 1 (`paper.tex`) | Exact match (not shifted by $+1$) |
| $A(n) := \bigl|D_n \setminus \bigcup_{2 \le m < n} D_m\bigr|$ and telescoping $\sum_{2 \le n \le X} A(n) = \bigl|\bigcup_{2 \le n \le X} D_n\bigr|$ | Section 1, Theorems 1.3–1.5 | Exact match |
| $f(N) := \min\{n \ge 2 : N \in D_n\}$ for $N \in \mathcal{D} := \bigcup_{n \ge 2} D_n$ | Section 1, Theorems 1.1–1.2, 1.4 | Exact match |
| Attribution of known results vs. new contributions | Section 1 & `README.md` | Theorems 1–2 explicitly attributed (Chae et al. 2026; Tao 2025; Kovač 2026); Theorems 3(b), 4, 5 identified as new |
| Zero floating-point operations in computational certification | `verify.py` | All arithmetic in exact `fractions.Fraction` with asserted directed integer floor/ceiling (`flr`/`cil`) at grid $D = 10^{15}$ |

## 2. Exact Rational Verification Output (`verify.py`)

Command:
```bash
python3 verify.py
```

Exit code: `0`

```text
Certified zeta(2) in [1.6449339420, 1.6449341918]
Certified zeta(3) in [1.2020569031, 1.2020569032]
Certified E1 upper bounds (M0=600, tail <= 0.010239):
  S=(0, 0): L=0.429343, U=0.439582
  S=(0, 1): L=0.552747, U=0.562986
  S=(1, 0): L=0.257668, U=0.267907
  S=(1, 1): L=0.394937, U=0.405176
P=30030, phi(P)/P=192/1001, mu_P in [0.01669818, 0.01669833], v2_P <= 0.00087461
Number of P-smooth integers a0 <= 3000: 421

Region-by-region certified exact rational breakdown:
  S=(0, 0) (w=1/6, t=1, |H_S|= 450): w*t=0.166667, head=0.059449, tail=0.017952, sum=0.244068
  S=(0, 1) (w=1/3, t=3/4, |H_S|=1029): w*t=0.250000, head=0.057193, tail=0.021195, sum=0.328388
  S=(1, 0) (w=1/6, t=13/20, |H_S|= 704): w*t=0.108333, head=0.022316, tail=0.017109, sum=0.147759
  S=(1, 1) (w=1/3, t=12/25, |H_S|=3315): w*t=0.160000, head=0.027366, tail=0.069746, sum=0.257112

CERTIFIED EXACT RATIONAL UPPER BOUND:
  total_hi = 977326348706689/1000000000000000
  float    = 0.977326348707
  PROVED STRICTLY < 1!  1 - total_hi = 0.022673651293 > 0.0227
```

## 3. SHA-256 Artifact Manifest

| File | Bytes | SHA-256 |
|---|---:|---|
| `README.md` | 4992 | `b50c17017ff30fb466bed791c97f616ec03d72da2eab409a396fe3475fb7e983` |
| `paper.tex` | 51309 | `1608971838a82923eb2a44c3baab05a8cee3681e4a7bc515fb5867b061519d03` |
| `verify.py` | 11461 | `1f22f920b38553b9dda84b597af064edb0b7246e21c315c28cfb0a005231792f` |
| `explore.py` | 3297 | `6b00da5f74d4854f6674a1857e58a237b98b771c500db091aadd0937a7e87761` |

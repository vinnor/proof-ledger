# Resolution of Conjecture 10.1 on Non-Unitary Partitions with Parts Separated by Parity

**Proved** · Verified 2026-12-06 · `vinnor`

Resolving Conjecture 10.1 of Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, and Manjil P. Saikia in [*Inequalities and Parity Biases involving Partitions with Parts Separated by Parity*](https://arxiv.org/abs/2611.38934v1) (Section 10, Conjecture 10.1, with equation (1.15), Theorem 1.12, and Conventions (A) and (BW) in Section 1).

[Spec.lean](Spec.lean) · [Proof.lean](Proof.lean) · [verify.py](verify.py) · [paper.tex](paper.tex) · [AUDIT.md](AUDIT.md)

## Main Result

For non-unitary partitions (all parts $\ge 2$) with parts separated by parity:

1. **Convention (BW) (Ballantine–Welch):** For every even $n > 6$,
   $$q_{od}^{eu,\mathrm{(BW)}}(n) > q_{ed}^{ou,\mathrm{(BW)}}(n)$$
   (with sharp equality $3 = 3$ at $n = 6$).
2. **Convention (A) (Bringmann–Jennings-Shaffer):** For every odd $n > 15$,
   $$q_{ed}^{ou,\mathrm{(A)}}(n) > q_{od}^{eu,\mathrm{(A)}}(n)$$
   (with sharp failure $7 < 8$ at $n = 15$).

## Lean 4 Statement

```lean
theorem result :
    (∀ n : Nat, n % 2 = 0 → n > 6 → qOdEuBW n > qEdOuBW n) ∧
    (∀ n : Nat, n % 2 = 1 → n > 15 → qEdOuA n > qOdEuA n)
```

## Proof Overview

Both inequalities are established by elementary $q$-series decompositions and explicit polynomial/rational bounds on restricted partition functions $p_{\le k}(n)$, formally verified in zero-dependency Lean 4.33.1 (4,085 lines, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Reproduce Locally

With Lean 4.33.1 (`leanprover/lean4:v4.33.1`) and Python 3 installed:

```sh
lean -DwarningAsError=true Spec.lean
lean -DwarningAsError=true Proof.lean
python3 -B verify.py
```

[Return to catalog](../../README.md)

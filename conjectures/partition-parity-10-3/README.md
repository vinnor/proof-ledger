# Elementary Combinatorial Resolution of Conjecture 10.3 on Partitions with Parts Separated by Parity

**Proved** · Verified 2026-12-02 · `vinnor`

Resolving Conjecture 10.3 of Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, and Manjil P. Saikia in [*Inequalities and Parity Biases involving Partitions with Parts Separated by Parity*](https://arxiv.org/abs/2611.38934v1) (Section 10, Conjecture 10.3, with equation (1.16) and Conventions (A) and (BW) in Section 1).

[Spec.lean](Spec.lean) · [Proof.lean](Proof.lean) · [verify.py](verify.py) · [paper.tex](paper.tex) · [AUDIT.md](AUDIT.md)

## Main Result

1. **Convention (A) (Bringmann–Jennings-Shaffer):** For every even $n \ge 2$,
   $$q_{eu}^{od}(n) > 5\,q_{od}^{eu}(n).$$
2. **Convention (BW) (Ballantine–Welch):** For $n = 23$ and every $n \ge 25$,
   $$p_{ou}^{ed}(n) > 2\,p_{ed}^{ou}(n)$$
   (with sharp failure $320 \le 2 \cdot 161$ at $n = 24$).

## Lean 4 Statement

```lean
def Conjecture10_3 : Prop :=
  (∀ n : Nat, n ≥ 2 → n % 2 = 0 → q_eu_od_A n > 5 * q_od_eu_A n) ∧
  (p_ou_ed_BW 23 > 2 * p_ed_ou_BW 23 ∧
   ∀ n : Nat, n ≥ 25 → p_ou_ed_BW n > 2 * p_ed_ou_BW n)

theorem result : Conjecture10_3
```

## Proof Overview

The proof is completely elementary and avoids asymptotic analysis. It combines explicit combinatorial injections (including a Glaisher-marker injection for $P_{ed}^{ou,(\mathrm{BW})}(n)$) with finite algebraic two-term sweep certificates on tail partition recurrences, formally checked in zero-dependency Lean 4.33.1 (5,288 lines, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Reproduce Locally

With Lean 4.33.1 (`leanprover/lean4:v4.33.1`) and Python 3 installed:

```sh
lean -DwarningAsError=true Spec.lean
lean -DwarningAsError=true Proof.lean
python3 -B verify.py
```

[Return to catalog](../../README.md)

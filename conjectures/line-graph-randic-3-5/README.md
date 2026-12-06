# Simple Line-Graph Counterexamples to $R(L(F)) > |E(F)|/4$

**Disproved** · Verified 2026-12-06 · `vinnor`

Resolving in the negative Problem 3.5 (second question) of Aleksandar Ilić in [*A sharp lower bound for line graphs and counterexamples to two claw-free Randić conjectures*](https://arxiv.org/abs/2612.04870v1) (Section 3, Problem 3.5, pp. 7–8).

[Spec.lean](Spec.lean) · [Proof.lean](Proof.lean) · [verify.py](verify.py) · [paper.tex](paper.tex) · [AUDIT.md](AUDIT.md)

## Main Result

There exists a finite connected simple graph $F$ with $|E(F)| \ge 2$ whose line graph $L(F)$ violates $R(L(F)) > |E(F)|/4$.

Explicitly, let $F(s, k, p)$ be the connected simple graph obtained from the complete bipartite graph $K_{s, k}$ by attaching $p$ pendant paths of length $2$ to every vertex on the $k$-side. For $(s, k, p) = (400, 998402, 1200)$:
- $|E(F)| = 2{,}795{,}525{,}600 \ge 2$,
- $R(L(F)) = \dfrac{69{,}028{,}016{,}677}{100} = 690{,}280{,}166.77 < 698{,}881{,}400 = \dfrac{|E(F)|}{4}$.

Asymptotically, the simple-graph family $F(s, k, p)$ achieves $R(L(F))/|E(F)| \to \sqrt{3} - \tfrac{3}{2} \approx 0.2320508 < \tfrac{1}{4}$, matching the limiting constant previously attained only by line graphs of multigraphs.

## Lean 4 Statement

```lean
theorem result :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj],
        F.Connected → 2 ≤ F.edgeFinset.card →
        (F.edgeFinset.card : ℝ) / 4 < LineGraphRandic.randicIndex (LineGraphRandic.lineGraph F))
```

## Proof Overview

The Lean 4 + Mathlib4 formalization (642 lines, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`) defines `LineGraphRandic.lineGraph` and `LineGraphRandic.randicIndex`, proves the concrete sanity check `check_P3`, constructs the finite connected simple graph `F(400, 998402, 1200)`, computes the exact degree of every edge in `L(F)`, and establishes $R(L(F)) \le |E(F)|/4$ with exact real arithmetic.

## Reproduce Locally

With Lean 4.33.1 (`leanprover/lean4:v4.33.1`), Mathlib4 (`0df444a360eaa60ab8c11dca51a86af692955474`), and Python 3 installed:

```sh
lake env lean -DwarningAsError=true Spec.lean
lake env lean -DwarningAsError=true Proof.lean
python3 -B verify.py
```

[Return to catalog](../../README.md)

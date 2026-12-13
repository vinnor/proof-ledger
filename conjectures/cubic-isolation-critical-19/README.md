# $K_{1,2}$-Isolation Vertex-Criticality in Triangle-Free Cubic Graphs — Problem 19

**Lean 4.33.1 + Mathlib4 Machine-Verified Proof (21 Modules, 81,831 Lines)** · `vinnor`

Complete, machine-verified proof of **Problem 19** of Yasemin Büyükçolak and Fatih Yetgin, *$K_{1,2}$-Isolation in Triangle-Free Cubic Graphs* ([arXiv:2611.39474v1](https://arxiv.org/abs/2611.39474v1), §4), formally verified in Lean 4.33.1 + Mathlib4 with zero `sorry`, zero custom axioms, all-owned declaration axiom audit, and external `leanchecker` kernel replay, accompanied by a self-contained AMS LaTeX manuscript ([`paper.tex`](paper.tex)) and exact Python 3 verification controls ([`verify.py`](verify.py)).

---

## Problem Statement

For a finite simple graph $X$, a subset $S \subseteq V(X)$ is a *$K_{1,2}$-isolating set* (or *1-isolating set*) if the residual subgraph $X - N_X[S]$ has maximum degree at most $1$. The *$K_{1,2}$-isolation number* $\iota_1(X)$ is the minimum cardinality of a $K_{1,2}$-isolating set of $X$.

Büyükçolak and Yetgin proved that every connected *bipartite* cubic graph $G$ achieving the sharp bound $\iota_1(G) = |V(G)|/4$ is vertex-critical, and asked ([arXiv:2611.39474v1](https://arxiv.org/html/2611.39474v1#Thmtheorem19), Problem 19):

> **Problem 19.** Is every connected triangle-free cubic graph $G$ satisfying $\iota_1(G) = \frac{|V(G)|}{4}$ vertex-critical; that is, does $\iota_1(G - v) = \iota_1(G) - 1$ hold for every $v \in V(G)$?

---

## Main Theorem (Lean 4)

Formalized verbatim in [`lean/Conjectures/CubicIsolationCritical19.lean`](lean/Conjectures/CubicIsolationCritical19.lean) using the definitions in [`lean/Conjectures/Spec.lean`](lean/Conjectures/Spec.lean):

```lean
theorem problem19_vertex_critical
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (htf : G.CliqueFree 3)
    (hcubic : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V) :
    k12IsolationNumber (G.induce {x : V | x ≠ v}) = k12IsolationNumber G - 1
```

- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` only (verified across all 7,909 owned declarations).
- **Zero-axiom external foundations:** Every external result used in the proof—**Thomassé–Yeo Theorem 1** (`HypergraphTransversal.lean`), **Lam–Wei Theorem 1** (`LamWeiP2.lean`, `LamWeiBase.lean`, `LamWeiGirth34.lean`, `LamWeiGirth56.lean`, `LamWeiMain.lean`), and **Henning–Yeo Theorem 2** (`HenningYeoCore.lean`, `HenningYeo.lean`, including the formally verified 14-vertex $\Theta_{5,5,5}$ counterexample to the literal unreduced statement and the exact `henning_yeo_atMostOne_ge4` theorem covering every invocation in the proof)—is formally proved from scratch.

---

## Proof & Module Architecture

| Paper Section | Lean Module(s) (`lean/Conjectures/`) | Scope |
|---|---|---|
| **§1** | `Spec.lean` | `IsK12IsolatingSet`, `k12IsolationNumber`, exact $Q_3$ boundary checks ($\iota_1(Q_3)=2$, $\iota_1(Q_3 - v)=1$) |
| **§1 (External)** | `TotalDomination.lean`, `HypergraphTransversal.lean`, `LamWeiP2.lean`, `LamWeiBase.lean`, `LamWeiGirth34.lean`, `LamWeiGirth56.lean`, `LamWeiMain.lean`, `HenningYeoCore.lean`, `HenningYeo.lean` | Zero-axiom proofs of Thomassé–Yeo Theorem 1, Lam–Wei Theorem 1, `Theta555` unreduced counterexample, and Henning–Yeo `henning_yeo_atMostOne_ge4` |
| **§2** | `MaxCut.lean` | Switch-loss calculus, crossing-leaf switching, no-leaf path restriction & bipartite quotient lemma |
| **§3** | `OnePoleTwoPort.lean` | One-pole bound ($\iota_1(A) \le \lfloor |A|/4 \rfloor$), order-$4m$ two-port bound (allowing adjacent ports), and **disconnected $H$** |
| **§4** | `LeafBranchCore.lean`, `LeafBranch.lean` | Connected $H$ with $\ge 2$ or max $1$ crossing leaf |
| **§5** | `LeafFreeStruct.lean` | Antipodal two-port crossing hexagon, disjoint exterior pairs, mated middle triples |
| **§6** | `EndportPendant.lean`, `EndportDistinctCore.lean`, `EndportDistinctFinish.lean` | Leaf-free universal endport cuts: pendant crossing square ($a=b$) and distinct exterior neighbors ($a \ne b$, Cases 1–3) |
| **§7** | `NoEndportMu3Mu2.lean`, `NoEndportMu1.lean` | Leaf-free endport-free minima ($\mu = 0, 3, 2, 1$; 11-vertex anchored patch & 21-vertex twin-connector exclusion) |
| **§8** | `CubicIsolationCritical19.lean` | Final assembly of `problem19_vertex_critical` |

---

## Reproducing Locally

### Lean 4 + `leanchecker` Verification
```bash
cd lean
lake exe cache get
lake build Conjectures.CubicIsolationCritical19
lake env leanchecker -v Conjectures
```

### Exact Python Controls (zero dependencies)
```bash
python3 verify.py
```

Expected output:
```text
PASS Problem 19 exact controls: Q3 (2->1), J (4->3), M12 (2->2), K4 rejected; 16/8/4/1/2/6 finite tables and rejected witnesses verified.
```

---

[Return to Open Conjectures](../README.md) · [Return to catalog](../../README.md)

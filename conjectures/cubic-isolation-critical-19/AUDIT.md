# Audit Manifest — $K_{1,2}$-Isolation Vertex-Criticality (Problem 19)

## 1. Statement-Fidelity & Formalization Checklist

Source problem: Yasemin Büyükçolak and Fatih Yetgin, *$K_{1,2}$-Isolation in Triangle-Free Cubic Graphs*, [arXiv:2611.39474v1](https://arxiv.org/html/2611.39474v1#Thmtheorem19) (2026), §4, Problem 19.

| Requirement | Artifact Reference | Status |
|---|---|---|
| Exact definition of `IsK12IsolatingSet` ($\Delta(G - N_G[S]) \le 1$) and `k12IsolationNumber` ($\iota_1(G)$) | `lean/Conjectures/Spec.lean` (`set_option autoImplicit false`) | Exact match (unconditional attainment via `Finset.univ`) |
| Concrete $Q_3$ boundary checks ($\iota_1(Q_3) = 2$, $\iota_1(Q_3 - v) = 1$ for all $v \in \mathrm{Fin}\,8$) | `lean/Conjectures/Spec.lean` | Formally proved (no `native_decide`) |
| Main theorem `problem19_vertex_critical`: connected, triangle-free, cubic, $4\iota_1(G) = \|V(G)\| \implies \iota_1(G - v) = \iota_1(G) - 1$ | `lean/Conjectures/CubicIsolationCritical19.lean` | Exact match; zero extra hypotheses, no bipartiteness assumed |
| Zero-axiom proofs of external foundations: Thomassé–Yeo Theorem 1, Lam–Wei Theorem 1, Henning–Yeo Theorem 2 (`henning_yeo_atMostOne_ge4` + 14-vertex `Theta555` unreduced counterexample) | `HypergraphTransversal.lean`, `LamWei*.lean`, `HenningYeoCore.lean`, `HenningYeo.lean` | Proved from scratch; 0 custom axioms |
| All-owned declaration & axiom audit across all 21 Lean 4.33.1 + Mathlib4 modules (81,831 lines, 7,909 declarations, 7,366 theorems) | `.github/workflows/verify.yml` (`verify-lake`) | Only `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 warnings |
| External kernel replay (`leanchecker`) | `.github/workflows/verify.yml` (`verify-lake`) | Full 21-module import closure replayed |
| Exact finite Python verification controls | `verify.py` | Pure Python 3 stdlib, zero floating-point operations |

## 2. Prior-Art Check Summary (2026-12-12 UTC)

- **arXiv:** `arXiv:2611.39474v1` (2026-11-29) remains the sole version; no subsequent arXiv preprint addressing Problem 19 found.
- **OpenAlex:** Record `W7242028680` has `0` indexed forward citations.
- **Public problem catalogs:** Zero matching resolutions in `openai/math` (`231fff3d`), `1337isnot1337/solved-conjectures` (`main@ff106c75`, `research@a7f80bbb`), and Hexagon (`hexagonmath.org`).

## 3. Exact Python Verification Output (`verify.py`)

Command:
```bash
python3 verify.py
```

Exit code: `0`

```text
PASS Problem 19 exact controls: Q3 (2->1), J (4->3), M12 (2->2), K4 rejected; 16/8/4/1/2/6 finite tables and rejected witnesses verified.
```

## 4. SHA-256 Artifact Manifest (Key Top-Level & Specification Files)

| File | Bytes | SHA-256 |
|---|---:|---|
| `README.md` | 4951 | `93c78f634c74fb5b3fa139af6f15807a082fa2129113710459a3587e422429d7` |
| `meta.json` | 2148 | `78b4671dea67d5373d4002d71cb7099fb8698ded563dbc8fe19472ff2dac0b27` |
| `paper.tex` | 96999 | `0c6bb7bd6eacfd97e398ab8e9d58b59567ada0d427d71adee9b3c1ed6a6af5c6` |
| `verify.py` | 8355 | `362e70b4a688af0539d000a1f144b6a2a538e94ff2e244799e316ab3f6f94ac6` |
| `lean/Conjectures/Spec.lean` | 13369 | `45350bddbb62e6c766a7514e6ab373d70b1d9589f334ad63bdb165873e9d73f1` |
| `lean/Conjectures/CubicIsolationCritical19.lean` | 16669 | `f8d620741554bb80fdd3808ba72490b2e95606c9758c478bc7e68c3473dc79f8` |

# Verification & Statement-Fidelity Audit

- **Target:** Problem 3.5 (second question) of Aleksandar Ilić ([arXiv:2612.04870v1](https://arxiv.org/abs/2612.04870v1))
- **Toolchain:** Lean 4.33.1 + Mathlib4 (`0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`
- **Axioms (`#print axioms result`):** `[propext, Classical.choice, Quot.sound]`
- **Forbidden constructs (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `@[extern]`):** 0

## Cryptographic Digests (SHA-256)

| File | SHA-256 |
|---|---|
| `Spec.lean` | `aa06b240a8b1062a954f80fbf8d4a1c81b1a45654a089b4ba0c9ad0ada32aa3c` |
| `Proof.lean` | `c2e261fbb4552276c0bbf2a02a142f98dbc0f81efed69b1443ac93cf040b0754` |
| `verify.py` | `8a27f667f7903dc0a8174f508851307125df98f96cace7f0d666deba5db25317` |
| `paper.tex` | `3286e58ec379b80622cfbb1b42d6c49a61d66275bfb854270c1efc81017366ca` |

## Statement-Fidelity Checklist

1. **Domain & boundary cases:** `V : Type` with `[Fintype V]` is lossless for finite graphs; `SimpleGraph V` enforces undirected, loopless, parallel-edge-free graphs; `F.Connected` and `2 ≤ F.edgeFinset.card` exclude empty, disconnected, and `< 2`-edge trivial graphs; real coercion precedes `/ 4` and every edge in `X.edgeFinset` has endpoint degrees `>= 1` (zero division-by-zero loopholes).
2. **Definitions & encodings:** `LineGraphRandic.lineGraph` (vertex set `F.edgeSet`, adjacent iff distinct and sharing an endpoint in `V`) and `LineGraphRandic.randicIndex` (sum over `X.edgeFinset` of `1 / √(d_X(u) * d_X(v))` via symmetric `Sym2.lift`) match the source definitions verbatim, with zero shadowing or redefinition in `Proof.lean`.
3. **Quantifier structure & polarity:** Negates the exact universal strict-inequality question `(F.edgeFinset.card : ℝ) / 4 < randicIndex (lineGraph F)` and instantiates it with the finite connected simple graph `F(400, 998402, 1200)`.
4. **Concrete check & spec lock:** `Spec.lean` disables `autoImplicit`, proves `check_P3` (`P3.Connected ∧ |E(P3)| = 2 ∧ R(L(P3)) = 1`), and is preserved byte-for-byte in lines 1–85 of `Proof.lean`.
5. **Independent exact check (`verify.py`):** Exits `0` verifying all 5 published examples (`P3`, `P4`, `K1_3`, `C4`, `K4`), closed-form vs explicit `L(F)` agreement on 27 small `F(s, k, p)` graphs, exact `Fraction` evaluations of `F(400, 998402, 1200)` (`-860123323/100 < 0`) and `F(324, 373250, 972)` (`-559875/1156 < 0`), and the asymptotic limit `√3 - 3/2 < 1/4`.

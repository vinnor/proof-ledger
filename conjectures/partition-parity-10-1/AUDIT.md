# Verification & Statement-Fidelity Audit

- **Target:** Conjecture 10.1 of Alanazi, Kalita, Mahanta, and Saikia ([arXiv:2611.38934v1](https://arxiv.org/abs/2611.38934v1))
- **Toolchain:** Lean 4.33.1 (zero external dependencies), `-DwarningAsError=true`
- **Axioms (`#print axioms result`):** `[propext, Classical.choice, Quot.sound]`
- **Forbidden constructs (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `@[extern]`):** 0

## Cryptographic Digests (SHA-256)

| File | SHA-256 |
|---|---|
| `Spec.lean` | `e03c119c1e1a4d7613594d78cae8bac4ec52f4eee164f9765b41e936ce7f954b` |
| `Proof.lean` | `f572b1bf4a7789d89f83d73fc3fb8a4035f9199c562fda1615949006ccb7c16f` |
| `verify.py` | `80bd14f8c241d2aa97bbd0befded1ebf229e0b94d9f6c24273d06812a5bd3da3` |
| `paper.tex` | `7150c04e2f575d0734798dd8ed2f99319bb70d6ba614b8f19ea7b942bec942ad` |

## Statement-Fidelity Checklist

1. **Enumeration soundness (`allPartitionsGe2`):** `partitionsGe2UpTo n n` enumerates all non-increasing integer partitions of `n` into parts `>= 2` without truncation (`fuel = n + 1 > floor(n / (m + 2))`), duplicates, or `Nat` subtraction underflow (`rem - part` guarded by `part <= rem`).
2. **Separated-parity & convention encoding:** `isOdEuBW` and `isEdOuBW` faithfully encode distinct lower-class parts, unrestricted upper-class parts, strict separation (`lower < upper`), and single-parity inclusion under Convention (BW). `isOdEuA` and `isEdOuA` require at least one lower-class part under Convention (A). All four counting functions (`qOdEuBW`, `qEdOuBW`, `qOdEuA`, `qEdOuA`) are free of shadowing or redefinition in `Proof.lean`.
3. **Quantifiers & polarity:** Matches Conjecture 10.1 verbatim: strict `>` inequalities for all even `n > 6` (Part 1, Convention BW) and all odd `n > 15` (Part 2, Convention A).
4. **Concrete boundary checks & spec lock:** `Spec.lean` disables `autoImplicit`, proves all five concrete/boundary checks (`n = 6, 8, 10` for BW; `n = 15, 17` for A) by `rfl`, and is preserved byte-for-byte in lines 1–77 of `Proof.lean`.
5. **Independent exact check (`verify.py`):** Exits `0` confirming all 5 published examples by brute-force enumeration, brute-force vs DP equivalence (`0 <= n <= 30`), Part 1 (`8 <= n <= 200`, sharp boundary `n = 6`), Part 2 (`17 <= n <= 201`, sharp boundary `n = 15`), and exact head/asymptotic rational bounds.

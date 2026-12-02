# Verification & Statement-Fidelity Audit

- **Target:** Conjecture 10.3 of Alanazi, Kalita, Mahanta, and Saikia ([arXiv:2611.38934v1](https://arxiv.org/abs/2611.38934v1))
- **Toolchain:** Lean 4.33.1 (zero external dependencies), `-DwarningAsError=true`
- **Axioms (`#print axioms result`):** `[propext, Classical.choice, Quot.sound]`
- **Forbidden constructs (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `@[extern]`):** 0

## Cryptographic Digests (SHA-256)

| File | SHA-256 |
|---|---|
| `Spec.lean` | `c1d6efa0cb7adf0b11103319ef8597e1df4fa70f804449163584331b67ab7670` |
| `Proof.lean` | `dfc3343a5fde2fbdd47881684eb590c54e6b1a0e3468492236e9ea066257a248` |
| `verify.py` | `b3a2daa58815a05ef047b86eb979e9e648fc86affa4c0b2dbd9280101d2ad9f6` |
| `paper.tex` | `9c7062e557ce3b8282b9e4a02217fcea71b25a22ee940aa6a0877067a89022c4` |

## Statement-Fidelity Checklist

1. **Enumeration soundness (`allPartitions`):** `partitionsWithMax n n` enumerates all positive-integer partitions of `n` as non-increasing lists without truncation (`bound = n + 1 >= rem` with `v = m + 1 >= 1`), duplicates, or `Nat` subtraction underflow (`rem - v` guarded by `v <= rem`).
2. **Separated-parity & convention encoding (`inSeparatedClass`):** On non-increasing partitions, `subParts` and `supParts` partition parts by parity, enforce `x >= minPart` (`2` for non-unitary `q`, `1` for `p`), require `x > y` for every upper part `x` and lower part `y`, encode distinctness via `isStrictlyDecreasing`, and encode Convention (A) (`requireSubNonempty = false` for subscript `eu`; `true` for subscript `od`) and Convention (BW) (`requireSubNonempty = false` for both families) verbatim.
3. **Quantifiers & polarity:** Matches Conjecture 10.3 verbatim: strict `>` inequalities for all even `n >= 2` (Part 1), and for `n = 23` together with all `n >= 25` (Part 2).
4. **Concrete boundary checks & spec lock:** `Spec.lean` is preserved byte-for-byte in lines 1–77 of `Proof.lean`. Concrete checks `check_convA_n8` (`6, 1`) and `check_convA_n12` (`15, 2`) are proved by `decide` in `Spec.lean`, and `check_convBW_n23` (`266, 132`) and `check_convBW_n24` (`320, 161`, sharpness boundary `320 <= 2 * 161`) are formally proved in `Proof.lean` against the exact `Spec.lean` definitions. All helpers are isolated in `namespace PartitionParityProof`.
5. **Independent exact check (`verify.py`):** Exits `0` verifying brute-force vs DP equivalence (`n = 1..24`), all published examples, Conv (A) for even `n <= 300`, Conv (BW) for `n = 23` and `25 <= n <= 250`, and both finite 2-term sweep certificates (`Ineq 1: K=14, L=15, U=123`; `Ineq 2: K=12, L=25, U=139`).

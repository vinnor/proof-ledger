# Verification of Conjecture 6.1

The target in [Spec.lean](Spec.lean) quantifies over all natural numbers at least three. First appearances fix the labels. Each word has length $2n$, and deleting matching singletons always gives a finite reduction sequence. The polynomial uses rational arithmetic throughout.

[Proof.lean](Proof.lean) begins with the complete specification. Its final theorem `result` counts distinct words. Three Lean examples check one two-step reduction and both one-step patterns. The [Python checker](verify.py) covers every published example.

## Reproduce

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory in a Lake environment with that dependency, run

```sh
lake env lean -DwarningAsError=true Spec.lean
lake env lean -DwarningAsError=true Proof.lean
python3 -B verify.py
```

Expected axioms for `result` are `propext`, `Classical.choice` and `Quot.sound`. The checker enumerates words directly through $n=5$, compares insertion counts for $3 \le n \le 14$, tests all 8,937 signed skeletons and verifies the polynomial coefficients exactly.

[CI runs](https://github.com/vinnor/proof-ledger/actions/workflows/verify.yml) · [Version pins](meta.json)

## SHA-256 (LF)

```text
a49bd59e9a6dc0755d17b601aa799616790fcd314ad1c97a70517e517e39a6d3  Spec.lean
4ae716523658de57ca9358692114f727417549adcb0422e57775cc1ce0b3524c  Proof.lean
aada41632055f8ba10ff50766c9f13385cb95c89bf70626982a001ddb6af9a32  verify.py
```

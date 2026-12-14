# Audit scope for Erdős #556

## Statement and source

Erdős (1981), p. 13, problem (15) (`users.renyi.hu/~p_erdos/1981-32.pdf#page=5`) and the UCSD account (`mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/ThreeColorRCn.html`) are the reference points. The target is the non-strict upper bound for all integers $n\ge4$. The host has exactly $4n-3$ vertices; a larger host reduces to this one by restriction. An edge has one of three colours, symmetrically in its endpoints. A cycle witness lists $n$ distinct vertices and one colour for every successive pair including the closing edge. Diagonal values and unused colours impose no constraint. The cycle is not required to be induced.

## Prior results and attribution

- Faudree, Schelten and Schiermeyer (2003) (DOI: `10.7151/dmgt.1191`), pp. 142–143, record the orders 4, 5 and 6, the odd lower construction and the exact result at 7. See also Radziszowski's survey (revision 18, §6.3.1, `www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf`) and Sun and Yang (2011) (`jdxb.bjtu.edu.cn/EN/Y2011/V35/I2/14`) on order 8. These small cases are not asserted to be new.
- **Unrestricted colourings, asymptotic or eventual bounds.** Łuczak (1999, DOI: `10.1006/jctb.1998.1874`) obtained the upper bound $(4+o(1))n$, which does not specify the additive constant. For sufficiently large odd $n$, Kohayakawa, Simonovits and Skokan (2005, DOI: `10.1016/j.endm.2005.05.053`) announced $R_3(C_n)=4n-3$; see also Jenssen and Skokan (arXiv: `1608.05705`). For sufficiently large even $n$, Benevides and Skokan (2009, DOI: `10.1016/j.jctb.2008.12.002`) proved $R_3(C_n)=2n$. Neither eventual result covers all smaller orders.
- **Gallai colourings.** If no triangle uses three different colours, the three-colour threshold is $4n-3$ for $n=9,11$ by Bosse and Song (arXiv: `1802.06503v2`) and for all odd $n\ge7$ by Zhang, Song and Chen (arXiv: `1809.00227v2`). Under the same restriction Zhang, Song and Chen obtain $2n-2$ for even $n\ge6$ (arXiv: `1906.05263v3`). The formal statement permits rainbow triangles.
- **Common vertex deletions.** For $n=2k+1$, $k\ge3$, Yi Yu reports the bound when deleting the same set of at most $k$ vertices from two colour graphs makes both bipartite (`10.5281/zenodo.24722922`). The subsequent bound on the size of the deletion set is $k+1$ (`10.5281/zenodo.24764899`). A separate sufficient condition for $k\ge4$ requires that after a common deletion the two bipartitions can be chosen so that all four intersections of their sides have at least $k+2$ vertices each (`10.5281/zenodo.24764921`). These December 2026 preprints concern sufficient conditions, not an unconditional reduction to those cases.
- **Restricted results for $C_9$.** Erdős Problem a Day, wave 6a (`erdosproblemaday.com/report/556`, July 2026), reports the threshold 33 for Toeplitz colourings, where the colour of $ij$ depends only on $|i-j|$. Reid Ryo Kawane treats the case of one bipartite colour graph on 33 vertices (v2, Theorem 2(a), `10.5281/zenodo.24954887`) and reports further structural and symmetry exclusions (v4, `10.5281/zenodo.25142767`). The eight exact values in that report concern mixed targets, not three copies of $C_9$. These reports are cited for scope; the Lean proof does not assume their claims or rely on their computational checks.
- The analytic route credits Hao Li's path double covers (DOI: `10.1002/jgt.3190140604`), Nikiforov and Schelp, Theorem 2 (arXiv: `math/0602627v2`), Füredi and Gunderson, Theorem 1 (arXiv: `1310.6766v1`), Erdős and Gallai, (2.7) (`users.renyi.hu/~p_erdos/1959-10.pdf#page=12`), Williamson, condition (1) (DOI: `10.1007/BF02018497`) and Fan's theorem as stated by Li, Ning and Zhang (arXiv: `1109.4344v2`). They are mathematical references, not proof terms.
- These citations document dependencies and context, not an exhaustive prior-art search or a priority decision.

## Distinguishing the two routes

1. Section 2 derives the weighted path inequality directly with signed prices. The formal argument uses nonnegative integer vertex weights and signed integer prices. Its path budget also covers the empty list, of cost zero. No existence claim for an integral path cover is needed in that argument. Every path, including a singleton, must satisfy the weight bound.
2. A finite order-five refutation is useful only with a validated translation from unrestricted avoiding colourings and a sound check of all inference steps. Order seven needs both the stopping-size bound and the minimum-degree case. At order eight the cap 135 is below 136, the minimum edge count in a largest colour; a bound of 142 would be insufficient.
3. In the outsider assignment, $d+1$ outsiders require **at least $d+2$ contacts each** in the restored clique under the stated hypotheses. The complete cross join applies only before restoration. In the equal-span chord calculation test consecutive starts anywhere in the candidate group, not just at the beginning.
4. An optimum over induced bipartite sets cannot be treated as an unrestricted optimum. In the truncated variant even a bipartite extension must meet the size cutoff. A zero truncated optimum gives an average bound, not zero surplus on every larger set.
5. At $n=9$ the bipartite optimum is chosen in the densest colour. The tests on either shore use the other two colours. The empty case needs its own estimate: the alternative calculation uses 175 edges, rather than the analytic empty-case cap of 174. Both are below the required 176. A result for the empty case alone, or a result only for a prescribed partition, would not suffice.

## Exact supplemental checks

Run `python3 -B verify.py`. Every failure raises an exception even under optimized Python. The script uses integer arithmetic and contains no bundled scripts or external calls. It checks the comparisons in Section 2, including both insertion outcomes, the weighted path inequality on all 64 labelled graphs on four vertices with all 256 weight vectors, and the ordered-triple and convex margins. In the boundary comparisons the input edge caps are **not** independently derived by this script. The script is not a complete replay of the analytic appendices or of any Lean argument.

## Independent review and formal verification

**Local verification, 14 December 2026.** A source-only checkout of the Lean proof passed the package check, warning-fatal build, exact statement check, all-declaration axiom audit, external kernel replay and supplementary Python checks. The verifier built all 169 project modules plus the library wrapper. It audited 165,594 declarations, including 163,762 theorems. The main, integer and witness theorems each reported exactly `propext`, `Classical.choice` and `Quot.sound`.

This records a proof check, not a priority determination, an independent referee verdict or a CI report. The [earlier written proposal](written-README.md) was disclosed on 14 December 2026. The formal result concerns the bound, not every step in the original or companion text. The date in the metadata refers to the local verification of the Lean sources.

The SHA-256 of the ordered module manifest is `6a2a165e81348395a764a7a4b3a8864befb6365087f40467b9f462d48b059af0`. To reproduce it, sort the 169 package-relative paths under `lean/Erdos556/` lexicographically. For each file write its lowercase SHA-256, two spaces, its path and one LF. Hash the resulting UTF-8 bytes. This digest excludes the wrapper, configuration and documentation.

### Statement and source lock

Compare the complete definition of `Erdos556.Statement` and its dependencies in `lean/Erdos556/Spec.lean` with the original source. The specification must set `autoImplicit` to `false` and define the closed proposition for **every** natural number $n\ge4$. Check every quantifier, the host size and nonvacuity. Compare the exact file bytes with the independently reviewed specification. The expected SHA-256 is `f9c9905c2054513ff5fc6c266673221dc3f70c344ec5cf7a9bd66ec04ffd91ba`. A matching digest does not establish mathematical equivalence.

Require `Erdos556.erdos_556 : Erdos556.Statement` without extra parameters or hypotheses. Check the integer conversion in `Erdos556.erdos_556_int` and the injection and modular successor in `Erdos556.erdos_556_witness`. Inspect the order-five certificate and its connection to unrestricted colourings. Evaluate any different finite bound or structural route on its own hypotheses.

### Reproducing the full checks

Use the assembled package with complete, evidence-backed metadata in a fresh isolated checkout. Start at the repository root with the verification scripts, Python 3.11 or later and elan available. The recorded axiom list must match the main theorem's actual dependencies.

```sh
python3 scripts/check_package.py erdos/erdos-556
python3 scripts/verify_lake.py
```

The second command discovers modular packages. Inspect the output for `erdos/erdos-556` specifically:

1. Confirm the inventory, specification digest, Lean `4.33.1` and the locked dependency graph with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Require a warning-free source build of every module in dependency order, then the `Erdos556` library.
2. Importing `Erdos556.Main` must reach every owned module, including `Erdos556.Spec`. Check the `ALL-OWNED-SUMMARY` against the inventory. The audit must cover public and private declarations, establish that the main theorem belongs to the project and has exactly the named proposition as its type, and confirm that the proposition belongs to `Erdos556.Spec`.
3. Every owned declaration must depend only on axioms from `propext`, `Classical.choice` and `Quot.sound`. Inspect the `#print axioms` reports for the main theorem and both additional forms. The main theorem's actual dependency set must match the final metadata exactly. No custom assumption, unchecked oracle or skipped proof is acceptable.
4. Require successful external kernel replay with `lake env leanchecker -v Erdos556` from `lean/` and successful execution of `python3 -B verify.py` from the package directory.

### Required CI evidence

For the exact frozen revision, require a private verification run triggered by `workflow_dispatch` with successful `check-packages` and `verify-lean` jobs and a package-specific log confirming the build, exact statement, axiom audit, replay and Python checks. A smoke test or a skipped job is insufficient. Check both jobs and the target log again on the public pull request and on the merged main revision. Recheck changed inputs rather than carrying over earlier results.

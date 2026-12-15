# Packing-critical cacti of radius two and diameter four

**Result:** A complete structural characterization for the cactus question on [p. 26 of Gür, Gözüpek and Alizadeh](https://arxiv.org/pdf/2605.03912v1#page=26).  
**Verification:** Written proof with Python checks. This is not a formal verification.

Choose any center. Cap terminal triangle counts at seven, then cap the number of branches of each type at ten. The [manuscript](paper.tex) gives necessary leaf restrictions and a bounded arithmetic test on these seeds. For every passing seed one can reverse the two truncations independently, in the opposite order. This describes all packing chromatic numbers at once.

Criticality here means a strict decrease for **every proper subgraph**, with distances recomputed in that subgraph. The characterization includes the trees of the specified radius and diameter, not the separate question about arbitrary trees.

## Reproduction

* Run `python3 -I -B verify.py` (standard library, tested with Python 3.12). Do not enable optimization. The [verifier](verify.py) compares the classification against direct exhaustive colorings on 343 rooted forms through nine vertices, including 3,121 edge deletions. It also checks particular inflation thresholds, negative examples and changed distances. It does not enumerate the entire seed set or prove the infinite family theorem.
* Run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice. The source uses standard LaTeX, AMS packages, geometry, hyperref and booktabs. Set `SOURCE_DATE_EPOCH=1797206400` and `FORCE_SOURCE_DATE=1` for a fixed build date.
* [Audit notes](AUDIT.md) distinguish the bundled checks from additional cross-checks and discuss related results.

The question is due to Aslıhan Gür, Didem Gözüpek and Hadi Alizadeh. The family construction, proof, computational checks and exposition were developed with AI assistance. No priority claim is made.

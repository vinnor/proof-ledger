# Verification and scope

The theorem uses exactly the graph class in [Li–Sun–Yang, §6's final question](https://arxiv.org/pdf/2612.12817v1#page=22): connected simple undirected graphs, prescribed order, minimum degree at least two, and fixed integer cyclomatic number greater than two. The statistic is the directed-edge nonbacktracking Kemeny constant as defined in §2 of that paper, with a uniform target and zero self-hitting time. The output is a finite affine list of all maximizing isomorphism types, including isolated ties. The paper neither imposes a cactus or bridge hypothesis nor claims the unrestricted or vertex analogue.

## Written proof and finite checks

The general classification follows from degree-two suppression, a first-hit formula on a core with subdivision lengths, strict concavity on fixed-sum length vectors, a uniform rounding bound on each active face, and exact polynomial comparisons on finitely many congruence classes. These parts do not depend on running the checker.

The tricyclic specialization uses an exact finite certificate. The checker enumerates the 15 core types, verifies the tangent bounds and all maximizing length vectors for 6 through 24 edges, and supplies at least three values per residue for the quadratic balanced-score identity. The paper proves the extension to all larger orders. Further controls solve the original directed-edge first-hitting equations on one expansion of each core, test candidate containment on 60 boxes, reject nonsimple subdivisions, and distinguish an unbalanced nonwinner. All numerical operations in the checker are integer or rational.

## Reproduction

Use Python 3.12 and pdfLaTeX. From this directory:

```sh
python3 -I -B -S verify.py
SOURCE_DATE_EPOCH=1704067200 FORCE_SOURCE_DATE=1 pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
SOURCE_DATE_EPOCH=1704067200 FORCE_SOURCE_DATE=1 pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

Build outputs are not part of the four-file package. The result is written mathematics with Python checks; no Lean or other formal verification is claimed.

## Prior-art scope and review status

The closest results identified in a targeted preparation search are the cycle-barbell results of [Breen et al.](https://doi.org/10.1002/rsa.21144) and the bicyclic classification in [Li–Sun–Yang, §5](https://arxiv.org/pdf/2612.12817v1#page=14). Both are credited in the paper. The search did not locate an exact solution to the fixed-cyclomatic-number question for (r>2). This is a bounded search, not a claim of priority or a substitute for an independent literature review of a final release.

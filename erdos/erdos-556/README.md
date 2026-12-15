# Erdős #556: three-colour Ramsey numbers of cycles

**Statement.** For every integer $n\ge4$, every colouring of the edges of $K_{4n-3}$ with three colours contains a simple monochromatic cycle on exactly $n$ vertices. Equivalently, $R_3(C_n)\le4n-3$. Chords are allowed. The colouring need not use all three colours.

**Formal result.** The [Lean theorem](lean/Erdos556/Main.lean) proves this bound for every length in the stated range. On 14 December 2026 a clean local build of all 169 project modules passed the statement and axiom checks and external kernel replay. See the [verification record](AUDIT.md) for the precise scope.

## Earlier written proposal

The [original proposal and verification status](written-README.md) were published on 14 December 2026. The [original PDF](erdos-556.pdf), [TeX source](erdos-556.tex), [font licence](fonts/LICENSE_DEJAVU) and [original SIX check](check-six-orders.py) are preserved with that edition. The SIX script and [arithmetic checks](verify.py) cover selected computations only. The Lean proof establishes the stated bound; it does not certify every argument or enumeration in either manuscript.

The [original credits](https://github.com/vinnor/proof-ledger/blob/5c6ee46e8eeaf026ee09a6de0111f470c402ca18/erdos/erdos-556/erdos-556.tex#L96-L101) describe the research system designed and directed by vinnor, the GPT-6.3 Astra agents that developed and checked the written argument, and Codex's help with exposition and typesetting. A separate team of Astra agents formalised the result in Lean. See also the [original references](https://github.com/vinnor/proof-ledger/blob/5c6ee46e8eeaf026ee09a6de0111f470c402ca18/erdos/erdos-556/erdos-556.tex#L5654-L5669) and [archived edition](https://github.com/vinnor/proof-ledger/blob/5c6ee46e8eeaf026ee09a6de0111f470c402ca18/erdos/erdos-556/README.md).

## Origin

Bondy and Erdős posed the problem. See Erdős, 1981, p. 13 (15) (`users.renyi.hu/~p_erdos/1981-32.pdf#page=5`), the UCSD formulation (`mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/ThreeColorRCn.html`) and problem 556 (`www.erdosproblems.com/556`). The four-clique example at $4n-4$ vertices shows sharpness for odd $n\ge5$. The example is not an assertion about even lengths. There is no claim for $n=3$.

## Reading guide

- [Companion manuscript](paper.tex): statement, case map, weighted path argument, numerical comparisons and eight inline appendices. For the odd case, distinguish unrestricted optimization from optimization over induced bipartite sets, and read the outsider rule **before** applying the rounding criterion.
- [Exact supplement](verify.py): checks selected edge thresholds, the classical odd construction, the last-insertion boundary, small weighted graphs, the ordered size comparisons for $k=5,\ldots,15$ and the convex margins for $k=16,\ldots,22$, where $n=2k+1$. The program does not prove the graph reductions, regenerate every analytic table or certify an unrestricted Ramsey theorem.
- [Audit and scope](AUDIT.md): references, differences between arguments, numerical test boundaries and review status.

## Lean target

The designated theorem is `Erdos556.erdos_556 : Erdos556.Statement`. It quantifies over all natural numbers $n\ge4$. The integer formulation is `Erdos556.erdos_556_int`. The witness form, `Erdos556.erdos_556_witness`, gives an injection from the cycle positions into the host and one colour for all successive pairs, including the last-to-first edge.

The [specification](lean/Erdos556/Spec.lean) defines the closed proposition. The root module `Erdos556.Main` imports every other project module, directly or indirectly. The library wrapper `lean/Erdos556.lean` contains only `import Erdos556.Main`.

## Building the modular proof

Start in the package directory of a clean disposable checkout with elan installed. Use Lean `4.33.1` and the committed Lake manifest, which pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. Dependency setup needs network access.

```sh
cd lean
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env leanchecker -v Erdos556
```

A successful build and replay alone do not establish the statement lock or the axiom policy for all project declarations. The [audit](AUDIT.md) describes those checks. Use a fresh checkout for them, without generated files such as `.lake` or manuscript output.

## Supplemental checks and manuscript

Run from the package directory, one level above `lean/`. The arithmetic uses Python 3.11 or later and only the standard library. It needs no input, network, credentials or solver. The manuscript requires XeLaTeX, standard LaTeX packages including fontspec and fvextra, and the DejaVu Serif, Sans and Sans Mono fonts. No shell escape, external source files or bibliography processor are needed.

```sh
python3 -B verify.py
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
```

Check the final log for unresolved references, duplicate labels, missing characters and layout errors. The [audit](AUDIT.md) distinguishes these reproducibility checks from the proof obligations.

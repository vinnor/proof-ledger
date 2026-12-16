# Weakly external charges in loopless multigraphs of maximum degree five

**Written proof with exact Python checks.** The answer to the [multigraph question of Iarochkin, Mamleev, Shapko, Solganik and Yurov](https://arxiv.org/pdf/2612.19394v1#page=39) is yes. The full [Theorem 1.1](https://arxiv.org/pdf/2612.19394v1#page=2) extends, not just the bisection conclusion.

Sign the vertices of any finite loopless multigraph of maximum degree at most five by $+1$ or $-1$. Count parallel edges separately. Require at most $\lceil d(v)/2\rceil$ edges at each vertex $v$ to join it to vertices of the same sign. The possible sums of the signs are nonempty and contain **every** integer of the right parity between the minimum and maximum. No connectivity or regularity is required.

The proof uses the original authors' least-level method. Parallel edges can prevent a pair of flips from meeting below that level. Counting bad vertices confines the resulting sink counts to two consecutive integers, too close to straddle a missing count.

- [Written proof](paper.tex)
- [Scope, prior art and audit](AUDIT.md)
- [Standalone Python checks](verify.py)

Run `python3 -I -B -S verify.py` with Python 3.12 or later. This checks all 64,478 labelled loopless multigraphs of maximum degree at most five on zero through five vertices (2,035,491 signings), local inequalities and controls including two degree-six examples with charge gaps. The unrestricted theorem does not rely on enumeration. This is not a formal verification.

To regenerate the PDF with the same Tectonic distribution and bundle:

```sh
export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
tectonic --untrusted paper.tex
```

## Contributions

Iarochkin, Mamleev, Shapko, Solganik and Yurov proved the simple-graph theorem and asked about loopless multigraphs. The multigraph argument and checks were developed with AI assistance (GPT-6.3 Astra High).

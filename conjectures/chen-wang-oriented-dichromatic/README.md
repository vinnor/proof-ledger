# Complete pairs in tournaments at the dichromatic threshold three

**Written proof with exact Python checks.** [Guantao Chen and Shengze Wang, *Coloring, complete pairs, and domination in tournaments*, Question 10.1](https://arxiv.org/pdf/2612.23355v1#page=25) ask whether sufficiently large dichromatic number forces a complete pair with dichromatic number at least three on each side.

**Yes.** There exists a fixed integer $N$ such that every finite tournament of dichromatic number at least $N$ contains disjoint sets $A,B$ with all cross-arcs directed from $A$ to $B$, where neither induced tournament can be partitioned into two transitive sets. The sets are chosen freely, not inside two prescribed parts. Chen and Wang showed that four in place of three is impossible in general.

The key step uses a linear order with locally bounded backedge neighborhoods. A directed triangle between the ends of a backedge can force those ends to have different colors in any two-coloring into transitive sets. An odd cycle of such constraints produces one side of the pair. If the cycle has too much contact with an outside interval, two contacts of the same parity give another obstruction while leaving enough of the opposite interval untouched.

- [Proof and references](paper.tex)
- [Source, prior work and audit notes](AUDIT.md)
- [Standalone checker](verify.py)

Run `python3 -I -B -S verify.py` with Python 3.12. The script tests the seven-vertex obstruction, five-vertex orientations, examples of parity closure, shared protecting triangles, small three-part graphs and the parameter arithmetic on a finite range. It includes controls where removing a protection restores two-colorability. It is not a formal verification or a proof for unbounded tournament order.

To build the paper with Tectonic 0.17.0 and the same bundle:

```sh
export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
tectonic --untrusted -b https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper.tex
```

Chen and Wang posed the question. The argument and computations were prepared with AI assistance (GPT-6.3 Astra High).

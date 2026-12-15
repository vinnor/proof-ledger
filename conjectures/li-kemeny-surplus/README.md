# Fixed-surplus maximizers of the nonbacktracking Kemeny constant

**Written result with exact Python checks.** For every fixed integer cyclomatic number (r>2) and every prescribed order, the paper classifies all connected simple graphs of minimum degree at least two that maximize the directed-edge nonbacktracking Kemeny constant. The finite list consists of arithmetic subdivision families and includes all ties up to isomorphism. For (r=3) it gives the unique maximizer explicitly at every feasible order.

This answers the last question of [Li, Sun and Yang, §6](https://arxiv.org/pdf/2612.12817v1#page=22). It does not address their preceding unrestricted asymptotics question or the vertex first-hitting-time variant.

- [Written proof](paper.tex)
- [Verification and scope](AUDIT.md)

Run `python3 -I -B -S verify.py` with Python 3.12 and assertions enabled. The checker verifies the finite tricyclic certificates and small controls for the general method. It is not a formal proof or a catalogue compiler for arbitrary surplus.

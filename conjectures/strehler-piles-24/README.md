# Reversing twenty-four doubled piles in 376 exchanges

**Written proof with exact Python checks.** The minimum is **376**, so a(24) = 376 for [OEIS A013927](https://oeis.org/A013927). Piles are unordered pairs, and a move exchanges one card from each of two adjacent piles. This settles the n = 24 case left open in [Strehler, §5](https://arxiv.org/pdf/2612.11309v1#page=7), not n = 26 or the general conjecture.

[Written proof (TeX)](paper.tex) · [Exact certificate](verify.py) · [Scope and verification](AUDIT.md)

Run `python3 -I -B -S verify.py` with Python 3.12 or newer. It replays all 376 exchanges and checks the exact endpoint. The lower bound is proved in the paper.

To build the PDF on the same TeX distribution:

    export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
    tectonic -C --untrusted --keep-logs paper.tex

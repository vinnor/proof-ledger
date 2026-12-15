# The maximum number of SETs on seventeen cards is 30

This answers the 17-card case singled out in [Justin Stevens, arXiv:2611.18722v1, §VI](https://arxiv.org/pdf/2611.18722v1#page=4). Among all 17-element subsets of the ordinary 81-card deck, the maximum number of unordered SET triples is 30. There is an explicit board attaining 30, and the upper bound applies to every board, including ones that do not lie in a three-dimensional affine subspace.

[Written proof](paper.tex) · [Exact finite checks](verify.py) · [Sources and audit notes](AUDIT.md)

Run `python3 -I -B -S verify.py` with Python 3.12 or later. The checks supplement the analytic proof; they do not exhaust all 17-card boards. Other board sizes and higher dimensions are outside the result.

For a reproducible PDF on the same TeX distribution:

    export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
    tectonic --untrusted paper.tex

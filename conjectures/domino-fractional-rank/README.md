# The exact asymptotic fractional biclique partition number of the Domino

**Written proof with exact Python checks.** The asymptotic fractional biclique partition number of the Domino graph is exactly the contact rate \(\rho\), with
\(2.244641014820507224 < \rho < 2.244641014820507225\).
The contact equations defining \(\rho\) are in Section 1 of the manuscript. The decimal interval is not the definition.

[Written proof (TeX)](paper.tex) · [Exact finite checks](verify.py) · [Audit notes](AUDIT.md)

This answers the exact limit question posed by Ghosal and Karrenbauer in their [February 2025 preprint, p. 6](https://arxiv.org/pdf/2502.06730v1#page=6) and [SEA 2025 paper, §3](https://doi.org/10.4230/LIPIcs.SEA.2025.18). [Herrmann and Karrenbauer](https://arxiv.org/abs/2612.13174v1) subsequently revisited it and tightened the bounds. Let \(D\) have rows 011, 111, 110, and let \(L_n\) be the minimum total nonnegative weight of all-one rectangles of \(D^{\otimes n}\) when each supported cell has total weight exactly one. The theorem states \(\lim_{n\to\infty} L_n^{1/n}=\rho\). This is not an integral partition or a fractional covering result.

The [December manuscript linked by Herrmann and Karrenbauer](https://gitlab.mpi-klsb.mpg.de/karrenba/asymptoticbicliquepartition/-/blob/615bb1f7996435f8630c666947374684e61b8ec2/main.pdf) supplied the contact lower bound and the recipe, channel and spectral methods. Its §8.4 (pp. 22–26) already gives exact signed rank-one decompositions, including negative star centers, absolute-moment estimates, and tensor-and-type extraction. This proof also reuses its exact tail and apex atoms \(X=1-89i/191,\ Y=Z=1+60i/191\).

The added upper-bound argument uses a contact-calibrated deformation and orientation erasure, new intermediate interval estimates, and a sharper comparison for those inherited tail atoms. Together they give a bound at \(\rho\) for each positive exponent, pointwise on every supported edge word. Signed arrays are used in the proof, not as partition weights.

Run the auxiliary checks with `python3 -B verify.py`. They check rational root brackets, uniform small-exponent inequalities, endpoint bounds for 24 intermediate intervals, the tail, and two negative controls. The analytic proof justifies extending these checks to the moment estimates and the root limit. This is not a Lean formalization.

Build the PDF with a fixed timestamp on the same TeX distribution:

    export SOURCE_DATE_EPOCH=1797120000 FORCE_SOURCE_DATE=1 TZ=UTC
    tectonic --untrusted paper.tex

The contact-rate extension was developed in an AI-assisted investigation (GPT-6.3 Astra High), and the written package and checks were prepared with the same model. No claim of priority is made.

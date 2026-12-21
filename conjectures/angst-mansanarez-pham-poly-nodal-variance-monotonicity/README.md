# A two-index reversal for limiting nodal-volume variance

**Written result with exact Python checks.** For the cube-frequency model in [Angst, Mansanarez, Pham and Poly, arXiv:2612.30202v1](https://arxiv.org/abs/2612.30202v1), the limiting nodal-volume variance coefficient satisfies $\mathcal V_d(10^{-120})<\mathcal V_d(1/2)$ in the single dimension $d=10^{40}$. Thus the proposed nonincreasing dependence on the stability index in Remark 1.7 does not hold in every dimension. This does not decide the one-dimensional case illustrated in the paper, the least failing dimension, the full profile, the mean, or the Gaussian endpoint.

[Paper](paper.tex) · [Audit and scope](AUDIT.md) · [Arithmetic checker](verify.py)

Run `python3 -B verify.py` with Python 3. The checker certifies finite rational bounds for Poisson events, frequency concentration, two-wave curvature, truncation and the final variance separation. It rejects deliberately invalid dimension, amplitude range and transversality controls. The probability, geometry and limiting arguments are written proofs, not simulations or formal verification.

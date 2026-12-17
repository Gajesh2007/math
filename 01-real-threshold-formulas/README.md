# Superlinear Parity and Superquadratic Explicit Lower Bounds for Unbounded-Depth Real-Threshold Formulas

**Author:** Gajesh Naik  
**Date:** December 2026

- **Compiled PDF:** [`paper.pdf`](paper.pdf)
- **LaTeX Source:** [`paper.tex`](paper.tex)
- **Zero-Float Verifier:** [`verify.py`](verify.py)

## Main Results

Let a *real-threshold formula* be a tree of unbounded depth and fan-in whose internal gates are arbitrary real-weighted linear threshold functions, measured by leaf count $S$.

1. **Multiplicity-Splitting Influence Bound (Theorem A):** Every real-threshold formula $F$ with $S \ge 1$ leaves satisfies
   $$I(F) \le \frac{13}{4}\,S\,2^{-\sqrt{(5/26)\log_2 S}},$$
   via an elementary induction with constants $C_k = (15\cdot 3^k - 11)/4$ (also yielding fractional-influence bounds $\sum_i I_i(F)^\gamma \le O_\gamma(S \cdot 2^{-\Omega_\gamma(\sqrt{\log S})})$ for all $0 < \gamma < 1/(1 + \log_2 3)$, in particular $\gamma \le 5/13$). Consequently, computing $\mathrm{PARITY}_N$ with correlation $\rho > 0$ requires at least $\frac{4\rho}{13}\,N\,2^{\sqrt{(5/26)\log_2 N}}$ leaves.
2. **Skew-Splitting Sharpening (Theorem B):** Using an adaptive $\lambda$-stopping skew-splitting rule and second-moment orientation control,
   $$I(F) \le 2^{20}(1 + \log_2 S)^2\,S\,2^{-\sqrt{(4/5)\log_2 S}},$$
   yielding $\Omega\bigl(\rho N\,2^{\sqrt{(4/5)\log_2 N}} / (\log_2 N)^2\bigr)$ leaves for $\mathrm{PARITY}_N$.
3. **Explicit Superquadratic Average-Case Lower Bound in `LOGSPACE` (Theorems C & D):** For the explicit logarithmic-space function $F_N(x, z)$ defined as the constant coefficient of $z \cdot x^{-1}$ in the cubic Kummer field $\mathbb{F}_2[U]/(U^{2\cdot 3^j} + U^{3^j} + 1)$, every unbounded-depth real-threshold formula achieving correlation $\rho \ge N^{-1/5}$ requires
   $$\Omega\!\left(\frac{\rho^3 N^2\,2^{\sqrt{(4/5)\log_2 N}}}{(\log_2 N)^6}\right) \quad\text{and}\quad \Omega\!\left(\frac{\rho^3 N^2\,2^{\sqrt{(5/26)\log_2 N}}}{(\log_2 N)^5}\right)$$
   leaves, surpassing $N^2$ by a $2^{\Omega(\sqrt{\log N})}$ factor even for average-case computation. The bound extends to formulas augmented with auxiliary binary, symmetric, and abelian-group gates totaling $O(N^{2-\delta})$ input pins with exponent $\sqrt{(4\delta/5)\log_2 N}$.

## Reproducibility

Compile the PDF from source (requires [`tectonic`](https://tectonic-typesetting.github.io/) or a standard TeX distribution):

```bash
tectonic -X compile paper.tex
```

Run the standalone exact zero-float verification suite (`233,055` exact checks, pure Python stdlib):

```bash
python3 -B -W error verify.py
```

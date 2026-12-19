# Smooth Signed-Fourier Potentials, Additive Spectral-Norm Formula Bounds, and Exact Quadratic Lower Bounds Over Affine Leaves

**Gajesh Naik, December 2026**

The paper studies De Morgan formulas on $\mathbb{F}_2^N$ with arbitrary Boolean leaves, counted per occurrence. Leaf $i$ has sign $l_i$ and spectral norm $B_i=\sum_\gamma|\widehat{l_i}(\gamma)|\ge 1$. The main tool is the smooth signed-Fourier potential

$$F(\alpha,\beta)=\sum_\gamma \alpha_\gamma\beta_\gamma\ln(\alpha_\gamma^2+\beta_\gamma^2),\qquad \Psi(u,v)=\|u\|_2\|v\|_2\,F\big(\widehat u/\|u\|_2,\ \widehat v/\|v\|_2\big).$$

$F$ is not jointly $C^2$. It is, however, separable and real-analytic in each argument separately, and certificate splits move only one argument at a time. Splitting changes $\Psi$ by at most

$$\Lambda=2+\kappa\quad\text{times the increase of a product of norms, where}\quad \kappa=\tfrac12\sqrt{9+6\sqrt3}\in(2.2018,\,2.2019),\quad \Lambda<4.2019.$$

These increments telescope along every fractional certificate routing. At the root, $\Psi$ equals a Fourier entropy exactly. At a leaf, a Hadamard three-lines argument bounds it by $1+\tfrac2e+e\ln B_i$, and the bound is $0$ for affine leaves.

## Main results

All proofs are complete and self-contained.

- **Master inequality.** Let $(q_i)$ be any fractional certificate routing. Then
  $$\sum_i\omega_i\sqrt{q_i}\ \ge\ \Lambda+\mathcal E(f),$$
  where $\omega_i=\Lambda$ for an affine leaf and $\omega_i=\Lambda+1+\tfrac2e+e\ln B_i$ otherwise. Here $\mathcal E(f)=\sqrt{PQ}\,H(\pi_f)$ is the normalized Fourier entropy.
- **Additive spectral-norm bound.** Suppose $|\mathbb E fg|\ge c$ and $\max_\gamma|\widehat g(\gamma)|\le 2^{-b}$, and put $\bar c=c-2^{-b}$. Then
  $$\sum_i\sqrt{q_i}\,(1+\ln B_i)\ \ge\ \tfrac{\bar c^2}{24}\big(b\ln 2-\ln(2/\bar c^2)\big).$$
  If $b\ge4\log_2(4/c)$, the left side is at least $c^2b/124$, and $\sum_i(1+\ln B_i)^2\ge c^4b^2/15376$.
- **Inner product over affine leaves** ($N=2m$). For every $m\ge1$, $m^2/37<L_{\mathrm{DM}\circ\oplus}(\mathrm{IP}_m)$. For every $m\ge2$, $L_{\mathrm{DM}\circ\oplus}(\mathrm{IP}_m)\le 2m^2-2$.
  - Sharper upper bounds: $\tfrac43m^2$ for $m=3\cdot2^t$, and $\tfrac32m^2$ for $m=2^t\ge2$.
  - Small cases: $L(\mathrm{IP}_1)=2$, $L(\mathrm{IP}_2)\le6$, $L(\mathrm{IP}_3)\le12$.
  - So $N^2/148<L_{\mathrm{DM}\circ\oplus}(\mathrm{IP}_m)<N^2/2$ for all $m\ge2$, which is $\Theta(N^2)$, with no iterated-logarithm loss.
  - Correlation: every size-$S$ formula over affine leaves satisfies $|\mathbb E(-1)^{F+\mathrm{IP}_m}|\le 7S^{1/4}m^{-1/2}+2^{1-m/4}$.
- **Mixed leaves.** Different kinds of leaves share one additive budget, $\sum_i\omega_i^2\ge(m\ln2)^2$.
  - Spectral norms of common gadgets:
    - AND or OR of affine literals: $B<3$;
    - parity decision tree with $\lambda$ leaves: $B\le\lambda$;
    - function of $k$ linear forms: $B\le2^{k/2}$, with equality for bent functions;
    - parity subformula with $t$ AND/OR gates: $B\le2^t$.
  - Fan-in-two formulas whose XOR subtrees contain at most $d$ AND/OR gates need more than $m^2/(75(1+d))$ leaves.
  - Conjunctions of parities as leaves need more than $m^2/180$ leaves.
- **Second proof by cluster decomposition** (deterministic routings). This proof uses neither the potential nor the split lemma:
  $$\sum_i\sqrt{p_i}\big(C_{\mathrm{cl}}+[B_i>1](1+e\ln B_i)\big)\ge\mathcal E(f),\qquad C_{\mathrm{cl}}=\sqrt2\big(\tfrac1e+\ln3\big)\Big(1+\tfrac{2}{1-\sqrt{2/3}}\Big)<25.$$
  It follows that $L_{\mathrm{DM}\circ\oplus}(\mathrm{IP}_m)\ge(m\ln2-\tfrac12)^2/625$.
- **Causal verification of equality on a bipartite supply graph.** Consider a sound causal protocol that accepts a $2^{-\delta}$ fraction of the diagonal inputs, with sampling marginal $p\in(0,\tfrac12]$. It communicates
  $$W\ \ge\ t+\frac{(3-2p)\,d}{2(1-p)}-\frac{2\delta}{1-p}$$
  bits. On $K_{n,n}$, this forces $(\tfrac52-\tfrac1n)B$ bits per directed arc, which is $\tfrac94B$ on $K_{4,4}$. For bipartite internal demands the bound $t+2d-4\delta$ is matched by a protocol with $W=t+2d+|V_L|+|V_R|-1$.

## Files

- `paper.tex`, `paper.pdf`: the paper.
- `verify.py`: an exact verifier that uses only the Python standard library. It uses integers and `fractions.Fraction` only, and audits its own syntax tree to confirm there are no float or complex literals, no true division, and no floating-point `math` calls. Logarithms, square roots, $e$ and $\sqrt3$ are handled with certified rational interval enclosures.

  It checks every identity, certificate, constant and finite construction in the paper:
  - the Hessian formula and the sum-of-squares and Sturm certificates for $\kappa$;
  - the split, telescoping and master inequalities on random formulas with fractional routings;
  - the root identity and the inner-product closed form, as exact logarithm identities;
  - the leaf three-lines algebra, including the cancellation of the zero-coordinate coefficients;
  - all explicit formulas for $\mathrm{IP}_m$, on every input;
  - the gadget norms and the cluster decomposition;
  - the causal-protocol entropy inequalities.

## Build and verify

```sh
tectonic -X compile paper.tex
python3 -B -W error verify.py
```

The verifier runs in about two seconds and exits with status 0 when all checks pass.

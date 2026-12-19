# Abelian-Category Functor Dimensions, Irrational Extreme Sylvester Ranks on $\mathcal{T}_3$, and Universal $O(m^{-2})$ Flag Rigidity on $M_3(\mathbb{F}_3)$

**Author:** Gajesh Naik · December 2026

This folder contains a self-contained monograph (`paper.tex`, `paper.pdf`) and an exact,
zero-floating-point verification script (`verify.py`) for every finite computation in it.

## Main results

**Functor dimensions.** Every normalized Sylvester matrix rank function $\sigma$ (arbitrary
real values) on a unital $\mathbb F_2$-algebra $R$ induces a unique exact, nonnegative, additive
dimension $d$ on the $\mathbb F_2$-linear abelian category of finitely presented additive functors
$(R\text{-mod}^{\rm fp},\mathbb F_2\text{-Vect})$, with
$d(\operatorname{im}C)=\sigma(C)$ and $d(\ker C)=k-\sigma(C)$ for every matrix $C$ with $k$ columns.

**Six equivalent forms.** At each fixed level $(m,\lambda)$, the flag inequality
$M_3\le\lambda M_1$ on $M_3(\mathbb F_3)$ in all abelian categories with additive dimension is
equivalent to the same inequality in functor categories of Sylvester ranks, to a linear
inequality for all rank tables, and to two forms of a pencil inequality over the three-arrow
algebra $\mathcal T_3$; these imply the version for von Neumann regular algebras and the
inequality for homogeneous binary wire prices. The last transfer is one-way: the wire prices
form a **proper subclass** of the rank tables (a Hamming-square table separates them, since
homogeneity would require $80\le 76+3$).

**Irrational extreme rank.** On the five-dimensional three-arrow algebra $\mathcal T_3$ there is a
faithful extreme rank with $\sigma(a)=\sigma(b)=\tfrac12$ and $\sigma(c)=\tfrac{\sqrt2-1}{2}\notin\mathbb Q$,
so it factors through no matrix ring $M_\ell(D)$ over a division ring. Moreover $2k+5$ rank tests on
matrices of size $\le 3\cdot2^k+1$ force $2^{k+2}\mid\ell$ for every such realization.

**Universal flag rigidity.** For flags of range $m$ indexed by $M_3(\mathbb F_3)$ in any
$\mathbb F_2$-linear abelian category with additive dimension (hence for all Sylvester ranks):

$$H_2\le 268\,b+100\,f,\qquad M_3\le\Bigl(3-\frac{2}{268\,m^2}\Bigr)M_1\quad(m\ge1).$$

Also: $M_3\le\tfrac{65}{28}M_1$ under a nonzero additive period (optimal constants
$a_1=\tfrac{19}{28}$, $a_2=\tfrac{9}{13}$, $a_3=\tfrac{4111}{5616}$ for periods of rank 1, 2, 3); a binary
example with $M_3=\tfrac{13}{6}M_1$; for real scores with at most $k$ distinct values per site, over any
field of characteristic $\ne3$ (including characteristic $0$), $3M_1-M_3\ge c\,k^{-8}M_1$ with an explicit
absolute constant $c$; and a *conditional* conversion: under explicitly stated small-height hypotheses
with local comparison constant $A$, $3M_1-M_3\ge 921M_1/((300A+210)m^2+363)$ (these hypotheses are not
proved in the paper, and no unconditional bound beyond $2/(268m^2)$ is claimed).

**Gaussian quantization and finite realizations.**
- Exact threshold of the Gaussian pair test:
  $m^2d_m=2\log m-\tfrac32\log\log m+1+\log\frac{3}{4\sqrt{2\pi}}+o(1)$
  (a statement about the Gaussian pair test only, not a bound for flag placements).
- The common Gaussian target at threshold $t=\tfrac1{32}$ is realized for all 26 points and lines of
  $\mathrm{PG}(2,3)$ jointly in characteristic two, via exterior squares of a size-two fitting in
  $\mathrm{GF}(64)^7$.
- Exact binary carries modulo $5^v$ from regular representations, with window laws within $4\cdot 2^h/q$
  of uniform.
- The $702$ minimal non-Fano obstructions in characteristic two form a single $\mathrm{PGL}(3,3)$-orbit;
  all $835$ maximal pattern-free configurations (over orbit representatives of point sets) have
  explicit $\mathbb F_{16}$-witnesses.

## Build and verify

```sh
tectonic -X compile paper.tex
python3 -B -W error verify.py
```

`verify.py` uses only the Python 3 standard library. An AST self-audit at the top rejects float
and complex literals, true division, `float()`/`complex()`, and floating-point `math` functions; all
checks use integers, `fractions.Fraction`, and finite-field arithmetic. It runs in a few seconds.

## Files

- `paper.tex`, `paper.pdf` — the monograph.
- `verify.py` — exact verification of all finite computations (orbit tables, rational certificates,
  finite-field matrices, witnesses, constant bookkeeping).
- `README.md` — this file.

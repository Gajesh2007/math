# Characteristic Barriers and Two-Level Extremals on $M_3(\mathbb{F}_3)$, Two-Level Affine Network Tests, and Multiplicative Complexity of Shifted Equality

**Author:** Gajesh Naik · **Date:** December 2026

This folder contains a self-contained monograph (`paper.tex`, `paper.pdf`) and an exact verification script (`verify.py`). Every theorem is unconditional and proved in full in the paper. Every finite computation the proofs use is reproduced by the script. No recent preprints are used.

## Main results

### Part I — Flags on $M_3(\mathbb{F}_3)$

A *placement* assigns a flag of subspaces $F^x$ to each matrix $x\in G=M_3(\mathbb{F}_3)$. $M_j$ is the mean squared flag distance over pairs with $\operatorname{rk}(x-y)=j$. Over every field, $M_3\le M_1+M_2\le 3M_1$, by a quadrangle inequality for flags.

- **Theorem A (characteristic-3 isometric placement).** Over any field of characteristic 3, the graph placement $\Gamma_x=\{(v,xv)\}$ satisfies $d^2(F^x,F^y)=2m^2\operatorname{rk}(x-y)$ and $H=2\operatorname{rk}(x-y)$ at every range $m$. Hence $b=f=0$ and $M_3=3M_1$ exactly.
- **Corollary 4.1 (characteristic barrier).** Suppose a relaxation's constraints hold for every $\mathbb{F}_3$-placement. Examples are modular-lattice identities, polymatroid and Ingleton inequalities, linear rank inequalities valid over all fields, the quadrangle inequality, and Fourier positivity of characteristic-blind kernels. Then the relaxation cannot certify a ratio below 3. Going below 3 over $\mathbb{F}_2$ needs a characteristic-2 input.
- **Theorem B (the $13/9$ ceiling).** If the squared-distance kernel is conditionally negative definite, then $M_3\le\frac{13}{9}M_1$, and this is sharp. The bound covers:
  - coordinate placements, Hamming and one-hot codes, and threshold roundings of arbitrary Hilbert-space vectors;
  - graph placements of every representation of $(G,+)$ in characteristic $\ne 3$.

  The kernel $1-\frac23\operatorname{rk}(x-y)$ is not positive semidefinite: its rank-2 Fourier coefficient is $-76/3$.
- **Theorem C (two-level placements).** Suppose every nonzero squared distance lies in $[\kappa,2\kappa]$. Then $M_3\le\frac{26}{9}M_1$. The sharp bound $M_3\le\frac{13}{6}M_1$ holds whenever $p_1\le\frac1{13}$; for example, it holds whenever all fibres are rank-one cliques, and such cliques have at most 27 elements (Lemma 6.5).
  - Proposition 6.7 reduces the conjectured $13/6$ bound to a single-set inequality.
  - Proposition 6.9 checks that inequality exactly on 64 subspaces, using exact rational Dinkelbach optimisation. The maximum is $13/6$.

### Part II — Affine networks

- **Theorem D (affine price).** Let the sites carry equal-dimensional subspaces $E_v$ of an $\mathbb{F}_2$-space, and set $\pi(u,v)=N-\dim(E_u\cap E_v)$. Every affine network implementing demand $D$ with supply $s$ then satisfies $\pi\cdot s\ge\pi\cdot D$.
- **Theorem E (two-level test).** Every affine network satisfies $W^+\ge 2W^-$, where $W^\pm$ are the positive and negative parts of $s-D$.
- **Theorem F (exclusion beyond all cut tests).** The 26-projection instance has these properties:
  - it passes all $2^{25}-1$ cut tests with slack $\ge 1$;
  - its square-root rank price gap is $2868\sqrt3-924\sqrt2-3657\in(3,4)$;
  - it violates the two-level test by $1389$, since $W^+=4815<6204=2W^-$.

  So it has no affine realisation. Every decomposition into $h$ polynomial-affine networks has a term of net degree at least $695-2(h-1)$.
- **Corollary 10.4 (uniform widths on $M_3(\mathbb{F}_3)$).** There are width ranges that pass every cut test and save price but have no affine realisation.

### Part III — Circuits

- **Theorem G (gate-type blindness).** Consider any tensor price that is monotone under local images.
  - All 8 AND-type gate arrays are locally equivalent to $\mathrm{GHZ}_2$, and XOR/XNOR are locally equivalent to $\mathrm{W}$.
  - For every nondegenerate gate $g$ on sites $x,y,z$: $\max\text{side}\le P(T_{\rm XOR})\le P(T_g)\le P(T_{\rm AND})\le J_Y(x,y,z)\le 2\max\text{side}$.
- **Lemma 13.1 / Corollary 13.2.** $\deg_{\mathbb{F}_2}\mathrm{ShiftEq}_D=D+k$, with an exact top-degree formula. Hence $M_\wedge(\mathrm{ShiftEq}_D)\ge D+k-1$.
- **Theorem H.** $R(n)\le 7\cdot4^{L(n)}n\le 28\cdot16^{\log^* n}n$ for binary polynomial multiplication. The proof is elementary: segmentation and evaluation over small extension fields, with no algebraic-geometry codes. It follows that $D+k-1\le M_\wedge(\mathrm{ShiftEq}_D)\le\min\{kD,\,2D+28\cdot16^{\log^*D}D\}$.
- **Theorem I (switching lower bound).** Every selector-only (switching) circuit for the cyclic shift needs at least $(k-1)D+1$ gates. Circuits below that bound must code.
- **Theorem J (reduction).** A multi-bank shifted table lookup on $N$ bits has:
  - circuit size at most $qb\,S(m)+(9+4b/t)N$;
  - multiplicative complexity at most $(28\cdot16^{\log^*N}+8+b/t)N$.

  Here $S(m)$ is the Boolean circuit size of multiplying binary polynomials. So superlinear lower bounds for the lookup would give superlinear lower bounds for $S$.

## Files

| File | Content |
|---|---|
| `paper.tex` | LaTeX source (standard packages only, inline bibliography) |
| `paper.pdf` | Compiled paper |
| `verify.py` | Exact verification script (Python standard library only) |
| `README.md` | This file |

## Building the paper

```sh
tectonic -X compile paper.tex
```

The source compiles without warnings.

## Running the verifier

```sh
python3 -B -W error verify.py
```

The script uses only `int`, `bool` and `fractions.Fraction`. Before doing anything else, it audits its own syntax tree and rejects:
- floating-point literals;
- true division and the power operator;
- floating-point or transcendental functions;
- imports outside `ast`, `sys`, `operator`, `fractions` and `itertools`.

A successful run takes about five seconds, prints `checks passed: 136458` and `ALL CHECKS PASSED`, and exits with status 0. Appendix A of the paper maps each section of the script to the results it checks, including:
- the character table of $M_3(\mathbb{F}_3)$;
- all $2^{25}-1$ cuts of the 26-projection instance;
- the 64-subspace survey;
- all 16 binary gate arrays;
- full algebraic normal forms of $\mathrm{ShiftEq}_D$ for $D\le 8$;
- explicit bilinear algorithms;
- exhaustive evaluation of the circuits.

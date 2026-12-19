# Kernel-Star Fano Designs and Joint Lattice Bounds on $M_3(\mathbb{F}_3)$, Incompatible Rectangle Flags, and Distributed-Control Network Complexity

**Author:** Gajesh Naik · **Date:** December 2026

## Summary

This monograph studies flags in $\mathbb{F}_2$-linear abelian categories with an additive
dimension, placed over the matrix space $M_3(\mathbb{F}_3)$, together with a family of
distributed-control network problems. The main results are the following.

- **Inequality N2.** A linear rank inequality on fourteen subobjects: the seven points and
  seven lines of a complete quadrangle with its diagonal line, with one incidence left
  out. It holds in every $\mathbb{F}_2$-linear abelian category with additive dimension.
  The proof uses the Fano law once and seventeen consequences of the modular law. The
  inequality evaluates to $0$ on $\mathrm{PG}(2,2)$ and to $-1$ on $\mathrm{PG}(2,3)$.
- **Kernel-star transfer (Theorems A′ and A).** A design of fourteen matrices in
  $M_3(\mathbb{F}_3)$ is covered by thirteen faces. With the top-cut face lemma, it
  transfers N2 to placements:
  - $26f^\varphi \ge Q^{[\min S]} + Q^{[\max S]}$ for every regrading;
  - $24M_1 - 8M_2 - 3M_3 \ge 0$ at range one.

  Hence $\Lambda_1^{\mathrm{add}} \le \frac{32}{11} = 3 - \frac{1}{11}$ and
  $H_3 \le 32\Delta$. The value $\frac{32}{11}$ is attained by the corresponding linear
  program at $(M_1,M_2,M_3)=(1,\frac{21}{11},\frac{32}{11})$.
- **Ranges two and three (Theorem B).** Exact certificates give the following bounds:
  - $\Lambda_2^{\mathrm{add}} \le \frac{12880}{4297} = 3 - \frac{11}{4297}$;
  - $H_3 \le \frac{671}{2}\Delta$;
  - $\Lambda_3^{\mathrm{add}} \le \frac{125484}{41843}$.

  These corollaries use the bound $H_2 \le 268b + 100f$ from the author's earlier
  monograph.
- **Incompatible rectangle flags (Theorem C).** For nested flags with both levels capped
  at $\frac{13}{6}$, the histogram linear program still allows $\frac{209300}{69833}$.
  Actual constructions do not reach this:
  - Every tensor-nested rectangle flag, built from a monotone $\Phi$ over row and column
    projections, satisfies $M_3 \le \frac{13}{6}M_1$. Equality holds for affine $\Phi$,
    and only for affine $\Phi$ when the projections are distinct.
  - The regular monoid module $\mathbb{F}_2[M_3(\mathbb{F}_3)]$ (dimension 19,683) has
    $M_3/M_1 = \frac{309013389}{230925617}$.
- **Distributed control.** The results for the permutation-equality predicate are:
  - the exact matched-window entropy $U = D(1-(1-d/D)^k)$;
  - a store-and-forward routing lower bound of $D(\lfloor\log_3 D\rfloor-1)$ bit-hops on
    graphs of maximum degree four;
  - witness parity in $\mathbb{F}_2$ tensor contractions: 2764 of the 3360 width-two
    implementations of equality have a rejected input with at least two witnesses;
  - a pinning lemma;
  - port-weighted entropy bounds, including the universal form cap
    $\frac{c}{\sqrt2}N\sqrt{\log_2 N}$.

Every result is proved in the paper from first principles and from classical results
that it cites. The one exception is the bound $H_2 \le 268b + 100f$, which is quoted from
the earlier monograph and used only for the range-two and range-three corollaries. Every
range-one statement is self-contained.

## Files

| File | Contents |
|---|---|
| `paper.tex` | LaTeX source of the paper |
| `paper.pdf` | compiled paper |
| `verify.py` | exact, standalone verification script |
| `README.md` | this file |

## Building the paper

```
tectonic -X compile paper.tex
```

## Running the verification

```
python3 -B -W error verify.py
```

The script uses only the Python standard library and computes only with `int`, `bool`
and `fractions.Fraction`. It first audits its own source: it must contain no division
operator, no power operator, no floating-point literal, and no call to `float`, `round`
or `pow`. It then runs 1,200,153 exact checks in about 12 seconds and exits with status
0. Section 15 of the paper lists what each section of the script checks.

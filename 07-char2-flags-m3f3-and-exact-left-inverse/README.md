# Characteristic-2 Weighted Flag Spectral Gaps on M<sub>3</sub>(F<sub>3</sub>), Exact Minimum Binary Left-Inverse Weight W<sub>min</sub>(B<sub>3</sub> mod 2) = 21, and Pool-Adjacent-Violators Rigidity

Gajesh Naik, December 2026

## Files

| File | Contents |
|---|---|
| `paper.tex` | The paper (self-contained LaTeX, inline bibliography) |
| `verify.py` | Exact verifier: Python 3 standard library only, zero floating-point arithmetic |
| `README.md` | This file |

## Setting

A *placement* assigns to every matrix x in M<sub>3</sub>(F<sub>q</sub>) a real-weighted flag X<sub>x</sub> in a fixed vector space over a field K. Distances are measured in the Euclidean building. M<sub>j</sub> is the mean squared distance over pairs with rank(x − y) = j. The quadrangle inequality gives M<sub>3</sub> ≤ 3M<sub>1</sub>. Equality is what an isometric copy of the metric √rank would require.

## Main results

- **Spectrum.** For every prime power q ≥ 3, the Gram matrix B<sub>q</sub><sup>T</sup>B<sub>q</sub> of the frame/rank-one-idempotent incidence matrix has exactly six eigenvalues: q(√q ∓ 1)²/2, q(q−1)/2, (q²+q+2)/2, q(q+3)/2 and 3q(q+1)/2. For q = 2 it has five. So B<sub>q</sub> has full column rank over Q for every q.
- **Frame rigidity.** Suppose B<sub>q</sub> has full column rank over the prime field of K. Then every nonconstant placement satisfies M<sub>3</sub> < 3M<sub>1</sub>, for any dimension, any number of levels and any cross-level weights. Consequences:
  - this holds for all q in characteristic 0;
  - for q ∈ {2, 3, 4} it holds if and only if char K ∤ q; for q = 4 this covers every characteristic ≠ 2;
  - it holds for every characteristic-2 placement of M<sub>3</sub>(F<sub>3</sub>).
- **Exact minimum weight W<sub>min</sub>(B<sub>3</sub> mod 2) = 21.** The paper gives:
  - an explicit binary left inverse built from 21 frames;
  - a parity lemma and the orbit decomposition under the stabilizer, |Stab(P<sub>0</sub>)| = 96;
  - an analytic bound W ≥ 15 from the five frames through P<sub>0</sub>;
  - an exhaustive branch-and-bound proof. The rooted search has 114,191,948 nodes, and it is confirmed by a 612,755,437-node search without symmetry reduction.

  The hull of the column code in F<sub>2</sub><sup>234</sup> has dimension 1. The hull of the row code is 0.
- **Quantitative gaps (characteristic 2).**
  - For weights in {0, ½, 1}: 3M<sub>1</sub> − M<sub>3</sub> ≥ q<sub>1/2</sub>M<sub>1</sub> with q<sub>1/2</sub> > 6.74·10<sup>−15</sup>.
  - For weights in {0, a, 1}: e<sub>3</sub> > 2.61·10<sup>−44</sup> uniformly in a, by an explicit four-branch split.
  - For k equally spaced levels: e<sub>k</sub> > 1/(10<sup>11</sup>(2k−1)(k−1)<sup>16</sup>) = Ω(k<sup>−17</sup>). This stays Ω(k<sup>−17</sup>), with the constant divided by 64, when the elimination schedule uses s(k)+1 rounds.
- **One-step ceiling.** For characteristic-2 subspace placements and q odd: 16M<sub>1</sub> − 4M<sub>2</sub> − 3M<sub>3</sub> ≥ 0, hence 7M<sub>3</sub> ≤ 20M<sub>1</sub>.
- **Frame characters and carries.** On a window [−M, M], the characteristic-2 maps that vanish on zero-sum triples form a one-dimensional space spanned by parity. The paper also gives exact carry-defect counts for C(n,2) mod 2.
- **Hermitian unital model.** The unital U(2) ≅ AG(2,3) in PG(2,4) gives a model of PG(2,3) with 48 of 52 incidences. Every injective characteristic-2 model with b broken and f false incidences satisfies 270b + 6f ≥ 702. The model yields the rational test value 324112/349167 and a 236-site chart with ratio 702/253 < 20/7.
- **Pool-adjacent-violators one-step rigidity.** In this model:
  - none of the 130 two-step refinements has strictly decreasing gains;
  - across all 2,730 (site, complete flag) pairs of F<sub>4</sub><sup>3</sup>, no site beats its best one-step flag;
  - every projection is certified by KKT conditions.
- **Tensor powers over F<sub>3</sub>.**
  - Multi-level placements with M<sub>3</sub> = 3M<sub>1</sub>.
  - A non-Fano F<sub>7</sub><sup>−</sup> minor of the Veronese matroid in Sym²(F<sub>3</sub><sup>3</sup>).
  - Violations of the characteristic-2 inclusion S<sub>3</sub> ⊆ S<sub>1</sub> + S<sub>2</sub> on 15/81 ≈ 18.52% and 88/729 ≈ 12.07% of the ambient dimension.
- **Three barriers for atomless extensions.**
  - A Steinhaus-type theorem: measurable frame characters are constant.
  - Oblique sums in characteristic 0.
  - Quotient washout. A Brownian-bridge kernel identity is recorded alongside.

Every theorem is proved in full in `paper.tex`. Every finite computation is re-checked by `verify.py`.

## Build the paper

```sh
tectonic -X compile paper.tex
```

## Run the verifier

```sh
python3 -B -W error verify.py
```

The default run performs 157 exact checks in about 10 seconds and exits with status 0. Before anything else, the script checks its own syntax tree: no float literals, no `float()`/`complex()` calls, no true division and no floating-point imports. All arithmetic uses integers, `fractions.Fraction` and finite fields.

Optional exhaustive searches for the lower bound W<sub>min</sub> ≥ 21:

```sh
python3 -B -W error verify.py --deep     # rooted searches W <= 17 and W <= 19 (11,187,711 and 114,191,948 nodes), about 11 minutes
python3 -B -W error verify.py --deeper   # additionally the 612,755,437-node search without symmetry reduction, about 1 hour
```

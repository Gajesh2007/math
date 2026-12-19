# Nonlinear Parity-Cancelling Wire Networks on K<sub>4,4</sub>, Coupled Plücker Word-Space Lower Bounds, Ternary Cut-Slack Gaps, and Quadratic Syzygy Barriers

**Gajesh Naik** · December 2026

Folder: `18-nonlinear-parity-wire-networks-k44-plucker-bounds-and-syzygy-barriers/`

## Setting

Binary tensor networks live on the eight sites of K<sub>4,4</sub>, with parts {a,b,e,f} and {c,d,g,h}. They implement *d = 2B* equality bits on each of the 28 pairs of sites, using bonds only on the 16 cross pairs. The cost of a network is its total bond supply *S*. Three reference values:

- shortest-path routing: **80B**;
- averaged cut bound: **64B**;
- metric (CAT(0)) price: **P<sub>B</sub> = (32 + 24√2)B ≈ 65.94B**.

## Main results

| Result | Statement |
|---|---|
| Nonlinear parity cancellation (Thm 4.1) | At B = 6: a single network with **S = 478 < 480**, and a two-term identity whose terms both have **S = 473 < 480**. The Plücker split ranks are r(1), r(4), r(6), r(8), r(11) = 1, 30, 256, 2062, 44528 (Thm 3.4). |
| Affine price (Thm 5.2, Cor 5.5) | Every affine network has S ≥ 80B. Every sum of two affine networks has a term with S ≥ 80B − 4, which is 476 at B = 6. |
| Sequential copying selector (Prop 6.3, Thm 6.4) | The cheapest copying plan costs **C = 6 − 2√2 < 7**. Thm 6.4 is a *conditional sufficiency* theorem: it gives explicit caps on the terms of 2-, 4- and 8-term identities that would refute the tree-charged wire inequality. |
| Uniqueness of K<sub>4,4</sub> (Thm 7.1) | K<sub>4,4</sub> is the unique degree-4 supply pattern on 8 sites minimising the CAT(0) first-moment ratio. The minimum is c<sub>*</sub> = (1 + 3√2/4)/2. |
| Tight cuts (Thm 8.1, 8.2) | A single network with a tight cut has **S ≥ 68B**. At B = 3 there are exactly 7 strictly slack profiles with S ≤ 197: one at 196 and six at 197. |
| One term (Thm 8.8) | Every single network has **S ≥ 64B + 4**, for every B ≥ 1 and arbitrary unequal widths. The proof uses a partial transpose over F<sub>2</sub> and needs no positivity. |
| Two terms (Thm 9.1) | **max(S<sub>1</sub>, S<sub>2</sub>) ≥ 64B** for every B ≥ 1. |
| Coupled Plücker exclusion (Thm 10.4) | For every width d ≥ 2, every coupled Plücker word-space decomposition has **max(S<sub>1</sub>, S<sub>2</sub>) ≥ 32d + 1**. This excludes (64,61) at d = 2 and (128,128) at d = 4, but *only inside the word-space model* (Remark 10.5). |
| One-colour filters (Prop 10.19, Thm 10.20) | There are 64 strict filters, forming 6 S<sub>4</sub>-orbits; the paper prints rank tables for the 6 representatives. Every uniform network for a filtered target has **52 singular side maps**. |
| Ternary cut ratio (Thm 11.3) | On M<sub>3</sub>(F<sub>3</sub>), cut tests at the 351 fibre cuts give pr(D) ≤ **(9√3/13)** pr(S). The constant is sharp, and no single network attains equality. Also included: width-48 impossibility, forced slack 312 / 234, and widths 49–57 and 33. |
| 26 projections (Thm 11.5) | Arrays that pass every cut test with slack ≥ 1, while the demand exceeds the supply in price by **2868√3 − 924√2 − 3657 ∈ (3, 4)**. |
| Universal cubic form (Thm 12.2, Cor 12.3) | Every F<sub>2</sub> network rewrites using only copies of **L<sub>1</sub>L<sub>2</sub>L<sub>3</sub> + L<sub>4</sub>L<sub>5</sub>L<sub>6</sub>**. A bond of width W becomes one of width m(W) ≤ W + 2⌈log<sub>2</sub>(W+1)⌉ + 3. |
| Cancelling quadratic syzygy barrier (Thm 13.4) | The padding A<sub>i</sub> = a<sub>i</sub>(b<sub>i</sub>+b<sub>i+1</sub>), B<sub>i</sub> = b<sub>i</sub>(a<sub>i</sub>+a<sub>i−1</sub>) satisfies Σ(A<sub>i</sub>+B<sub>i</sub>) ≡ 0, so the padded circuit computes the same function. On the products with pairwise distinct nonzero quadratic parts, the expected prediction errors, conditional entropy and number of products equal to 1 are each **≥ Mw/10<sup>4</sup>**, and Ω(Dw) when E m² = O(M²). When F is sensitive to the padded coordinate (e.g. equality testing), every certificate must request each of these products, so syzygy-blind gatewise accounting pays Ω(Mw) two-pin requests. Hypotheses: a paired restriction with M ≥ 160 D<sup>4/5</sup>, mean mask degree ≤ M/40, and advice entropy ≤ M/2. |

## Scope

- No single network with S < P<sub>B</sub> is constructed or excluded.
- The 32d + 1 bound holds only for coupled Plücker word-space decompositions.
- The selector theorem is conditional.
- The ternary theorems bound what cut tests certify; no network is constructed.
- The quadratic barrier is unconditional (any function, any circuit, no complexity assumption), but one linear identity removes the padding. It is a barrier against syzygy-blind, size-minimality-blind accounting, **not a circuit lower bound**. It needs D ≥ 2<sup>296</sup> and 2<sup>74</sup> ≤ w ≤ D<sup>1/4</sup>.

## Files

- `paper.tex`, `paper.pdf`: the monograph. Every proof is complete in the text.
- `verify.py`: an exact verifier using the Python 3 standard library only. It works in integers, rationals and finite fields, and audits its own syntax tree for floating-point operations before running.

## Build and verify

```sh
tectonic -X compile paper.tex
python3 -B -W error verify.py     # about 10 s; prints ALL CHECKS PASSED
```

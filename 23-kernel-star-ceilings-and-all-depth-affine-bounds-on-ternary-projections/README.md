# Parity Obstructions and Duality Ceilings for Kernel-Star Fano Designs on M₃(𝔽₃), and All-Architecture Affine and Merged-Gadget Lower Bounds on 26 Ternary Projections

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph |
| `verify.py` | exact verification of every finite computation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with no warnings
python3 -B -W error verify.py                       # about 4 seconds
```

`verify.py` prints a section-by-section report. It ends with `checks run: 1230451, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is float-free. It uses only `int`, `bool`, `fractions.Fraction` and exact elements of ℚ(√2), stored as pairs of fractions. The sign of `a + b√2 + c√3` is decided exactly by comparing squares. The finite fields 𝔽₃, 𝔽₄, 𝔽₈, 𝔽₁₆ and 𝔽₆₄ are realized on small integers.

Section `[0]` audits the script's own source text and syntax tree. It rejects:
- floating-point and complex literals;
- the `/`, `//` and `**` operators;
- the names `float`, `complex`, `round`, `pow`, `eval`, `exec`, `compile` and `__import__`;
- imports outside `ast`, `sys`, `fractions`, `itertools` and `collections`;
- the slash, double-star and backslash characters anywhere in the source.

## Results

### Part I — kernel-star transfers on M₃(𝔽₃)

Setting: placements of range one, i.e. subobjects `U_x` indexed by `x ∈ M₃(𝔽₃)` in an 𝔽₂-linear abelian category with additive dimension. The invariants are `f = 2M₁ − M₂`, `b = M₁ + M₂ − M₃` and the constant `Λ₁^add = sup M₃/M₁`. The paper re-proves from first principles the characteristic-two inequality N2, the kernel-star design and the range-one bound `M₁ ≤ 11f + 3b`, which gives `Λ₁^add ≤ 32/11`.

- **Theorem 1 (parity obstruction).** No full design on PG(2,3) has two exact face pairs at all 13 points. The line labels would induce a collineation, hence symmetric labels, whose signs would have to be `+1` on exactly two lines of every pencil; but `13·2 = 26 ≢ 0 (mod 4)`. An exhaustive search (1201 nodes) confirms this.
- **Proposition 2.** Nine points is the maximum, with explicit labels and a branch-and-bound search (18601 nodes). Hence every face cover of a full design has at least 30 faces.
- **Propositions 3, 4, Lemma 7.** These give the exact cost formula of transferred inequalities and show that mediant packing never lowers the face cost. Every parallelogram bound equals `κ_{r₁} + κ_{r₂} − κ₀`, so the body bound `κ₃ − b/2 = ε + f/2` carries no `b`.
- **Proposition 5, Theorem 6.** Every frame inequality on the 14 objects of N2 has `E ≤ C_b ≤ C_f`. It also has `C_f ≥ (19/2)E`, certified by ten explicit configurations over 𝔽₂³ and 𝔽₄³. Hence no such inequality proves `Λ₁^add < 55/19`.
- **Two refuted candidates.** A candidate with `C_f = 9` fails on an explicit 𝔽₂⁶ configuration. A candidate with `C_f = 19/2` and `C_b = 7/2`, which would attain the ceiling, fails on the configuration Ω, where all 14 objects are one plane of 𝔽₂³. Neither is claimed as a theorem.
- **Proposition 10.** At range two, the extremal point of value `12880/4297` has `f = 0`, and its cuts satisfy `M₁ = 3b`. Only a body weight `c_b < 3` could act there.

### Part II — lower bounds on the 26 ternary projections

Setting: binary tensor networks with supply on pairs of the 26 projections of 𝔽₃³ attached to a fixed bilinear form. The price of a pair is `√rank` of the difference of the two projections. Supply is restricted to the admissible graph Γ (153 pairs), and the demand is `D′` (3102 bits on 172 pairs).

| quantity | exact value | ≈ |
|---|---|---|
| optimum of cut arguments, all networks (**Theorem C**) | 3648 + 1158√2 | 5285.66 |
| pr(S′) | 3657 + 1158√2 | 5294.66 |
| pr(D′) | 2868√3 + 234√2 | 5298.45 |
| gadget networks, hand-checkable (**Corollary D′**) | (8076 + 13989√2)/5 | 5571.89 |
| affine networks, two-level placement (**Theorem A**) | 6204 | 6204.00 |
| gadget networks (**Theorem D**) | 3426 + (36445/18)√2 | 6289.39 |
| ceiling of two-level + cut certificates | 5046 + 1158√2 | 6683.66 |
| affine networks, every architecture (**Theorem B**) | 3762 + 2442√2 | 7215.51 |
| gadget network of earlier work | 3586 + 2668√2 | 7359.12 |
| shortest-path routing SP(D′) | 3336 + 2868√2 | 7391.96 |

- **Symmetry.** The group 𝓗 (order 108) and the correlation `U ↦ U^⊥` generate `G₂₁₆` (order 216). It has 8 orbits on Γ and 6 on the demand pairs.
- **Theorem C.** This is the exact optimum of single-cut (flattening-rank) arguments. The primal is `θ⁺`, and the dual consists of eight θ-tight cuts averaged over `G₂₁₆`, with weights in ℚ(√2).
- **Theorems A and B, Proposition B′.** These follow from an affine lifting theorem.
  - Theorem A uses a binary two-level placement over 𝔽₆₄.
  - Theorem B combines it with `G₂₁₆`-averages of two configurations over 𝔽₄³ and 𝔽₄⁴.
  - Proposition B′ shows the certificate is optimal within its family.
  - The minimum price of admissible affine networks is thus determined to within `426(√2 − 1) ≈ 176.45` (Corollary 11.5). It is not determined exactly.
- **Proposition 12.1, Lemmas 12.2–12.3, Theorem D.**
  - Shared `k`-bit selectors cost `k·pr(τ) ≥ 3k` and never beat separate selectors (Steiner monotonicity).
  - `K`-way splits of the Plücker words satisfy `Σ r_j ≥ Σ(n) = Σ_j C(n,j) 2^{min(j,n−j)}`.
  - Hence every gadget network costs more than pr(D′).

Open: whether a general (nonlinear) admissible network can cost less than pr(D′), and the exact minimum price of admissible affine networks.

## Map of the verification script

| tag | checks |
|---|---|
| `[0]` | self-audit of the source |
| `[I.1]` | PG(2,3), rank shells, Fano law, N2 |
| `[I.2]` | Theorem 1: the lemmas, the parity step, the exhaustive search |
| `[I.3]` | Proposition 2: nine-point labels, branch and bound |
| `[I.4]` | the kernel-star design: kernels, incidences, 13 faces, witnesses |
| `[I.5]` | the range-one bound, cost formula, packing, frame form of N2, sensitivity table with primal and dual certificates |
| `[I.6]` | parallelogram lemmas, the value identity, 117 body decompositions |
| `[I.7]` | Theorem 6: the ten configurations; Proposition 5; the refuted candidates |
| `[I.8]` | Proposition 10 |
| `[II.1]` | the instance: ranks, θ, S′, D′, prices |
| `[II.2]` | 𝓗, the correlation π, `G₂₁₆`, orbit tables |
| `[II.3]` | shortest paths, the census of 306 rectangles |
| `[II.4]` | orbit scan of all `2²⁵ − 1` cuts, 431 tight cuts, θ′, Theorem C |
| `[II.5]` | two-level realization lemma, Theorem A |
| `[II.6]` | configurations C and E, placements, Theorem B, Proposition B′ |
| `[II.7]` | Plücker words, block formula, K-way rank sums, selectors, Theorem D, Corollary D′ |
| `[II.8]` | the price ladder |

## Provenance

This work was carried out with substantial assistance from AI models.
- **Claude Opus 5.5** discovered, proved and verified (with exact, float-free arithmetic) the main results of both parts, and wrote the verification script.
- **GPT-6.3-Astra** contributed the upstream framework, all re-proved in the paper:
  - placements in 𝔽₂-linear abelian categories with additive dimension;
  - the quadrangle identity;
  - the construction of the twenty-six ternary projections;
  - the Plücker rank formula.
- **Gemini 4 Neon** contributed problem formulation and independent cross-verification.

Every result is proved in the paper from first principles. Only classical published mathematics is cited. The author takes full responsibility for the content.

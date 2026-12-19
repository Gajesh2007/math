# Exact Regrading Linear Programs and Fano Laws on M₃(𝔽₃), Nonlinear Plücker Packing on 26 Ternary Projections, and Non-Convolution Indirect Addressing

*Gajesh Naik, December 2026*

Folder: `21-exact-regrading-lps-fano-laws-and-nonconvolution-indirect-addressing/`

This is a self-contained monograph with three groups of unconditional results. Every theorem is proved in the text. Every finite computation used in a proof (enumerations, exact ranks over finite fields, exact rational optima, signs of elements of ℤ[√2, √3]) is reproduced by `verify.py`, which uses no floating-point arithmetic.

| File | Contents |
|------|----------|
| `paper.tex` | LaTeX source. Standard packages only, with an inline bibliography. |
| `paper.pdf` | Compiled paper (42 pages). |
| `verify.py` | Standalone exact verifier. Uses only the Python standard library. |
| `README.md` | This file. |

## Building and verifying

```sh
tectonic -X compile paper.tex      # compiles with no warnings
python3 -B -W error verify.py      # about 8 s; prints "ALL CHECKS PASSED", exit status 0
```

The verifier performs 2,551,139 checks. Its arithmetic is restricted to:

- `int`, `bool` and `fractions.Fraction`;
- exact elements a + b√2 of ℚ(√2), stored as pairs of rationals. The signs of a + b√2 + c√3 are decided by comparing squares of rationals.

Before running any check, it audits its own syntax tree. The run fails if the tree contains a float literal, a `/` or `**` operator, or an import outside a fixed list. Checks are grouped by the tags `[0]`, `[I.1]`–`[I.7]`, `[II.1]`–`[II.7]`, `[P]`, `[B]`, `[S]`, `[S2]`, `[SW]`, `[W]`, `[L]`, `[M]`, `[A]`, `[F]`, `[C]`, `[E]`. The paper cites these tags in its proofs as `[V: …]`, and Appendix A explains each one.

## Main results and where they are proved

### Part I — Regrading linear programs on M₃(𝔽₃)

| Result | Paper |
|--------|-------|
| Exact value of LP_m(268, 100) over **all** integer regradings: 3 − 1/(134m²) for every m ≥ 1. Proved with explicit primal histograms and the dual multipliers m², m², 168m² − 1. No Cauchy relaxation is imposed on (i − j)². | Theorem 1 = Corollary 3.5 |
| General exact value 3 − 2/(m² max(κ_b, κ_f + m⁻²)) for κ_b, κ_f ≥ 1 | Theorem 3.4 |
| H₂-shape no-go: if 8κ_b + 2κ_f ≥ 22, then val LP_m(κ) ≥ 3 − 10/(11m² + 1), with values 13/6, 25/9, 29/10, 521/177 at m = 1, 2, 3, 4. Attained. Holds under the sign condition stated below. | Theorem 2 = Theorem 3.8 |
| The sign condition is necessary: κ = (13/4, −2) has value 1333/481 < 25/9 at m = 2 | Proposition 3.9 |
| H₃-shaped inputs: exact value 3 − 3/(m²κ₃ + 1), e.g. 52/19 at m = 2, κ₃ = 13/5. At range one the input forces the ratio M₃/M₁ ≤ 3κ₃/(κ₃ + 1). | Proposition 3.10 |
| Characteristic-two Fano lattice law, and its failure on a frame of PG(2, 3) | Lemma 4.1 |
| Exterior-power flag identity d²(∧ʲ) = C(N−2, j−1) Σ w_e² + C(N−2, j−2)(Σ w_e)², and the bound max(M₃/M₁, 13/9) | Proposition 5.1 |
| Pure exterior powers: ratio ≤ (13/12)/(1 − 2⁻ʲ) | Proposition 5.2 |
| Exact rational Dinkelbach table for 18 coset subspaces (maximum 13/6) | Proposition 5.3, Table 1 |
| Monoid permutation-module ratios 435321/242357, 102753/59545, 205533/130249 | Proposition 5.4 |

### Part II — Plücker packing on the 26 ternary projections

| Result | Paper |
|--------|-------|
| Rank formula r(n) = Σ_S 2^(n−\|S\|) dim(g_S A_S), and r(15) = 3,572,224 = 2⁹·6977 | Theorem 6.9 |
| Factorisation, merged gadgets, general affine lifting theorem | Proposition 6.10, Lemma 6.11, Theorem 6.13 |
| The instance: θ, S′, D′, the group of order 108, and 431 tight cuts | Proposition 7.2 |
| Exact shortest-path price SP(D′) = 3336 + 2868√2 | Lemma 7.3 |
| Certificate ceilings 6204 (two-level) and 5046 + 1158√2 (two-level plus cuts) | Lemma 7.4 |
| 306 rectangles in 9 orbits | Proposition 8.1 |
| Isolated rectangles save nothing | Lemma 8.2 |
| A 2¹⁴⁶⁴-term unmerged expansion in which every term costs ≤ 408 + 2868√2 < pr(S′) < pr(D′) | Proposition 8.3 |
| **One admissible nonlinear network: 50 gadgets, n = 15, w = 22, price 3586 + 2668√2. Beats SP(D′) by 200√2 − 250 > 32.84.** | Theorem 3 = Theorem 9.1 |

### Part III — Indirect addressing and permutation equality

| Result | Paper |
|--------|-------|
| Exact sort-and-scan B₂ gate counts G(d), G_II(d). These give O(N log² N) with Batcher's network (e.g. G(3) = 572, G(6) = 9392) and O(N log N) with the Ajtai–Komlós–Szemerédi network. | Theorem 11.1 |
| Switching lower bound kb(d − β − 1) = (1/4 − o(1)) N log₂ N for BL_d, with a matching O(N log N) switching upper bound | Theorem 11.2, Proposition 11.3 |
| Span theorem dim span{S_A} = k(D − 1) + 1. Consequence: total product length ≥ N²/(16 log₂ N) for reductions with A-independent linear data encodings, versus length kmb for cyclic bank shifts. | Theorem 11.5, Corollary 11.6, Proposition 11.7 |
| Single-letter control information is not cut-additive | Theorem 12.1 |
| Center cap for metric prices; Kraft-center relaxation O(N √log N) | Theorems 12.3, 12.5 |
| Universal bounded-degree cut barrier (two-sided, one-sided and multiparty) | Theorem 12.9 |
| Distributed addresses: independent addresses force ⌈log₂ D⌉ bits at every site. For permutations, the complement protocol serves every cut with ≤ 2 min(\|P\|, \|Pᶜ\|) + 1 bits and sends no address bit. | Theorem 12.11 |

## Scope and precise statements

Several results are proved in a narrower form than a one-line summary suggests. The paper states the exact form, summarised here (see also §1.4 of the paper):

1. **The Part I programmes are studied as linear programmes.** The paper does not prove that b ≥ 0, f ≥ 0, H₂ ≤ κ_b b + κ_f f or H₃ ≤ κ₃Δ hold for actual placements. It proves no upper bound on M₃/M₁ for placements.
2. **The H₂ no-go needs a sign condition.** It holds when m = 1, or κ_f ≥ 11/5 − 4/(5m²), or κ_b + 2κ_f ≥ 2(m + 1)/m². The last condition holds whenever κ_f ≥ −5/7, and in particular for all nonnegative κ. Admissibility alone is not enough: the counterexample is Proposition 3.9.
3. **The H₃ formula is proved for 1 ≤ κ₃ ≤ 234.** This range includes κ₃ = 13/5, the smallest value compatible with the data point.
4. **On the 26 projections, 6204 and 5046 + 1158√2 are ceilings, not lower bounds.** They bound what two-level and two-level-plus-cut certificates can prove for admissible affine networks. The paper does not determine the minimum price of affine networks (open problem 3).
5. **The worked gadget of §9.1 is base gadget G11 of Appendix B.** The network uses its image under the group element (2, 2, 1, 2, 2), together with the other 49 placed gadgets.
6. **No superlinear circuit lower bound in the full binary basis is claimed.** Theorem 11.2 concerns switching circuits. Corollary 11.6 concerns one reduction pattern (a single layer of A-dependent products). §12 states barriers for classes of arguments.
7. **The cut barrier uses classical explicit expanders** (Margulis; Gabber–Galil) through the easy direction of the discrete Cheeger inequality. Their spectral bound is cited, not re-derived, and the absolute constants are not made explicit.
8. **The center-cap and Kraft-center results are stated for explicitly defined price models** (Definitions 12.2 and 12.4) and proved directly.

## Provenance

The paper acknowledges these contributions in its *Acknowledgments and Provenance* section:

- **Claude Opus 5.5:** discovery, proofs and zero-float verification of:
  - the exact all-regrading LPs, the H₂-shape no-go and the H₃ window;
  - the exterior-power and monoid placement theorems;
  - the n = 15, rank-3,572,224, 50-gadget nonlinear network;
  - the sort-and-scan B₂ circuits;
  - the N²/(16 log₂ N) operator-span theorem;
  - the universal cut barrier and the permutation complement protocol.
- **GPT-6.3-Astra:** the upstream regrading/quadrangle framework on M₃(𝔽₃), the 26-projection ternary construction, and the Plücker rank formula.
- **Gemini 4 Neon:** problem formulation and cross-verification.

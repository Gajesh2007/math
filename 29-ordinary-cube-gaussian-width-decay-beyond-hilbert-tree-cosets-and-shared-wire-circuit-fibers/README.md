# Ordinary-Cube Gaussian-Width Decay, Beyond-Hilbert-Tree Coset Exclusions, and Shared-Wire Circuit Fibers

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (38 pages) |
| `verify.py` | exact verification of every finite computation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (38 pages)
python3 -B -W error verify.py                       # about 2 seconds (1.71s measured)
```

`verify.py` prints a section-by-section report. It ends with `checks run: 21230, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is float-free (`2,917` lines). It uses only `int`, `bool`, `fractions.Fraction`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₅, and 𝔽₆₄). All algebraic certificates, exact rational matrix inverses, interval enclosures, finite-group constructions, symbolic entropy decompositions, and finite circuit/code exhaustions use integer and rational arithmetic exclusively.

Section `[0]` audits the script's own source text and syntax tree (`40,908` AST nodes, `54` unique top-level names). It rejects:
- floating-point and complex literals;
- the `/`, `//`, `**`, and `@` operators;
- the names and attributes `float`, `complex`, `round`, `pow`, `eval`, `exec`, `compile`, and `__import__`;
- imports outside `ast`, `sys`, `fractions` (`Fraction`), `itertools` (`combinations`, `permutations`, `product`), and `collections` (`Counter`, `defaultdict`, `deque`);
- the slash, double-star, and backslash characters anywhere in the source;
- duplicate top-level definitions.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed; every circuit-level or homogeneous-admissibility consequence is stated with its exact directional hypotheses. Parts I–IV extend the binary tensor-wire, CAT(0) metric-geometric, ternary middle-level, and Boolean circuit-structural program of Naik (2026), Papers 15–28.

### Part I — ordinary-cube Gaussian-width decay and vanishing matrix scale

- **Proposition 2.1, Lemma 2.2, and Theorem 2.3 (selector axioms and barycenter linearization).** On complete scale-1 ordinary binary-wire spaces, the selector price `F(A)` satisfies submodularity `F(A ∪ B) + F(A ∩ B) ≤ F(A) + F(B)`, the half-perimeter triangle bound, and geodesic joint convexity. Lebesgue a.e. Hilbert-space linearization of the simplex barycenter map `B(p)` together with triangle-support Hahn–Banach density proves `C(K) = W(K) = √(2π) E max_{y ∈ K} G · y ≤ 1`.
- **Theorems 3.1–3.3 (Ordinary Cube Decay `(C)` / `(C+)`, Euclidean boxes, and vanishing common matrix scale).** The nuclear-norm bound `‖A‖_* ≤ 1/2` and rank-`L` sphere-net Bernoulli KL-coupling Hilbert–Schmidt bound `‖PA‖_HS² ≤ 64 Z² √(L M_x)/n` prove that every scale-1 ordinary table on `{0,1}ⁿ` with `d(u,v) ≤ Z √(|u △ v|/n)` obeys `(E d(U,V)²)¹ᐟ² ≤ 4Z√δ + 1000 Z(L/(nδ))¹ᐟ⁴ + 1000/√(Lδ)` (plus the Hölder form for `(|u △ v|/n)^γ`). Consequently, every scale-1 ordinary Euclidean box `[0, s₁] × ⋯ × [0, sₙ]` satisfies `∑_{i=1}ⁿ s_i ≤ 1`, and the common ordinary admissible scale `θ` of normalized `√(rk(X−Y)/s)` across `M_s(𝔽₃)` is strictly `θ = 0`. Also proved: stable filling and the pole-paid formula floor.

### Part II — middle-level rate vanishing, Gaussian selectors, and `𝔽₃⁵`

- **Lemma 4.1 and Theorem 4.2 (unconditional rate vanishing on `M_s(𝔽₃)` and ternary middle levels).** Rapidly mixing simultaneous `GL_d(𝔽₃)` and matrix motions (contracting mean-zero pair orbits by `2^{−t}` while moving vertices by `≤ 7√t b`) combined with geodesic cube smoothing prove `h_{D₀}(a√D₀) ≤ min(1, 2^{78} a^{−5} D₀^{−1/2})` (`0 < a ≤ 1`) and `h_{D₀}(x) ≤ 2^{194 + 28√(log₂ D₀)} / x` for all `x > 0` on both `L_k ∪ L_{k+1}(𝔽₃^d)` (`d = 2k+1 ≥ 7`) and `M_s(𝔽₃)`.
- **Theorem 4.3 (CAT(0) relaxation, sharp endpoint, and improved clique rank).** Near the endpoint, `T_d = √d + O(1)` and `f_d((1−ε)√d) = O(ε/√d + 1/d)`, and exact four-site cubic/minor analysis improves the regularized zero-supply equality-clique rank constant to `λ ≤ λ₄ < 770,462 / 10⁶`.
- **Theorems 5.1–5.3 (common Gaussian selector `M/40`, flag-product optimization, and shifted `2/3`-power barrier).** A common auxiliary-cube Gaussian selector gives `J ≤ ((1/2)√(π ln 3) + o(1)) d^{3/2} < d^{3/2}`, conditional rate floor `f_d(x) > (1 − x/√(d+1))/d`, and dimension-free sufficient batch rate `M/40` at original widths (`M/42` up to `12/5`) via 11-dimensional random flag pullbacks. Paired with exact 9D/10D flag-product thresholds (including the 10D `1/407` selector, limiting ternary nullity `μ ∈ (4597407, 4597408) × 10^{−7}`, and `PG(2,3)` 52-flag walk), the path-plus-rank ceiling (`f_d/P_d < 0.7186, 0.7093, 0.7552` at `d = 7, 9, 11`), and the shifted `2/3`-power two-wire barrier (`P = h^{2/3}`).
- **Theorems 6.1–6.2 (exact separation in `𝔽₃⁵`).** Contrasts the `2,420`-site middle-levels instance `L₂ ∪ L₃(𝔽₃⁵)` (`M = 882,090`, sufficient threshold `14,763n`, 9-class polarity enclosure `σ ∈ (38139262656, 38139262657) × 10^{−13}`) with the `242`-site point–hyperplane instance, where exact bipartition flattening and matching routing determine `log₂ K_min = 121 max(0, 81n − 40h)` (`K = 1` at `n = 1, h = 89`).

### Part III — harmonic-box CAT(0) placements and exclusions beyond Hilbert trees

- **Theorems 7.1–7.2 (asymmetric Shannon unattainability and midpoint theorems).** The asymmetric 6-variable Shannon midpoint ratio `(1+√2)/√6` is strictly unattainable by any finite joint law on the entire supporting face `r₀ = 4u + v + 3m` (`u > 0, η_z ≥ 0`), yet passes all `101` reduced elemental inequalities, all `314,071` conditioned grouped Ingleton/Zhang–Yeung 1998 inequalities, and `23` full `4,096`-rank single-copy extensions. Also proved: sharp three-record linear matching bounds, the `1/31` central-edge conditional-copy bound, and a simultaneous `90`-order midpoint table satisfying `h ≤ p ≤ h + m/8`.
- **Theorems 8.1–8.2 (glued-half-plane CAT(0) placement and `G₆₄` transition).** Gives an explicit glued-convex-piece CAT(0) placement inside the symmetric-shore harmonic box on the zero midpoint face (6 two-level corners, extremal repair in `(1/512, 1/392)`) and the sharp `G₆₄` three-label radius transition and coset reduction.
- **Theorems 9.1–9.3 (`12`-, `15`-, and `64`-coset realizations and exclusions).** The `12`-coset lower corner embeds in trees plus `37` glued two-plane factors (fraction-free `37×37` inverse, margin `> 1/50,000`) while excluding trees/flags at `2^{−41}/2^{−43}`. A `15`-coset equal-entropy law (`m = 8, s = 2^{160}, |G| < 2^{468}`) excludes the closed sum of CI, trees of arbitrary-dimension Hilbert spaces glued at points, and arbitrary-field `2`-score flags at relative tolerance `2^{−160}` (with a 12-reading transverse angle obstruction ruling out girth-`≥ 2π` graph links). A `64`-coset law (`s = 25, G^{32}, 3,750` rectangles, tolerance `2^{−74}`) forces a factor of Hausdorff dimension `≥ 25`, alongside the positive cube-plus-one-ray CAT(0) theorem.

### Part IV — shared circuit fibers, patch congestion, and adaptive block edge-entropy

- **Theorems 10.1–10.3 (exact parity-block fibers, patch congestion, and large-girth immunity).** Establishes `H_∞(shared) = H(shared) = |J| = h_π` on trimmed equality circuits and the universal distance-`≥ 2` accepted-set parity-block theorem (`min h_π = log₂|C| − m + c`, attained by every minimum-size circuit for fixed `C`, with singleton fibers when `dist_Ham(C) ≥ 3`), plus sharp 8-lane sliding-involution interface bounds (`Ψ(c)`, `⌈u log₂ 3⌉`). Proves the acyclic `p`-input patch congestion bound `(p + 2^{R−2}/D) S ≥ R(n − E_π h_π)` alongside bounded-round local-replacement immunity on fixed matchings.
- **Theorems 11.1–11.3 (adaptive block edge-entropy, `3r+1` missing runs, and product-array cuts).** Proves the adaptive `m`-word block conditional edge-entropy bound `B ≥ (R/(32 H_{2m}))(U − (9b · 2^{4R}/D)n)` (plus `6D` mask and bijection obstructions), the exact `3r+1` cyclic missing-run rank and side-information formula for repeated-address sliding masks (`1,002` nonempty cases), two-to-one cycle recoding rigidity (`56` exact separate recodings vs. joint two-stage reversible forcing), and sharp rectangular product-array cut bounds `γ(a,k)` with `a = k = 2` quadratic-involution forcing `B_P(G',T) ≥ n²/(512L)` for all `L ≤ n/1024`.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 16,978 | AST and raw-text exact-rational self-audit (`40,908` nodes, `54` names) |
| `[I.1]` | 113 | Prop. 2.1, Thm. 3.3 (`D_j L_u + L_u D_j`, `𝔽₆₄` merge, boxes, filling, pole-paid) |
| `[II.1]` | 68 | Lem. 4.1, Thm. 4.2 (`81` updates, `GL₂(𝔽₃)` PSD, `2^{78}`, shell polys) |
| `[II.2]` | 71 | Thms. 4.2–5.2 (`9`D crossings/monotonicity, `52`-flag walk, lift `RL`, clip) |
| `[II.3]` | 43 | Thms. 5.1–5.2 (`M/40, M/42`, `10`D `1/407`, `μ`, transition series, `t ≤ 3`) |
| `[II.4]` | 123 | Thm. 4.3(c) (`T₇, T₆` cubic, mod `11/19` minors, `u, u₂, u₃ < 770,462/10⁶`) |
| `[II.5]` | 17 | Thm. 5.3 (`3` spreads, `1,512` lengths, rk-`7`, `T₃`–`T₅`, `2/3`-power, `c_*`) |
| `[II.6]` | 31 | Thms. 6.1–6.2 (`242`-site `40` offsets, `9`-class `σ ∈ (38139262656, 38139262657)·10^{−13}`) |
| `[III.1]` | 19 | Thm. 7.1 (`101` rows, `314,071` Ing./ZY98, `23×4,096` copies, `1/4560`) |
| `[III.2]` | 71 | Thms. 7.2–8.1 (`8` certs, `90` orders, `9` copy charges, `1/31`, `6` corners) |
| `[III.3]` | 18 | Thm. 9.1 (`36` indices, `2^{−41}/2^{−43}`, `37×37` inverse, margin `> 1/50,000`) |
| `[III.4]` | 33 | Thms. 8.2, 9.2 (`m ≥ 8`, `2^{−160}`, `12`-angle, `G₆₄` `24` octs., bags) |
| `[III.5]` | 9 | Thm. 9.3 (`64` cosets, `2^{−74}`, `𝔽₅`, `540+180` curvature ids, `256` chains) |
| `[IV.1]` | 2,592 | Thms. 10.1, 10.3 (`558` `2`-pair circuits, `123/24` conflicts, girth/`24` triples) |
| `[IV.2]` | 1,019 | Thm. 10.2 (`4`-bit codes, `40,320` bij., `4,352` defects, `Ψ(c)`, `⌈u log₂ 3⌉`) |
| `[IV.3]` | 25 | Thms. 11.1–11.3 (`4,608` trials, `1,002` `3r+1`, `56` recodings, `16`-bit inv.) |

Total: **21,230 checks, 0 failures** (`1.71s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **GPT-6.3-Astra**, **Gemini 4 Helium**, **Gemini 4 Neon**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed discoveries, proofs, reductions, and exact finite verification checks across the ordinary selector axioms, barycenter linearization, Gaussian-width cube decay, Euclidean box bounds, unconditional ternary rate vanishing, adjacent-layer endpoint sharpening, four-site clique rank bounds, common Gaussian selectors, flag-product optimization, shifted `2/3`-power barriers, five-dimensional separations, asymmetric Shannon unattainability, matching and `1/31` conditional-copy midpoint bounds, glued-half-plane CAT(0) placements, `G₆₄` radius transitions, `12`-, `15`-, and `64`-coset constructions and exclusions, cube-plus-one-ray negatively curved CAT(0) spaces, parity-block shared-wire characterizations, patch congestion, large-girth immunity, adaptive block edge-entropy, repeated-address sliding masks, two-to-one cycle recoding rigidity, and rectangular product-array cut bounds of Parts I–IV, building on earlier frameworks recalled from Naik (2026), Papers 15–28.
- **Gemini 4 Helium** synthesized this monograph and assembled the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15–28, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed. The author takes full responsibility for the content.

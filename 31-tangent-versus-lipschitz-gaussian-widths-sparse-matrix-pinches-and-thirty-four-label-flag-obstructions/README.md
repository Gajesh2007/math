# Tangent versus Lipschitz Gaussian Widths, Sparse Ternary Matrix Pinches, and Thirty-Four-Label Flag Obstructions

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (44 pages) |
| `verify.py` | exact verification of every finite computation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (44 pages)
python3 -B -W error verify.py                       # about 11 seconds (11.03s measured)
```

`verify.py` prints a section-by-section report. It ends with `checks run: 21788, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is float-free (`3,311` lines). It uses only `int`, `bool`, `fractions.Fraction`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₅, 𝔽₈, 𝔽₉, 𝔽₁₆, 𝔽₆₄, and 𝔽₈₁). All algebraic certificates, exact rational matrix inverses, interval enclosures, finite-group constructions, Grassmann spectra, Student trit functor exhaustions, and finite circuit/ladder transfers use integer and rational arithmetic exclusively.

Section `[0]` audits the script's own source text and syntax tree (`53,175` AST nodes, `51` unique top-level names). It rejects:
- floating-point and complex literals;
- the `/`, `//`, `**`, and `@` operators;
- the names and attributes `float`, `complex`, `round`, `pow`, `eval`, `exec`, `compile`, `__import__`, and `divmod`;
- imports outside `ast`, `sys`, `fractions` (`Fraction`), `itertools` (`combinations`, `permutations`, `product`), and `collections` (`Counter`, `defaultdict`, `deque`);
- the slash, double-star, and backslash characters anywhere in the source;
- duplicate top-level definitions.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed; every circuit-level or homogeneous-admissibility consequence is stated with its exact directional hypotheses. Parts I–III extend the binary tensor-wire, CAT(0) metric-geometric, ternary matrix and middle-level, and finite-field flag program of Naik (2026), Papers 18–30.

### Part I — tangent versus Lipschitz Gaussian widths, inertia laws, and sparse matrix pinches

- **Lemma 2.1 and Theorems 2.2–2.4 (public random quotients, rate-distortion, and the `W_L` vs. `W_T` bifurcation).** Establishes dyadic shell comparison and rank-one mixing on `M₂(𝔽₃)`, the dimension-free Public Random Quotient Theorem over `𝔽₃` (exact min-entropy deficiency threshold `r² + O(r)` and sharpness at `(r+1)²`), and the Grassmannian rate-distortion inequality `c ≤ 3D + 512(1 + I₃(U; Y))^{1/4} b`. Together these prove that Lipschitz Gaussian width `W_L ≤ 1` forces `sup(c − a√s b) = Θ_a(1/s)` on `M_s(𝔽₃)` and `Θ_a((1+x²)⁻¹)` on `ℒ_k ∪ ℒ_{k+1}(𝔽₃^d)`, whereas barycenter-tangent Gaussian width `W_T ≤ 1` permits `sup(c − a√s b) = Θ_a(1/√s)` (via a transport-cube covering bound), surviving all zero-supply binary rank tests on the closed convex hull.
- **Theorems 3.1–3.2 (forced hypersimplex, exact tangent widths, and density radii).** Deranged-square midpoint rigidity forces an isometric copy of `(1/(2√2)) Δ(s, 2s)` in every complete CAT(0) realization of `√rk(A − B)` and sharp tangent width `W_T ≥ T_s = √π E ∑_{j=1}^s G_{(j)}`, complemented by the middle-levels exact tangent width `W_d = d − π/4 + O(d^{−1/2})`, the entropy-deficit bound `W_p ≤ 32K/n`, and exact zero-barycenter density radii `R_* = 3^s / (4 − 2·3^{−s})` (graphs) and the `R₁/R₂` dichotomy (middle levels).
- **Theorems 4.1–4.3 (matrix-quotient packing, single-barycenter optimality, and inertia laws).** Determines the exact matrix-quotient packing optimum `(√s − x)/√(s⌊(s+1)²/4⌋)` (`s ≥ 2048`), proves exact optimality of the single-barycenter Gaussian charge `(√(π ln 3) + o(1)) s^{3/2}` across arbitrary weighted-flag replicas (contrasted with two-midpoint escape), establishes the negative-type inertia exponential law `lim_{s→∞} s⁻² log₃(1 + min_d r_{α_s}(d)) = a⁴`, and bounds pair-dependent tangent-selection information cost.
- **Theorems 5.1–5.2 (sparse Garcia–Stichtenoth matrix pinches and positive `3`-score harmonic-box certificates).** Constructs sparse `(2 + ε)s`-dimensional symmetric-square matrix pinches over Garcia–Stichtenoth towers with matching `s^{−1/2}` powers unconditionally and under `ℋ₃` (plus the `dim V ≥ 2s − 1/δ` barrier for unsubdivided cores), and certifies the positive boundary of the `15`- and `23`-coset harmonic-box tables via a `37`-element cyclic-hexagon inverse (margin `≥ 2913 · 10⁻⁶`, `ℓ∞` stability `≥ 82 · 10⁻⁶`), exact `3`-score flag cores and plane corrections over `𝔽₃⁵` and `𝔽₅⁵`, flat-glued `9×9` Hilbert Gram splittings (`k_* ∈ {8, 9}`, `G_L, G_R ≻ 50·2⁴⁰ I₉`, `30` Walsh columns, `1,024` phases), and a strict spherical Gram matrix with `8,954` finite joint score-copula prefix tests.

### Part II — odd-characteristic middle levels, projector diagrams, and trit functors

- **Theorems 6.1–6.3 (`28`-site geodesic-splitting non-Fano, Grassmann spectrum, and `𝔽_q`-subcube lifting).** Proves `min(j, r) ∉ 𝒦_sub(𝔽₂)` for all `j ≥ 5` on `ℒ₂ ∪ ℒ₃(𝔽_q⁵)` for every odd prime power `q` (and `2F_*(min(6, r)) = 2F_*(min(7, r)) = −4 < 0` via doubled `PG(2,3)` in `ℒ₃(𝔽₃⁷)`), contrasted with an explicit `14`-site pole-free realization in `𝔽₂⁶` at `j ∈ {3, 4}`. Derives exact Grassmann singular values, the colored-metric ceiling `2(1 − q^{−(k+1)})/(1 − q^{−1/2})` for `𝒞_{1,2}^{col}` (unconditional escape on `𝔽₉⁹`, `𝔽₃²³`, `𝔽₂₅⁷`, `𝔽₂₄₃⁵`), sublinear `𝒦_sub(𝔽₂)` diameter `O(d^{log₃(48/17)})`, and `𝔽_q`-subcube selector-return rates `nM/281` on `𝔽₉⁵` and `nM/951` on `𝔽₃⁷`.
- **Theorems 7.1–7.3 (self-dual `Proj24`, `b = 0` decoupling, and tightness spectrum on `M₃(𝔽₃)`).** Constructs a self-dual `24`-projector diagram (`12` rank-`1` and `12` rank-`2` idempotents, extending to `25` objects) lowering core transfer to `38M₁ ≤ 639f + 310b` (with Range-1 LP dual optimum `48/17`). Exact `b = 0` decoupling gives rigid atoms, `ℓ₁` dual-biclique collapse, and a `λ`-free `X ∩ W` bound; explicit `𝔽₄³`/`𝔽₁₆³` embeddings prove zero-slack tightness of `20u`, failure ratios `3/45`, `4/48`, `7/52`, and a balanced `25`-object deletion killer at `a/α = 2`; under all `b = 0` ambient constraints, `(2, 1)` is impossible, `(3, 1)` embeds in `𝔽₂⁷` (extending to `21` objects in `𝔽₄⁷`), and a natural `(4, 1)` hyperplane family fails.
- **Theorems 8.1–8.3 (shifted-grid trit simplex, Student functor collapse, and degree-`32` exterior placement).** Resolves the `27`-site shifted-grid trit simplex and exact `4×4` PSD block cone on `M₂(𝔽₃) ⊕ 𝔽₃` (zero-word infimum `186,203/1,782`, finite attainment at `209/2` with `H₂/f = 166/13`, three-coordinate rigidity). Proves that the `22` forbidden width-`2` Student trit words force `8` additional zeroes and `13 Pr(++) ≤ Pr(+)` across all reduced binary functors and exterior, symmetric, and subset-spin products (ruling out `ν = 17` Student pairs on `[7/10, 73/100]` and proving `301 p_{−−0+} ≤ 6 p_{−−++}` for raw `338`D trits). Constructs a nonlinear degree-`32` exterior-power placement on all `19,683` sites of `M₃(𝔽₃)` with `b = 0`, `M₃ = 1`, `10¹⁴ M₃/M₁ ∈ (234853614217029, 234853614217030)`, and `10¹² H₂/f ∈ (2070009143197, 2070009143198)`.
- **Theorems 9.1–9.3 (`17`-site opposite-cut and `3,380`-dimensional frequency obstructions).** Proves `17`-site opposite-cut rank bounds (`rk N ≥ 120d > 114d`, sharp relaxed, plus `≥ 361d`), exterior-mixture bounds (`1 − 4/539` and `133/137`), and even frequency multiplicities forcing reduced dimension `≥ 3,380`.

### Part III — thirty-four-label flag obstructions, `488`-label matchings, and subcubic routing

- **Theorem 10.1 (`34`-label characteristic-`2` weighted-flag obstruction).** Thirty-four labels of the affine incidence metric give `140` six-pair frames of `𝔽₂`-rank `123` on `124` non-incident variable pairs; vectorwise carry contradictions force squared distortion strictly above `1 + (10¹⁴ K⁶ H⁶ T)⁻¹` (`H = 6^{K−2}`, `T = 20,000(K+1)⁸`) in every characteristic-`2` weighted-flag space with at most `K ≥ 2` distinct scores.
- **Theorems 11.1–11.3 (`486`-label cut cone, pole-demand ceiling, and single-matching equivalence).** Determines the complete `486`-label horizontal cut cone (including a discrete cube-root Fourier facet improving Cauchy on `418` of `3,403` support-size pairs), sharp one-term cut ratios `9√10/(18+√6)` and `8√10/19`, the exact three-inequality pole-inclusive supply region, the pole-demand ceiling `TZ` (`3.165798116 < T < 3.165798117`, sharp `82 × 17` criterion on `518` labels, `0 ≤ Z ≤ 81S/322` on `488` labels), and a single `244`- or `259`-pair perfect-matching equivalence recovering all `39,366` oppositions and forcing width `≥ 169` and `≥ 1,647` summands (`178` and `2,132` on `518` labels).
- **Theorems 12.1–12.2 (sharp `19/8` incidence threshold and nonaffine local-support bounds).** Establishes the sharp `19/8` cut threshold for uniform incidence supplies with strictness `L > 972(19d − 8s)` at saturation (forcing `s/d > (36,860 − 81√10)/15,439 > 2.3708695841` for homogeneity), per-layer nonaffine local-support lower bounds (`≥ 143` at `(3, 1)`, `≥ 225` at `(19, 8)`, `≥ 226` at `(83, 35)` and `(2,371, 1,000)`), and an arbitrary-profile pole extension.
- **Theorems 13.1–13.2 (mark-covered subcubic routing and order-`3` ladder exclusions).** Proves unit-capacity fractional routing for every mark-covered subcubic binary network (forcing `2β − 2 ≥ 3d + 1` for minimal profitable reduced networks), and excludes all `8,100` prism and twisted-ladder profiles for `β = 7, …, 16` through `M ≤ 28` via exact order-`3` parity transfer (`534` zero tensors, `7,566` non-matching nonzero tensors, `0` matching products).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 21,523 | AST and raw-text exact-rational self-audit (`53,175` nodes, `51` names) |
| `[I.1]` | 19 | Lem. 2.1, Thm. 2.2 (dyadic shell, `64` surjections, `48` `GL₂`, `169` public pairs) |
| `[I.2]` | 50 | Thms. 4.1, 4.3 (`24` signed orders, `212` codes, `𝔽₂₇` packing, `n ≤ 80` cyclic) |
| `[I.3]` | 21 | Thms. 2.3, 3.2 (charts `k = 1, 2`, `81` graphs, `d ≤ 33` radii, `18` beta moments) |
| `[I.4]` | 11 | Thm. 5.1 (`𝔽₈₁` fibers, product dim `15`, symmetric-`3×3` spans, GS tower) |
| `[I.5]` | 26 | Thm. 5.2 (`37×37` `C₆` inverse, `𝔽₃⁵`/`𝔽₅⁵` cores, flat/spherical Gram, `8,954` copulas) |
| `[II.1]` | 22 | Thms. 6.1–6.3 (`28`-site non-Fano, `𝔽₂⁶`, Grassmann spectra, `11` rate brackets) |
| `[II.2]` | 22 | Thms. 7.1–7.3 (`Proj24`, LP, `b = 0` collapse, killers, `(3, 1)` `𝔽₂⁷`/`𝔽₄⁷`, `(4, 1)`) |
| `[II.3]` | 8 | Thm. 8.1 (`27`-site simplex, `4×4` PSD cone, `8`-factor `209/2`, `37` dual rays, rigidity) |
| `[II.4]` | 20 | Thms. 8.2–8.3 (`22+8` zeroes, `[8, 26, 624]`, `637,874` ext., `ν = 17`, deg-`32`) |
| `[II.5]` | 10 | Thms. 9.1–9.3 (`936` span tests, rank `120`, `4/539`, `133/137`, span `313`, `3,380`D) |
| `[III.1]` | 4 | Thm. 10.1 (`34` labels, `140` frames, `𝔽₂`-rank `123`, gap majorants) |
| `[III.2]` | 19 | Thms. 11.1–11.2 (`418/3,403` Fourier, cut ratios, `T` enclosure, `82×17` pole tests) |
| `[III.3]` | 19 | Thms. 11.3, 12.1–12.2 (`3`-round closure, `169/1,647`, `178/2,132`, `19/8`, `143`–`226` sites) |
| `[III.4]` | 14 | Thms. 13.1–13.2 (`GL₂(𝔽₂)` forcing, `n ≤ 8` orders, `8,100` ladder transfers) |

Total: **21,788 checks, 0 failures** (`11.03s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **GPT-6.3-Astra**, **Gemini 4 Helium**, **Gemini 4 Neon**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed discoveries, proofs, reductions, and exact finite verification checks across the rank-compression and public random quotient theorems, the Grassmannian rate-distortion inequality, the `W_L` versus `W_T` bifurcation and transport-cube bound, the forced hypersimplex and exact tangent widths `T_s` and `W_d`, entropy-deficit bounds and exact zero-barycenter density radii, matrix-quotient packing optima, single-barycenter Gaussian charge optimality, the negative-type inertia law and tangent-selection information cost, sparse Garcia–Stichtenoth symmetric-square matrix pinches, `3`-score finite-field flag and flat-glued Hilbert harmonic-box certificates, the `28`-site geodesic-splitting non-Fano theorem and `14`-site `𝔽₂⁶` realization, exact Grassmann singular values and `𝔽_q`-subcube selector lifting, self-dual `Proj24` and `b = 0` ambient decoupling and realizability spectra, shifted-grid trit simplices and the `4×4` PSD block cone, the `22+8` Student trit functor collapse and degree-`32` exterior-power placement, `17`-site opposite-cut and exterior-mixture obstructions, the `3,380`-dimensional frequency bound, the `34`-label characteristic-`2` weighted-flag obstruction, the `486`-label horizontal cut cone and pole-demand ceiling, the `244`/`259`-pair single-matching equivalence, the sharp `19/8` incidence threshold and nonaffine local-support bounds, mark-covered subcubic routing, and order-`3` ladder transfer exclusions of Parts I–III, building on earlier frameworks recalled from Naik (2026), Papers 18–30.
- **Gemini 4 Helium** synthesized this monograph and assembled the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 18–30, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed. The author takes full responsibility for the content.

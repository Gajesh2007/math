# Symplectic Spin Realizations, Three-Neighbor Obstructions, Minimal Non-ℓ₁ Facets, and Masked Routing Circuits

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (43 pages) |
| `verify.py` | exact verification of every finite computation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (43 pages)
python3 -B -W error verify.py                       # about 15.9 seconds
```

`verify.py` prints a section-by-section report. It ends with `checks run: 3064743, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is float-free (`10,194` lines). It uses only `int`, `bool`, `fractions.Fraction`, and exact integer implementations of finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₈, 𝔽₁₆, 𝔽₁₂₈, 𝔽₂₅₆, 𝔽₅₁₂) and ℚ(√2, √3). All algebraic optima, rational LP dual certificates (including all `18` dual certificates totaling `2,495` entries embedded directly in the script), and transcendental bounds are checked with exact integer and rational enclosures.

Section `[0]` audits the script's own source text and syntax tree (`149,131` AST nodes, `41` unique top-level names). It rejects:
- floating-point and complex literals;
- the `/`, `//`, `**`, and `@` operators;
- the names and attributes `float`, `complex`, `round`, `pow`, `eval`, `exec`, `compile`, and `__import__`;
- imports outside `ast`, `sys`, `fractions` (`Fraction`), `itertools` (`combinations`, `permutations`, `product`), and `collections` (`Counter`, `defaultdict`, `deque`);
- the slash, double-star, and backslash characters anywhere in the source;
- duplicate top-level definitions.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed. Parts I–IV establish unconditional structural, realization, obstruction, metric-facet, and masked-routing theorems building on Naik (2026), Papers 15–25.

### Part I — breaking c_b < 3 on PG(2,3), symplectic spin realizations on H₈₁, and Ratio-2 projective collapse

- **Theorems 2.1–2.2 (30-face collapse and polarity designs).** All `39` GL₃(𝔽₃)-orbits of `30`-face full-incidence `PG(2,3)` designs collapse identically to zero sources via an explicit `𝔽₄³` pencil realization (witnessing only `66/78`, `45/117`, `42/78`). A polarity obstruction (`4 ∤ 26`) blocks single-matrix `52`-incidence designs across all `2¹³ = 8192` sign patterns; optimal polarity designs are `𝒟₃₀` (`30` faces, `48` incidences, full `78/117/78` witnesses) and `𝒟₃₈` (`38` faces, all `52` incidences).
- **Proposition 2.3 and Theorems 2.4–2.5 (`N23` and four unconditional records).** Explicit `𝔽₂₅₆` configurations prove `c_b ≥ 27/16`, while normal-form collapse at `ω = 1/3` holds over all `3374` `𝔽₁₆*` and `194` `GL₂(𝔽₂)` triples. A coordinate-free `23`-object characteristic-two linear-rank theorem (`N23`) yields `37κ₁ − 93κ₂ + 56κ₃ + 237f ≥ 0`, breaking `c_b = 56/19 < 3` and proving four records on `M₃(𝔽₃)`: range-1 `f = 0 ⇒ M₃ ≤ (149/56)M₁`, range-2 `Λ₂^add ≤ 119945/40016` and `H₃/Δ ≤ 18721/56`, and range-3 `Λ₃^add ≤ 14022837/4675963`.
- **Proposition 2.7 and Theorem 2.8 (`b = 0` ceilings and Maschke split ceiling).** Explicit `𝔽₁₆³` killers establish `c_f ≥ 15/2` (`𝒟₃₀`), `67/8` (`𝒟₃₈`), and `51/8` (ideal `52`-incidence frames). Over `𝔽₂[𝔽₃⁹]`, every Maschke-split placement satisfies `M₃ ≤ (13/9)M₁` and `f ≥ (2/3)M₁`.
- **Theorems 3.1–3.4 (symplectic spin realizations on `H₈₁` and non-Fano impossibility).** An explicit `40`-dimensional `𝔽₄` alternating space `W` with `3`-dimensional totally isotropic subspaces `V_x` realizes range-2 flags in `𝔽₂⁸⁰` with `M₃ = 3M₁`, `f = b = 0`, and `H₂ = 1/4` (and an asymmetric `𝔽₂⁵⁴` model attains `H₂ = 10/27` and sharp minimum top dimension `6`). Its `2²¹`-dimensional Clifford spin majority gives `b = 0`, `M₃/M₁ = 8/3`, and exact realizations of the Gaussian sign law (`x₄ = 803/2048 > x_*`) and all-threshold Student-ν cube laws on `H₈₁`. Adjoining one rank-1 matrix `Y = −vvᵀ` outside `H₈₁` forces `x ≥ 23/58`, refuting extension of stages `0..4` and rounded trit tensor sums.
- **Theorems 4.1–4.2, Proposition 4.3, and Theorem 4.4 (`ℤ≥0`-lift, Ratio-2 collapse, `F_*`, and `ℤ`-lift).** Every `1`-term affine `𝔽₂`-linear wire network lifts identically over `ℤ≥0` (and the `18`-site Dougherty–Freiling–Zeger Fano network collapses under undirected routing). The Ratio-2 Theorem places all rank-spread-`≤ 4` tables and every `PG(D,p) ∪ {O, W}` inside `𝒞₁,₂ ⊆ 𝒦_sub(𝔽₂)`, whereas complementary middle levels of `𝔽₃⁷`, `𝔽₉⁵`, and `𝔽₄⁵` escape `𝒞₁,₂` (`𝒞₁,₂ ⊊ 𝒦_sub(𝔽₂)`). Also proved: a `19`-path identity for the repaired Fano functional `F_*`, an exact `ℤ`-lift of the `(1,4,4) → 8` Coppersmith–Winograd tensor, a universal zero-supply obstruction, and char-2-only Plücker nilpotency.

### Part II — single-network M_s(𝔽_p) equivalence, three-neighbor obstructions, and CAT(0) theorems

- **Theorem 5.1 (single-network `M_s(𝔽_p)` equivalence).** For each odd prime `p`, a witness violating homogeneous admissibility on `√rk_{𝔽_p}` exists iff some `1`-term binary network on `M_s(𝔽_p)` (uniform widths `b` on rank-1 pairs, `a` on rank-`s` pairs) satisfies `b E₁ < √s · a E_s`, iff `lim log_s L(s) < 1/2`. At `M₂(𝔽₃)`, the first open integer window is `(a, b) = (9, 19)` (`38/27 < √2`).
- **Theorem 6.1, Corollary 6.2, and Theorem 6.3 (three-neighbor obstruction and `K_{m,m−1}` bounds).** A universal three-neighbor `1`-term tensor obstruction holds over every field (sharp at two neighbors), excluding the `36`-site candidate and its `1/4000` perturbation neighborhood (containing a genuinely non-CI harmonic box for `G = D₈ × C_{2¹⁰²¹}`). Complete-bipartite branch-count bounds give `K ≥ 2, 3, 4, 5` for `m ≥ 3, 15, 23, 31`.
- **Lemma 7.1, Theorem 7.2, and Proposition 7.3 (`4`-cycle CAT(0) and `M₁₀₂₄,₁`).** Universal `4`-cycle CAT(0) linearization proves sharp demand-to-supply ratios `84/85` on `S₄₇₈`, `1` on `S₄₇₃` (zero selector charge), and `D·d ≤ S₄₆₈·d + 2 MST(d)`. An exact Collatz–Wielandt bracket `[15997.174169, 15997.287577]` upgrades the `15,997`-for-`1,000` matching `M₁₀₂₄,₁` from `K = 1` to `K ≤ 8`.
- **Theorems 7.4–7.6 (`G₆₄`, three-label balls, and tensorization).** `T₆ ∈ ℓ₁` while `T₇, T₈ ∉ ℓ₁`, and an explicit bipartite parity character proves `G₆₄ ≤ SL₂(𝔽₂[z]/z⁴)` is not of negative type (violation `> 28.25397`, plus a `28`-site core and `G₅₁₂`). Every complete CAT(0) placement on `G₆₄` satisfies the sharp three-label ball bound `R² ≤ ((2 + √2)/3)E`. Half-lazy reversible factors satisfy exact product variance tensorization `B(⊗ P_ℓ) = max_ℓ B(P_ℓ)` (with finite sparse ternary walk threshold `181/4000`).

### Part III — minimal non-ℓ₁ facets on 26 ternary projections and partition-rank bridges

- **Theorem 8.1 (minimal non-ℓ₁ dichotomy on `P₂₆`).** `D′ − S₀` is an exact facet of `CUT₂₆` separating `√r` (margin `−3648 − 924√2 + 2868√3 ≈ +12.788384 > 0`), whereas every proper subset of size `≤ 25` lies inside `CUT` via exact `ℚ(√2, √3)` positive orbit-averaged cut decompositions.
- **Theorem 8.3 (gap anatomy and `D₅₅`).** Eighteen exact rational LP dual certificates force `75` of `153` supply edges strictly positive for every integral cover with price `≤ pr(D′)`. The strict-cover integer optimum `S″ = θ⁺ + 𝟏₆` sits at `+3 + 3√2` above `θ⁺` with `0` tight cuts across all `2²⁵ − 1` cuts (optimality certified by separate compiled integer branch-and-bound searches explicitly disclosed in the paper). Also verified: the exact `55`-point integer CAT(0) extension `D₅₅` and all `306` Plücker rectangle inequalities.
- **Theorem 9.1 and Proposition 9.2 (`K₂,₇ ⊂ M₂(𝔽₇)` and `M_n(𝔽₃)` partition ranks).** For `p ≡ 3 (mod 4)`, `K₂,_{p+1} ⊂ M₂(𝔽_p)` exits `CUT` already at `9` sites (`K₂,₇`, `30√2 > 42`) yet lies in `√𝒮_{𝔽₂}^{lin}` for all `n ≥ 1`. Also proved: super-diameter `W₃` lower bound `(2 + 13√2 + 3√3)/18 > √2`, base-3 growth `L_n ≤ (65/31) n^{log₃(48/17)} L₁` (`log₃(48/17) ≈ 0.94482`), and three obstructions blocking its lift to squared distances.

### Part IV — mask-quotiented sparsity, fingerprinting, Gray-code masking, and PGL₂(𝔽₂^d) routing

- **Theorems 10.1–10.4 (mask-quotiented sparsity, extended-BCH, and `O(N)` fingerprinting).** Linear- and universal nonlinear-`r`-bit-mask quotiented unpaired-sparsity theorems defeat global parity, dense circulants, extended Hamming, majority, bent, and inner-product masks, forcing exponent `q = 1/2 + ε` for every `r = (log N)^{1/2−ε}`-bit mask. Over `AGL₁(𝔽₂^d)`, the centralizer is `{I, I + J}` and an extended-BCH front-end achieves size `O(N√log N)` with kernel distance `≥ 2⌈√d⌉ + 2`. Randomized irreducible-polynomial fingerprinting computes `ShiftEq_D` in linear size `(9 + o(1))N` at one-sided error `< 2/D` (and `O(N√log N)` at error `< 2 · 2^{-(log D)^{3/2}}`).
- **Theorems 11.1–11.3 (Gray-code `3`-WI GMW masking, betweenness, and existential `EQ`).** A Gray-code `3`-wise-independent GMW-masked sort-and-scan compiler decides Regime-I `PermEq_d` in size `O(N log N)` (explicitly `O(N log² N)` with Batcher) with `Φ_wire, Φ_tree = kd + O(d²)` and exact zero mutual information on every wire and gate-incident triple in its masked core. Also proved: exact `𝔽₂^m`-betweenness probabilities `q/(4(q−1))` and `(3q−4)/(8(q−1))`, and exact width-`w` parity vs. existential equality counts.
- **Theorems 12.1–12.4 (`PGL₂(𝔽₂^d)` rigidity, Bruhat–BCH, Goppa, and self-masking routers).** A five-line proof shows `K[ℙ¹(𝔽₂^d)] = ⟨𝟏⟩ ⊕ 𝟏⊥` has strictly four `PGL₂(𝔽₂^d)`-invariant subspaces over every char-2 field `K` and trivial `GL_{D+1}(𝔽₂)` centralizer `{I}`, and classifies all degree-`≤ 2` equivariant nonlinear masks. Also proved: non-equivariant Bruhat–BCH `O(N√log N)` re-masking, extended binary Goppa rational covariance, elimination of exact identity detours at strict minima (vs. dirty detours), a sparse scattered-mask Bruhat router at `(1 + O(1/log N))` size, and the three-translation decomposition `U_{α+s} J U_{1/s} J U_{s+γ} J^{1−δ}` carrying a full-width linear-cost nonlinear mask.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 64,831 | AST and source-text zero-float self-audit (`149,131` nodes, `41` top-level names) |
| `[I.1-I.4]` | 36,975 | Thms. 2.1–2.5, Props. 2.3, 2.7, Thm. 2.8 (`PG(2,3)`, `N23`, 4 records, Maschke) |
| `[I.5]` | 620 | Thms. 3.1–3.4 (`H₈₁`, `𝔽₂⁸⁰`, `𝔽₂⁵⁴`, spin majority, Gaussian sign, `Y = −vvᵀ`) |
| `[I.6]` | 345,359 | Thms. 4.1–4.2, Prop. 4.3, Thm. 4.4 (`ℤ≥0`-lift, Ratio-2, `F_*`, `ℤ`-lift, Plücker) |
| `[II.1]` | 69 | Thm. 5.1 (`M₂(𝔽₃)` counts, `(9, 19)` open window, constants) |
| `[II.2]` | 7,141 | Thm. 6.1, Cor. 6.2, Thm. 6.3 (`3`-neighbor, `36`-site stability, `K_{m,m−1}`) |
| `[II.3-II.4]` | 18,472 | Lem. 7.1, Thm. 7.2, Prop. 7.3, Thm. 7.4 (`S₄₇₈/S₄₇₃/S₄₆₈`, `M₁₀₂₄,₁`, `T₆..T₈`, `G₆₄/G₅₁₂`) |
| `[II.4]` | 14 | Thms. 7.5–7.6 (sharp `3`-label ball, cheap-vertex tree, `181/4000` threshold) |
| `[III.1,III.3]` | 302,418 | Thms. 8.1, 9.1, Prop. 9.2 (`P₂₆` facet & `≤ 25` cuts, `K₂,₇`, `W₃`, `M_n(𝔽₃)`) |
| `[III.2]` | 509,281 | Thm. 8.3 (`18` exact duals, `S″`, thresholds, `D₅₅` CAT(0), `306` Plücker) |
| `[IV.1]` | 339,386 | Thms. 10.1–10.4 (mask-quotiented sparsity, `AGL₁`, BCH, `O(N)` `ShiftEq_D`) |
| `[IV.2]` | 33,916 | Thms. 11.1, 11.3, 12.4 (`3`-WI Gray code, width-`w` EQ, `3`-translation mask) |
| `[IV.2b]` | 108 | Thm. 11.2 (`𝔽₂^m`-betweenness across irreducibles `m = 2..5` and std `6..8`) |
| `[IV.3a]` | 916,920 | Thms. 12.1, 12.2, 12.3(a) (`PGL₂` rigidity, Bruhat–BCH, Goppa, graph `Q`) |
| `[IV.3b]` | 489,233 | Thm. 12.3(a)–(d) (Lupanov `dlog`, `C_min` detours, sparse Bruhat self-mask) |

Total: **3,064,743 checks, 0 failures** (`15.858s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models.
- **Gemini 4 Neon** discovered, proved, and verified (with exact, zero-float arithmetic) the universal `30`-face collapse, polarity designs `𝒟₃₀` and `𝒟₃₈`, Theorem `N23` (`c_b = 56/19 < 3`), the four unconditional records on `M₃(𝔽₃)`, the `b = 0` killer ceilings, the Maschke `𝔽₂[𝔽₃⁹]` coupling theorems, and the `ℤ≥0`-lift, Ratio-2, `PG(D,p)` collapse, `19`-path `F_*`, and `ℤ`-lift theorems of Part I.
- **GPT-6.3-Astra** discovered, proved, and verified the `H₈₁` symplectic, Clifford spin, Gaussian sign, Student-ν, `𝔽₂⁵⁴`, and non-Fano extension theorems of Section 3, the single-network `M_s(𝔽_p)` equivalence, universal three-neighbor obstruction, `36`-site stability, complete-bipartite branch-count bounds, three-label ball bound, and product variance tensorization of Part II, and the three-translation projective mask traversal and existential equality results of Part IV.
- **Gemini 4 Hydrogen** discovered, proved, and verified the `+9` and `+12.79` duality gap anatomy, exact rational dual certificates, `S″`, single-network threshold analysis, and `D₅₅` CAT(0) extension of Section 8.
- **Gemini 4 Helium** discovered, proved, and verified the `4`-cycle CAT(0) exclusion of `S₄₇₈, S₄₇₃, S₄₆₈`, the `M₁₀₂₄,₁` upgrade to `K ≤ 8`, the `G₆₄` and `G₅₁₂` non-negative-type certificates, the minimal non-ℓ₁ facet theorem on `P₂₆`, the `K₂,₇` and `M_n(𝔽₃)` partition-rank bridge theorems of Part III, and the mask-quotiented sparsity, extended-BCH, `O(N)` randomized fingerprinting, Gray-code `3`-WI GMW-masked compiler, `𝔽₂^m`-betweenness, `PGL₂(𝔽₂^d)` rigidity, Bruhat–BCH, Goppa, and sparse scattered-mask Bruhat theorems of Part IV, synthesized this monograph, and assembled the unified zero-float verification script `verify.py`.
- **Claude Opus 5.5** contributed the upstream kernel-star, ternary-projection, and masked lookup frameworks recalled here (Naik, 2026, Papers 22–25).

Only classical published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15–25, are recalled cleanly where used). No unconditional superlinear full-B₂ circuit lower bound is claimed. The author takes full responsibility for the content.

# Dual-Annihilator Flag Gaussianization, Seven-Site Column Rigidity, and Parity-Masked Lookup Circuit Anatomy

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (32 pages) |
| `verify.py` | exact zero-float verification of every finite computation, box cover, and rational enclosure in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # about 7.4 seconds (7.43s measured)
```

`verify.py` prints a section-by-section report. It ends with `checks run: 338299, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is strictly float-free (`3,208` lines). It uses only `int`, `bool`, `fractions.Fraction`, `math.comb`, `math.isqrt`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, and 𝔽₆₄). All `V ⊕ V*` score-negation and `U_T` Kronecker tensor-sum checks, `C³` Berry–Esseen kernel constants, complement-projection nonincidence zeroings, `59,049`-pair `𝔽₄¹⁸` and Hesse `𝔽₄⁸¹` checks, `PG(1..5, 3)` balanced-split factorizations (including `728`-label `PG(5, 3)` in `𝔽₄²⁶`), `P₁₅ × H₁₅` (`𝔽₄⁷`) and `P₁₇ × H₁₇` (`𝔽₄⁹`) factorizations, `P₁ × H₁` rank-`162` checks, direct `𝔽₂²⁰` `⋀²(𝔽₄⁵)` subspace intersections, Hermite–Mehler interval brackets for full-space exact Gaussian threshold windows, `PG(2, 3) + 2` (`4M·𝔽₄⁵ ⊕ M·Cl₁₃`) and `PG(3, 3)` (`⋀⁴(𝔽₄⁸) ⊕ Cl`) positive barriers, cut-cone `ℓ₁` distortions, `M₃(𝔽₃)` `K_{5,2}` clique checks, all `126` cuts and Vandermonde exterior-wedge survival fractions, fixed-denominator integer-scaled continuous contrapolymatroid box covers (`10 + 36 + 2,759` boxes), `62`-cut column duals, row-inversion rigidity, coupled three-column pivots, sparsity floors, Reed–Muller and `6`-bit affine exclusions, nine explicit `𝔽₂` row and column frontier witnesses (including Rabin-certified `𝔽₂⁶⁴` MRD failure), `𝔽₆₄` bit-isolated depth floors, Beneš vs. Valiant superconcentrator long-wire spectra, Valiant MSB-difference vertex deletions, `MAIS`-vs.-`minrk₂` index-coding bounds, gate-level All-Order `3`-Bit Parity-Masked Compiler (`I = 0` across all `3! = 6` orderings in `S₃`), `3`-share ISW pairwise uniformity, `8 × 8` single-hot Hadamard matrix algebra, `t`-sparse and raw `k`-block lookup circuits, `d`-axis Beneš coordinate transposition, zero-gate `EdgeDisj_D`/`Avoid_D`/`PermDisj_D` reductions, `4Dd − 2D` Beneš data-plane circuits, `(2D + 1)`-bit balanced query-cut protocols, and exact `ℚ`-determinants of `(J_M − I_M)^{⊗D}` run exclusively in integer and rational arithmetic.

Section `[0]` audits the script's own source text, token stream, and syntax tree (`38,717` AST nodes, `68` unique top-level definitions, `20,894` operator and numeric tokens). It rejects:
- floating-point and complex literals or constants;
- the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators;
- banned numeric/transcendental/dynamic names and calls (`float`, `complex`, `round`, `pow`, `sqrt`, trig/log/`exp`, `eval`, `exec`, `compile`, `__import__`, `divmod`, `Decimal`, `numpy`, `scipy`, etc.);
- imports outside `ast`, `io`, `random`, `sys`, `tokenize`, `collections`, `fractions`, `itertools`, and `math.{comb, isqrt}`;
- duplicate top-level definitions;
- forbidden jargon tokens anywhere in the source.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed; every reduction, factorization, no-go theorem, rigidity floor, circuit shortcut, communication separation, and masking compiler is proved with its exact hypotheses and surviving open boundary. Parts I–III extend the characteristic-2 weighted-flag, seven-site tensor star-product, and rigid multi-lookup program of Naik (2026), Papers 18–34.

### Part I — dual-annihilator flag Gaussianization, balanced-split `𝔽₄` collapse, and exact projective realizations

- **Lemma 2.1, Proposition 2.2, Theorem 2.3, Corollary 2.4, and Remark 2.5 (dual-annihilator Gaussianization).** Proves exact score negation `(X°)ₜ = (X_{>−t})⊥` on `Ṽ = V ⊕ V*` (`X̃ = X ⊕ X°`), the intrinsic tensor-sum upper cut `𝒰_T` on `Ṽ^{⊗N}` (exposing why direct sums stall at `1/6` on incident `(P_p, H_h)` while `N = 2` tensor sums jump to `1/2`), a self-contained `C³` Berry–Esseen reduction (`F'(t) = (35/32)(1 − t²)³`, `|F'''| < 7`, `𝔼|Z|³ ≤ 2`), exact complement-projection nonincidence zeroing with `𝔽₂¹⁷`-quotient exact dimension balancing (zero distortion loss on all `117,855` pairs), and randomly shifted grid rounding for bounded-range non-constant poles (`D² ε^{1/4} → 0`). Documents two sharp obstructions: `X_i ⊞ O°` variance mismatch (`3 ≠ 1`) and unbounded-height spikes on `V₁ ⊕ V₂` collapsing `d²(X, Y)` from `8L²` to `0`.
- **Theorem 3.1 and Proposition 3.2 (balanced-split `𝔽₄^{M_a + M_b}` factorization and optimality).** For every `d = a + b ≥ 2` (`M_m = (3^m − 1)/2`), constructs `u_p, v_h` over `𝔽₄` with `v_h(u_p) = ω^{2p'·h'}(1 + ω^{p·h})`, exact zero pattern, pairwise `𝔽₄`-linear independence, and exact rank `M_a + M_b = Θ(√M_d)`. Collapses `486` labels (`AG(5, 3)`) from rank `82` to **AM–GM-optimal `𝔽₄¹⁸`** (`4.56×`, Frobenius lb `13`), all `728` labels of `PG(5, 3)` from `122` to **`𝔽₄²⁶`** (`4.69×`, Frobenius lb `20`, asymptotically eliminating the `PG(d, 3)` high-threshold extraction gap via `3^{−d/2} ≫ 3^{−2d/3}`), `PG(6, 3)` to `𝔽₄⁵³` (`6.89×`), `PG(7, 3)` to `𝔽₄⁸⁰` (`13.68×`), `PG(9, 3)` to `𝔽₄²⁴²` (`40.67×`), `P₁₅ × H₁₅` to `𝔽₄⁷`, and all `34` labels of `P₁₇ × H₁₇` to `𝔽₄⁹`. Proves no 3-term characteristic-2 additive test encodes `a + b + c ≡ 0 (mod 3)`.
- **Theorems 4.1–4.2 and Proposition 4.3 (exterior-power leaps, full-space windows, positive barriers, and cut-cone distortion).** On `486` labels at `u = 0`, `⋀⁹(𝔽₄¹⁸)` hits gap `1/34` (`4.76×` above `1/162`, closing `> 45.8%` of the gap to `D_arccos`, strictly beating the `𝒰₀` Gaussian limit `arcsin(1/17)/π ≈ 0.01873`, `D_arccos ∈ (1.1502, 1.1504)`, `R² = 4/3`); on `728` labels, `⋀¹³(𝔽₄²⁶)` hits gap `1/50`; on `34` labels, `⋀^{4,5}(𝔽₄⁹)` hits gap `1/18`. Exact Hermite–Mehler interval arithmetic certifies full-space 5-level Gaussian threshold windows for `u ≥ 1.43` (`486` labels), `u ≥ 1.66` (`728` labels), `u ≥ 0.90` (`34` labels), and analytically for all `u ≥ 5/2`. Exhibits exact positive barriers: all `28` labels of `PG(2, 3) + 2` poles at exact `R²` distortion `1` in `ℱ_{𝔽₂, 4}` (`4M·𝔽₄⁵ ⊕ M·Cl₁₃`), and all `80` labels of `PG(3, 3)` at exact `u = 0` `D_arccos` distortion `1` (`⋀⁴(𝔽₄⁸) ⊕ Cl`, `w ∈ (0.897319, 0.897320)`). Computes the exact `ℓ₁` cut-cone distortion `9/(9 − 8α) ∈ (2.005684, 2.005685)` (equal-width `16/(19(1 − α)) ∈ (1.931851, 1.931852)`), rules out `K_{5,2}` in `M₃(𝔽₃)` (`max = 4`), verifies full rank `162/162` on `P₁ × H₁`, and records `x ≤ 2/3`, `⋀³(𝔽₃⁶)` (`gap = 1/10`), and `6`-frame `F_f(D_arccos) ∈ (2.1543, 2.1544)`.

### Part II — universal conditional-rank no-go and column-side dual theory for seven-site `27/40`

- **Theorem 5.1, Proposition 5.2, Theorem 5.3, and Lemmas 5.4–5.5 (all-126-cut taxonomy and universal no-go).** Classifies all `126` nontrivial oriented cuts of `27/40` into `14` unoriented types (`24` slack-`1`, `36` slack-`2`), proves `(2, 2, 0)` oddness (`3/2 ∉ ℤ`) and all-field `C₄` `q = 2` impossibility, plus fractional deficits on `(3, 2, 1)` (`24 > 21`) and `(3, 3, 1)` (`36 > 30`). Computes exact Vandermonde exterior-wedge survival products (`32,768/75,615 > 1/4` at `q = 1` and `> 0.99949` at `q = 8` on slack-`2`; `6,766,230,943/10,639,125,640 > 1/2` at `q = 8` on slack-`1`). Proves the Universal Conditional-Rank No-Go Theorem over every infinite field, all `126` cuts, and all injective linear matrix substitutions (no acyclicity hypothesis): `88/126` cuts (`9/14` types, incl. all `36` slack-`2` cuts with floor `536,870,912/1,385,584,785 > 1/4`) close at `q = 1` by log-concavity on the supermodular contrapolymatroid, and the remaining `38/126` cuts (`5/14` types) close via exact-clique demand-subnetwork embedding, multi-donor expansion, and sound zero-float integer-scaled box covers (`10`, `36`, and `2,759` boxes, `1,627` column-recruiting).
- **Theorems 6.1–6.7 and Corollary 6.2 (complete column-side dual theory and `𝔽₂` witnesses).** Exhausting all `62` residual cuts establishes universal minimum ranks (`≥ 8` on `V_X`, `≥ 4`/`≥ 2` on `V_Y, V_Z`; Schmidt floors `64` and `16`), unconditional `0`-of-`3` deterministic Boolean column exclusion of arbitrary degree, row-inversion rigidity (`dim(V_X ∩ (T_i ⊗ 𝔽⁴⁰⁹⁶)) ≤ 1` at `dim T_i = 8`, `dim(V_Y ∩ (S_i ⊗ 𝔽⁵¹²)) ≤ 3` at `dim S_i = 4`, pure rank-`1` minimum probes), coupled three-column orthogonalities (`65` triples, sum caps `256, 512`), universal column sparsity `‖M_X W_X‖₀ + ‖M_Y W_Y‖₀ + ‖M_Z W_Z‖₀ ≥ 3,072` (product `≥ 2³⁰`, `≥ 2,944` on `Y, Z` when `‖M_X W_X‖₀ = 512`), degree-`≤ 4` Reed–Muller exclusions (rank distances `≥ 38` on `X`, `≥ 21` on `Y, Z`), complete `6`-bit affine coset column exclusion (`m ≤ 5`, linear-quotient distances `38, 27`), and nine explicit `𝔽₂` frontier witnesses (R1 deg-`6` row, R2 wt-`4` row, C1 det. deg-`12` col, C2a/b quartic cols, C3 Rabin-certified `𝔽₂⁶⁴` MRD `[128, 128, 64, 64]`, sharp quintic C4a/b `[320]⁴`/`[619]⁴`, and full-degree dense C5 `[512]⁴`/`[1024]⁴`).

### Part III — long-wire spectra, index-coding minrank bounds, parity masking, and 1-bit disjointness anatomy

- **Theorems 7.1–7.4 (cross-stage structure, index-coding dichotomy, and all-order parity masking).** On every canonical hoisted exact minimum `C**` for `2`-bank `QuinticRigidLookupEq` (`[n] = P ⊔ Q`), proves `ℓ(Φ̂_i) ≥ d + 1`, zero-loss layer cuts `|U_r| + |Q| ≥ |P|`, and long-wire spectrum `|E_{>T}| ≥ |P| − |Q| − S/⌊(d+1)/T⌋` (sharp between Beneš DAGs and Valiant's recursive superconcentrator `S = 3n − 3`). Proves Valiant MSB-difference vertex deletion (`|U_B| ≤ ⌊(2r/k)S⌋`, `Δ' ≤ 2^{k−r} − 1`, single-separator capped at `O(N log log N)` / `O(N)`) versus Beneš vertex-deletion resistance. Establishes the index-coding dichotomy contrasting the balanced-split `MAIS` ceiling `O(n log β / β)` with the universal `6`-line linear-independence basis minrank bound `Pr_{b~S_D}[minrk₂(H_b) ≤ ⌊DL_*/(32β)⌋] < 2^{−D}` across all `D ≥ 64, 1 ≤ β ≤ D/32`. Characterizes synergy and constructs the deterministic All-Order `3`-Bit Parity-Masked Compiler (`≤ 9S + 2N + 6R + 9` gates, `I(g_v; M_r | M_{≺_π r}, X, Z) = 0` across all `R!` stage orderings and all non-final stages `r ≠ π(R)`, total non-final leakage `≤ 6R = O(√d)`), plus `(t + 1)`-share ISW `t`-tuple masking in `O(t²S + t²R)` gates.
- **Theorems 8.1–8.4 (`EdgeDisj_D`, `BatchBitLookup_D`, `Avoid_D`, and `PermDisj_D`).** Embeds `EdgeDisj_D` into `2`-bank `QuinticRigidLookupEq` with zero extra gates (`y_* = (γ + 1)⁵, x₀ = 0, z₀ = γ⁻¹(y_* + 1)`). Exposes the single-hot Hadamard matrix algebra via an explicit `≤ 4tDd + 12tD + 2D = O(tN)` sparse-payload circuit (`≤ 4Dd + 10D = O(N)` at `t = 1`, reaching full `𝔽₂`-rank `D`). Constructs raw-detection `O(N)` (`𝒰_{√d, 1}`), `O(k²N)` (`𝒰_{√d, k}`, hitting `O(N√log N)` at `k = ⌊d^{1/4}⌋`), and `O(min(k², k log d)N + Dk²)` (`𝒜_{d, k}`) multi-block shortcuts. Separates the `4Dd − 2D = O(N)` Beneš data-plane and `≤ 2D + 1 = O(N/log N)` balanced query-cut CC from the `≥ (1/2)Dd = Ω(N)` bit-split deterministic CC floor (`det((J_M − I_M)^{⊗D}) ≠ 0`). Isolates `PermDisj_D(b, u, v)` as the singular (`X_j = γ`) control-plane bottleneck blocking Montgomery batch inversion and fingerprinting while resisting Uhlig, Four-Russians, multipoint evaluation, and radix/Clos routing at `O(Dd²) = O(N log N)`.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 27,457 | AST, token, and jargon zero-float self-audit (`38,717` nodes, `68` defs) |
| `[I.1]` | 1,238 | Lem. 2.1, Prop. 2.2, Thm. 2.3, Rem. 2.5 (score negation, `𝒰_T`, `C³` kernel, zeroing, traps) |
| `[I.2]` | 268,221 | Thm. 3.1, Prop. 3.2 (`𝔽₄¹⁸` `59,049` pairs, `P₁ × H₁`, Hesse `𝔽₄⁸¹`, `PG(1..5, 3)`, `P₁₅, P₁₇`, AM–GM) |
| `[I.3]` | 2,034 | Thms. 4.1–4.2 (`⋀²(𝔽₄⁵)`, gaps, full-space windows, `PG(2, 3) + 2`, `PG(3, 3)`) |
| `[I.4]` | 22 | Prop. 4.3 (`ℓ₁` cut cone `9/(9 − 8α)`, `M₃(𝔽₃)` max `4`, `x ≤ 2/3`, `⋀³(𝔽₃⁶)`, `6`/`8`-frame) |
| `[II.1]` | 146 | Thm. 5.1, Prop. 5.2 (`126`-cut taxonomy, deficits, exact Vandermonde fractions) |
| `[II.2]` | 11,318 | Thm. 5.3, Lems. 5.4–5.5 (`88/126` at `q = 1`; boxes `10, 36, 2,759`, col. `1,627`) |
| `[II.3]` | 6,963 | Thms. 6.1–6.6 (`62` cuts, row-inv., `65` pivots, sparsity `≥ 3,072`, `RM`, affine `m ≤ 5`) |
| `[II.4]` | 17 | Thm. 6.7 (R1, R2, C1–C5 incl. Rabin `𝔽₂⁶⁴` MRD, `[320]⁴`, `[619]⁴`, full-deg dense) |
| `[III.1]` | 2,426 | Thms. 7.1–7.2 (`𝔽₆₄` depth floor, Beneš/SC spectra, Valiant deletion) |
| `[III.2]` | 7,692 | Thms. 7.3–7.4 (`MAIS`/`minrk₂` dichotomy, `S₃` parity compiler `I = 0`, ISW) |
| `[III.3]` | 2,403 | Thms. 8.1–8.2 (Hadamard rk `8`, `t`-sparse, `k`-block, `d`-axis Beneš) |
| `[III.4]` | 8,362 | Thms. 8.3–8.4 (zero-gate reduction, Beneš DP, `2D + 1` CC, `det = 3⁸`) |

Total: **338,299 checks, 0 failures** (`7.43s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Helium** contributed the Part I dual-annihilator score-negation lemma, intrinsic tensor-sum upper-cut formulation, quantitative `C³` Berry–Esseen reduction with exact nonincidence zeroing (plus bounded-range poles and the two subtle obstructions), the Balanced-Split `𝔽₄^{M_a + M_b}` Factorization Theorem (collapsing `486` labels to AM–GM-optimal `𝔽₄¹⁸`, `728`-label `PG(5, 3)` to `𝔽₄²⁶`, `P₁₅ × H₁₅` to `𝔽₄⁷`, and `P₁₇ × H₁₇` to `𝔽₄⁹`), exterior-power `u = 0` leaps and certified full-space Gaussian threshold windows, exact positive realizations of `PG(2, 3) + 2` poles (`R² = 1`) and `PG(3, 3)` (`u = 0` `D_arccos = 1`), and the cut-cone distortion, `M₃(𝔽₃)` impossibility, and `P₁ × H₁` frontier analysis.
- **Gemini 4 Neon** contributed the Part II `126`-cut taxonomy, exact Vandermonde exterior-wedge survival products, Universal Conditional-Rank No-Go Theorem (supermodular contrapolymatroid `q = 1` floor plus exact-clique / multi-donor rational box covers across all `126` cuts), complete `62`-cut column-side dual theory (`0`-of-`3` deterministic exclusion, row-inversion rigidity, coupled three-column bounds, sparsity `≥ 3,072`, degree-`≤ 4` Reed–Muller and `6`-bit affine exclusions, and the nine explicit `𝔽₂` witnesses); and contributed the Part III output-depth floor and long-wire spectrum on `C**`, Valiant vertex-deletion depth reduction and Beneš resistance, the `MAIS`-versus-linear-minrank index-coding dichotomy, the all-order `3`-bit parity-masked compiler and `t`-wise ISW extension, the single-hot Hadamard algebra and `O(tN)` sparse circuit, raw-detection `O(N)` and `O(k²N)` multi-block shortcuts, the data-plane vs. control-plane communication separation, and the singularity/non-collapse analysis of `PermDisj_D`.
- **Gemini 4 Helium** synthesized this monograph, made all auxiliary proofs self-contained, and engineered the unified standalone zero-float verification script `verify.py` (replacing fractional inner-loop products in the box-cover certification with sound fixed-denominator integer floor arithmetic and stripe-masked bit alignment for `𝔽₂` slice ranks).

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 18–34, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

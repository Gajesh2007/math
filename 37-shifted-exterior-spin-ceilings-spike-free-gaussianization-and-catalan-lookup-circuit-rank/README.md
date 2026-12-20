# Shifted-Exterior Spin Ceilings, Unconditional Spike-Free Flag Gaussianization, and Catalan Rank of Permutation-Disjointness Circuits

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (30 pages) |
| `verify.py` | exact zero-float verification of every finite computation, exhaustive search, finite-field realization, analytic enclosure, stress test, and circuit simulation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # about 1.4 seconds (1.40s measured)
```

`verify.py` prints a section-by-section report. It ends with `checks run: 91886, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is strictly float-free (`3,557` lines). It uses only `int`, `bool`, `fractions.Fraction`, `math.comb`, `math.isqrt`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₆₄, 𝔽₂¹⁸, and 𝔽_p for p ∈ {3, 5, 1000003}). All non-Fano 20-incidence self-duality identities, generalized `K_syz` and `τ` cancellations over `𝔽₄⁸`, exhaustive `10,287`-node biclique-forest DFS (`max |E_=| = 6`, `60` optimal `6`-packings, `0` valid `7`-matchings), `𝔽₂⁶` and `𝔽₄⁶` local witnesses at `s = 2`, sliver ratios and `GL₃(𝔽₃)²`-homogeneous `k = 31m` (`m = 1..5`) exclusions, reduced binary functor pair tables, exact `k = 1, 2, 3, ≥ 4` spectral norms, zero-float `C₁ ≤ 19/25` proofs (Jacobi-polynomial root reality and characteristic-function folding), Cauchy-circle `|z| = 3/4` Hermite–Mehler interval enclosures, asymptotic `PG(d − 1, 3)` rational brackets (`d = 2..20`), `S₃`-symmetric `PG(2, 3) → 𝔽₄⁴` (`169` pairings) and direct `𝔽₂¹²` `⋀²(𝔽₄⁴)` checks, `nrank_K(PG(2, 3)) ≥ 4` over `ℤ`, exact `rk_𝔽₂(M_non(𝒜_d)) = 2·3^{d−2}`, character-width, torus-optimality, expander-mixing, and Fourier slice checks, `488 → 728` `2`-step transfer (`242` missing labels + `e₅/e₀*` pair-sum swap), `88,452` nonincidences of `PG(5, 3)`, `CAT(0)` subadditivity and `d₁`-nonexpansion, dyadic Markov/telescoping constants (`K(10⁻³) = 10⁷`), four adversarial spike/cascade stress tests, `PG(2, 3)` pair-frame rank `78/78`, switch-precomputed Beneš control-depth and ISW-invariance checks, the `3`-bit data-parity cone-hoisting compiler (syntactic and semantic essential support on `144` stage-`0` masked gates), Tree vs. Butterfly-Expansion `G_exp(d, q)` re-accumulation DAGs, exact `Fraction` ISW-piercing marginals, `2Dd < N_d` and control-bridge floors, exact field-independent Catalan ranks `C_D ∈ {2, 5, 14, 42, 132}` and single-hot ranks of `PermDisj_D`, exhaustive `16`-hash `1`-way coRP checks, Truncated-Lindsey internal IC inequalities, Safe-Montgomery `s`-sparse singular-row patching with multiset fingerprinting (`𝔽₆₄ / 𝔽₂¹⁸` and all `64` seeds on `𝔽₄ ↪ 𝔽₆₄`), four-corner deterministic `O(tN)` `PermDisj_D` circuits, and balanced-singularity `DISJ_{D/2}` embeddings run exclusively in integer and rational arithmetic.

Section `[0]` audits the script's own source text, token stream, and syntax tree (`45,656` AST nodes, `99` unique top-level definitions, `24,929` operator and numeric tokens). It rejects:
- floating-point and complex literals or constants;
- the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators;
- banned numeric/transcendental/dynamic names and calls (`float`, `complex`, `round`, `pow`, `sqrt`, trig/log/`exp`, `eval`, `exec`, `compile`, `__import__`, `divmod`, `Decimal`, `numpy`, `scipy`, etc.);
- imports outside `ast`, `io`, `random`, `sys`, `tokenize`, `collections`, `fractions`, `itertools`, and `math.{comb, isqrt}`;
- duplicate top-level definitions;
- forbidden jargon tokens anywhere in the source.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed; every elimination theorem, spectral ceiling, factorization, characteristic-2 barrier, Gaussianization reduction, circuit compiler, exact algebraic rank, and communication separation is proved with its exact hypotheses and surviving open frontier. Parts I–III extend Naik (2026), Papers 18–36.

### Part I — symplectic sliver elimination and shifted-exterior spin ceilings

- **Lemma 2.1, Theorems 2.2–2.3, Corollary 2.4, and Theorem 2.5 (non-Fano symplectic slivers and Lagrangian duality).** Proves the exact `20`-incidence inequality `9a₁ − 4f ≤ ∑_I δ_il + 5e` and its self-dual form `9f − 4a₁ ≤ ∑_I δ'_il + 5e` on the `15` symmetric non-Fano matrices plus `I₃` in `Sym₃(𝔽₃) ⊂ M₃(𝔽₃)`. Eliminates **all** Lagrangian (`p₁ = e = 0`) `d = 2` models (`k = 3s + 2, (2s + 1, s + 1, 0)`) for every `s ≥ 1`, every characteristic-2 field `K`, and every `b ∈ ℝ` via block-rank bounds and generalized `K_syz` (`dim = s + 2`) collapse (explicit global `Ψ, τ, Q̃` construction for `s = 1, 2`). Eliminates **all** `p₁ = 1, d = 1` models (`k = 3s + 1, (2s, s, 1)`) for every `s ≥ 4`, every char-2 field `K`, and every `b ∈ ℝ` via dual `20`-incidence elimination, Fano collapse in `W₀`, and an exhaustive `10,287`-node biclique-forest DFS proving `max |E_=| = 6` (`60` optimal `6`-packings, `0` valid `7`-matchings). Sharpens the general `b = e = 0` bound to `s ≤ 10d + 25n'` (`s ≤ 10d` at `n' = 0`), records the `s = 2, 3` residual anatomy (explicit `𝔽₂⁶` and `𝔽₄⁶` witnesses of `(F_l, E_i)` at `s = 2`; `H₂/f = 2s + 1`), proves `r₁/k > 0.0630237` on `e = 0` slivers, establishes exact Lagrangian duality `2s ≤ 9t` on full `M₃(𝔽₃)` (excluding `k = 34, (22, 12, 0)`), and rules out `GL₃(𝔽₃)²`-homogeneous `k = 31m, (20m, 11m, 0)` models for `m = 1, …, 5`.
- **Lemmas 3.1–3.2, Theorem 3.3, and Remark 3.4 (global shifted-exterior spin ceiling).** Derives exact pair tables for every reduced binary functor (`A = u, B = 2u + v, G = 4u + 10v + w, O ≥ 3B + 12G`, recovering `(4, 1, 8, 296, 312, 13, 338)`), proving universal spectral norms `λ₁ ≤ 3/13`, `λ_res ≤ 1/7`, `λ_{even, >0} ≤ 5/13` across all `r ≥ 1` finite products of `hyp`, `subset_spin`, and `iid` factors (exact `k = 3` column `ℓ₁` bound `99,310,163/783,300,804 < 1/7`). Proves `C₁ ≤ 19/25` for all `r ≥ 1` mixtures of `subset_spin` + `iid` (`≤ 0.666146`) and for every single exterior degree-`d` factor `hyp` (`1 ≤ d ≤ N − 1`, `D ≥ 13`, `2D/N ≤ 13/50`) via symmetric Jacobi-polynomial root reality and Wallis-integral folding. Certifies via zero-float Cauchy-circle `|z| = 3/4` Hermite–Mehler interval bisection, across arbitrary odd `x(S)`, `M₃/M₁ ≤ 2.5521042010 < π/arccos(1/3)` at `ρ_spin ≤ 1/3 − 1/48378` (gap `> 4.54 × 10⁻⁵`, finite-`n` tolerance `ε_n < 6.97 × 10⁻⁶`, persisting at `C₁ = 41/50`), `≤ 2.5309568971` at `ρ_spin ≤ 3/13`, and `≤ 2.4812962661` on the symmetric `338`-dim spin (reference construction attains `2.3485361422`), plus the direct-summand mixture bound `(343 + 4R_comp)/137` (`R_comp < 1.661125`).

### Part II — asymptotic ternary subspace capacity and unconditional spike-free flag Gaussianization

- **Theorem 4.1 (asymptotic `PG(d − 1, 3)` gap vs. `𝔽₃` and `𝔽₄`).** Both `PG(d − 1, 3)` and its affine chart `𝒜_d` (`3^{d−1} × 3^{d−1}`) have exact Gaussian median gap `Δ_Gauss(d) = (1/π) arcsin(1/(d − 1)) ~ 1/(πd)`, beaten over `𝔽₃` by exterior powers (`≥ 1/(2(2⌈d/2⌉ − 1)) ≥ Δ_Gauss(d)` for all `d ≥ 2`) while balanced `𝔽₄` splits decay as `Θ(3^{−d/2})` (`2.18×` short at `d = 6`, `1,319.58×` at `d = 20`). Clarifies that `⋀⁴(𝔽₄⁸) ⊕ Cl` (`1/14`) beats the `PG(5, 3)` subtable target (`0.064094`), not intrinsic `PG(3, 3)` (`0.108173`).
- **Theorem 4.2 (optimal `S₃`-symmetric `PG(2, 3) → 𝔽₄⁴` factorization).** Realizes all `169` pairings of `PG(2, 3)` with exact rank `4`, so `⋀²(𝔽₄⁴) ≅ 𝔽₂¹²` attains `inc/V = 1/3`, `same/V = 1/6`, and exact gap `1/6 = Δ_Gauss(3)` across all `26` labels. Proves `nrank_K(PG(2, 3)) ≥ 4` for every field `K` with `char(K) ≠ 3` (via `det_nf = ±2` and forced dot product `±3`).
- **Theorem 4.3 (five characteristic-2 barriers).** Proves: (i) `rk_𝔽₂(M_non(𝒜_d)) = 2·3^{d−2}` and Frobenius `𝔽_{2^e}` lower bounds (`𝔽₄ ≥ 13/20`, `𝔽₈ ≥ 6/8`, `𝔽₁₆ ≥ 4/5` at `d = 6`); (ii) Character-Width Barrier `D ≥ ⌈k/2⌉` over all `char(K) ≠ 3`; (iii) Torus-Weight-Space optimality `Δ ≤ 1/(2(n − 1))` (and `1/(2n)` for balanced odd `n`); (iv) random `𝔽₂`-projection expander-mixing bound `er ≥ d log₂ 3 − 4` for arbitrary `e ≥ 1`; and (v) the `𝒜_d` Fourier slice identity (contrasting `AG(3, 3)` `𝔽₄⁶` against sparse rank-`1` Hesse `AG(2, 3)` `𝔽₄³`). Includes a three-filter sanity audit.
- **Theorem 5.1 and Remark 5.2 (unconditional spike-free dual-annihilator Gaussianization).** Removes **all** `K_m, n_m, D_m`, Lindeberg, and constant-pole hypotheses from Paper 36's reduction: any sequence of finite-dimensional `ℱ_𝔽₂` placements of the `488`-label geometry with `R² ≤ (1/n_m) d² ≤ (1 + ε_m) R²`, `ε_m → 0`, yields finite-dimensional `𝔽₂`-subspaces on all `728` labels of `PG(5, 3)` with exact `U_p ∩ W_h = {0}` on all `88,452` nonincidences and limiting Gaussian median intersections. Combines `2`-step `488 → 728` `CAT(0)` transfer (all `242` missing labels + `e₅/e₀*` pair-sum swap), `PGL₆(𝔽₃)` symmetrization, random dyadic scale selection and Markov control (`K(10⁻³) = 10⁷`), the Telescoping Quiet-Boundary Lemma on `φ_{δ,R} = τ_R − τ_δ`, Lyapunov third-moment Berry–Esseen on `(V ⊕ V*)^{⊗N}` (`N = ⌈T max(1, M_m)⌉`), and exact nonincidence zeroing.

### Part III — dyadic memory-cone spectra, all-field Catalan rank, and bit-split communication

- **Theorems 6.1–6.2 (dyadic memory-cone spectra and re-accumulation dichotomy).** Replaces topological depth on `C**` by the cell-level dyadic memory-cone grade `c_X(v) = ⌈log₂ max(1, |C_X^{cell}(v)|)⌉`, yielding a factor-`2` heavier-parent inequality and cone-skip spectrum `|E_{>T}^{(c_X)}| ≥ |P| − |Q| − S_X/⌊d/T⌋` immune to arbitrary control-only depth and control-ISW parity masking (forcing `ω(N√log N)` when `|Q|, |E_{>T}^{(c_X)}| ≤ n/4` at `T = o(√d)`). Refutes unbounded-skip syntactic and semantic slab deletion via a `3`-bit data-parity cone-hoisting compiler (`≤ 9S + 2N + 3D + m` gates) and separates binary-tree Valiant DAGs (`S = 3n − 3`, remaining cone `√n`) from explicit butterfly-expansion superconcentrators `G_exp(d, q)` (`S = (2^{q+1} + 1)(n − 1)`, `100%` full remaining cone `n` after deleting `O(n^{q/(q+1)})` gates).
- **Theorems 7.1–7.2 (ISW-piercing Control-Filtration Catch-22 and exact Catalan rank).** Proves `𝔽₂`-linear projections pierce `(t + 1)`-share ISW masking, while universal multi-cut control-filtration MI obeys `∑_k I(g_{U_k}; M_{π(k)} | M_{≺_π π(k)}, X, Z) ≤ H(a, b) ≤ 2Dd < N_d`; control-to-data bridges require `|V_data| ≥ |U_bridge| ≥ ⌈log₂(D!)⌉` (giving `Ω(N log N)` for bit-sliced routers). Proves over **every** field `𝔽` that `rk_𝔽(M_ctrl(PermDisj_D)) = C_D = (1/(D + 1)) C(2D, D)` (via `6`-permutation `321`-pattern signed annihilation and a `det = +1` non-left-to-right-maxima inversion-triangular submatrix; log-rank `2D − (3/2) log₂ D − O(1)`), and exact single-hot rank `(D − 1)² + 1[char(𝔽) ∤ (D − 1)]`.
- **Theorems 7.3–7.4 (bit-split randomized CC dichotomy and singular-row threshold).** Across the bit-split cut (`d = 2m`), gives explicit `1`-way coRP hash protocols for `IsPerm_D` (`k(D + m)` bits) and all saturated/over-saturated `PermDisj_D` (`Ham(u) + Ham(v) ≥ D`, `kD` bits), versus a self-contained Truncated-Lindsey internal IC + BBCR direct-sum proof forcing `Ω(Dd) = Ω(N)` `2`-way randomized CC (`≥ (1/160) Dd` for `d ≥ 720`) on `Avoid_D`, `EdgeDisj_D`, and unrestricted singular-row `(a = id)`-`QuinticRigidLookupEq`. Proves Safe-Montgomery `s`-sparse singular-row patching with multiset fingerprinting solves `(a = id, b ∈ S_D)` with `s₀ ≤ s` in `O(sN + N log log N log log log N)` coRP gates (`O(N√log N)` at `s = ⌊√d⌋`), deterministic `O(tN)` when `s₁ ≤ t`, four-corner deterministic `O(tN)` collapse of `PermDisj_D` (`≤ 4tDd + 14tD + 4D`), and balanced-singularity `DISJ_{D/2}` necessity (`Ω(D)` randomized CC).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 32,797 | AST, token, and jargon zero-float self-audit (`45,656` nodes, `99` defs) |
| `[I.1]` | 1,102 | Lem. 2.1, Thm. 2.2 (`20`-inc self-duality; Lagrangian `d = 2` kill `∀s ≥ 1`, `𝔽₄⁸` `K_syz`, `τ`) |
| `[I.2]` | 5,680 | Thm. 2.3, Cor. 2.4 (`10,287`-node DFS `max |E_=| = 6`, `60` packings, `0` `7`-matchings; `s ≤ 10d + 25n'`) |
| `[I.3]` | 2,604 | Thm. 2.5 (`r₁/k > 0.06302`, `227` tuples, `V_X = H_X^⊥ ⊕ H_X`, `2s ≤ 9t`, `m = 1..5` ban) |
| `[I.4]` | 4,432 | Lems. 3.1–3.2, Thm. 3.3, Rem. 3.4 (pair tables, `k = 3`, `C₁`, Hermite–Mehler) |
| `[II.1]` | 459 | Thm. 4.1 (`Δ_Gauss(d)` vs. `𝔽₃` `⋀` vs. `𝔽₄` split, `d = 2..20`, `PG(2, 3)` `𝔽₃` check) |
| `[II.2]` | 451 | Thm. 4.2 (`S₃`-sym. `PG(2, 3) → 𝔽₄⁴`, `𝔽₂¹²` `⋀²(𝔽₄⁴)` gap `1/6`, `nrank_K ≥ 4`) |
| `[II.3]` | 1,864 | Thm. 4.3 (`rk_𝔽₂ = 2·3^{d−2}`, Frobenius, char-width, torus, EML, Fourier slices) |
| `[II.4]` | 11,463 | Thm. 5.1, Rem. 5.2 (`488 → 728` `242` labels, `88,452`, `K(10⁻³) = 10⁷`, `4` stress tests, rk `78`) |
| `[III.1]` | 11,307 | Thms. 6.1–6.2 (dyadic cone immunity, cone hoisting, `G_exp(d, q)` dichotomy) |
| `[III.2]` | 3,754 | Thms. 7.1–7.2 (ISW piercing, `2Dd < N_d`, Catalan ranks `2, 5, 14, 42, 132`, single-hot) |
| `[III.3]` | 15,973 | Thms. 7.3–7.4 (`16`-hash coRP, Truncated-Lindsey, Safe-Montgomery, `4`-corner `O(tN)`) |

Total: **91,886 checks, 0 failures** (`1.40s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Helium** contributed Part I (the exact `20`-incidence refinement and self-dual form, all-field elimination of Lagrangian `d = 2` models for all `s ≥ 1` and `p₁ = 1, d = 1` models for all `s ≥ 4` with the `10,287`-node biclique-forest proof of `max |E_=| = 6`, the sharpened `s ≤ 10d + 25n'` bound, the `2s ≤ 9t` Lagrangian duality and `k = 31m` (`m = 1..5`) exclusion, and the global shifted-exterior spin ceiling via universal spectral norms, Jacobi-polynomial `C₁ ≤ 19/25` proofs, and Cauchy-circle Hermite–Mehler interval enclosures) and Part II (the exact asymptotic `Δ_Gauss(d)` versus `𝔽₃` and `𝔽₄` comparison, the optimal `S₃`-symmetric `PG(2, 3) → 𝔽₄⁴` factorization and universal `char ≠ 3` lower bound, the five characteristic-2 barriers, and Unconditional Spike-Free Dual-Annihilator Gaussianization with the Telescoping Quiet-Boundary Lemma and Lyapunov third-moment cancellation).
- **Gemini 4 Neon** contributed Part III (the ISW-immune and control-depth-immune dyadic memory-cone spectrum and heavier-parent inequality, the `3`-bit data-parity cone-hoisting compiler and butterfly-expansion superconcentrator `G_exp(d, q)` re-accumulation dichotomy, the ISW-piercing `𝔽₂`-linear cut MI and universal Control-Filtration Catch-22 plus control-bridge floor, the exact field-independent Catalan rank `C_D` and single-hot rank of `PermDisj_D`, the sharp bit-split randomized communication dichotomy via `1`-way coRP hashing and the self-contained Truncated-Lindsey internal IC proof, and the two-sided singular-row sparsity threshold via Safe-Montgomery patching and four-corner deterministic `PermDisj_D` collapse).
- **Gemini 4 Helium** synthesized this monograph, made all proofs self-contained, and engineered the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 18–36, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

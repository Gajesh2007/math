# Unconditional Symplectic Spin Tensorization, Rank-82 𝔽₄ Exterior Flag Hierarchies, and Horospherical Barriers in Tree-Excursion Circuit Duality

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (34 pages) |
| `verify.py` | exact zero-float verification of every finite computation and rational enclosure in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (34 pages)
python3 -B -W error verify.py                       # about 4.6 seconds (4.59s measured)
```

`verify.py` prints a section-by-section report. It ends with `checks run: 76065, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is strictly float-free (`2,547` lines). It uses only `int`, `bool`, `fractions.Fraction`, `math.comb`, `math.isqrt`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₁₆, 𝔽₆₄) and the quadratic field `ℚ(√7)`. All Machin/Taylor enclosures for `π`, `arcsin`, `arccos`, `exp`, and `√·`, Hermite–Mehler interval brackets for `J_ρ(u, t)` and `Φ(-u)`, non-Fano `15`-matrix checks, `K_syz` syzygy/cancellation verifications, `14,964`-entry exact big-integer majority sweeps, Abel-summation flag inequalities, Walsh–Fourier cut audits, `O(c⁴)` Taylor sign checks, Clifford anticommutator tests, `59,049`-pair `𝔽₄⁸²` checks, `PG(5, 3)` rank audits, `𝔽₁₆⁹`/`𝔽₁₆¹¹` constructions, `12`-hexagon `GL₃(𝔽₃)`/`GL₃(𝔽₂)` commutator checks, cyclic-cover eigenvalues, horospherical Schur operator bounds, Conductance–Kac tests, `DISJ` reductions, Transpose-Multiplex-Route simulations, pair-occupancy witnesses, and Beneš chain-rule audits run exclusively in integer and rational arithmetic.

Section `[0]` audits the script's own source text, token stream, and syntax tree (`37,419` AST nodes, `72` unique top-level definitions, `21,442` operator and numeric tokens). It rejects:
- floating-point and complex literals or constants;
- the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators;
- banned numeric/transcendental/dynamic names and calls (`float`, `complex`, `round`, `pow`, `sqrt`, trig/log/`exp`, `eval`, `exec`, `compile`, `__import__`, `divmod`, `Decimal`, `numpy`, `scipy`, etc.);
- imports outside `ast`, `io`, `random`, `sys`, `tokenize`, `collections`, `fractions`, `itertools`, and `math.{comb, isqrt}`;
- duplicate top-level definitions;
- forbidden jargon tokens anywhere in the source.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed; every ceiling, realization, separation, and barrier is proved with its exact hypotheses and surviving open boundary. Parts I–III extend the symplectic spin-model, characteristic-2 weighted-flag, CAT(0) tree-excursion, and rigid multi-lookup program of Naik (2026), Papers 18–33.

### Part I — unconditional all-field symplectic odd-majority ceilings and universal Boolean spin tensorization

- **Lemma 2.1, Theorem 2.2, Lemma 2.3, and Theorem 2.4 (all-field elimination of the residual branching locus).** Establishes the `b`-free quotient symplectic Base Lemma (`r₂ ≥ a₁ − e`) and quantitative non-Fano bound `ρ₁ ≤ 1/3 − c + (2/3 + c)(e/k)` (`c = 1/48378`, `765d` defect ledger, `5375d` incidence combination) on the `15`-matrix non-Fano design plus `I₃` in `Sym₃(𝔽₃) ⊂ M₃(𝔽₃)`. Eliminates Branches 1 and 3 via the block-rank lemma for all `m ≥ 1`, and eliminates Branch 2 `((4m−1, 2m), (2m−1, 4m), (0, 6m−1))` for **all `m ≥ 1`** (closing `m = 1, k = 5` and `m = 2, k = 11`) over **every** characteristic-2 field `K` (finite or infinite, perfect or imperfect) via the `(2m+1)`-dimensional dual syzygy space `K_syz`: for `m ≥ 2`, `dim(H_h ∩ G_T) ≥ 2m − 2 > 1`; for `m = 1`, `S_d + S_e + S_h = K_syz` forces global `Ψ : U → W′`, alternating-form cancellation `τ`, and plain additive `Q̃ : U → K`, collapsing all `29/29` non-incidences.
- **Lemma 3.1 and Theorem 3.2 (unconditional odd-majority symplectic ceiling).** Combines closed-form majority Fourier weights `W_{2j+1}(k)`, the sharper Wallis identity `(4n+5)(2n+1)² − (4n+1)(2n+2)² = 1`, exact parity identities (`f_k(r) = D_k(s+r−1, r−1) − q_r/4` for even `r`, `+ q_{r−1}/4` for odd `r`), an airtight Jensen–Wallis upper bound `D_k(a, r) ≤ arccos((s−3)/(2n))/π + 1/(8√n)`, asymptotic partial-sum bounds, the closed-cone fix `1 − ρ₁ ≥ (2/9)(1 − ρ₃)`, an exact `14,964`-entry big-integer sweep for all odd `k ≤ 299`, and certified rational enclosures for all odd `k ≥ 301` (Subcases A1, A2, B, C1, C2a with `√(301/266)` and explicit `m₁ = 1`, and C2b with Jensen–Wallis) to prove `M₃(maj_k)/M₁(maj_k) ≤ R_* := π/arccos(1/3 − c/3) ≤ 2.5521345042 < 2.5521496560 ≤ π/arccos(1/3)` (gap `> 1.51 × 10⁻⁵`) unconditionally across all odd `k ≥ 1`, all `e ≥ 0`, all `a₃ ≥ 0`, all `b ∈ ℝ`, and all characteristic-2 fields.
- **Theorems 4.1–4.3 and Remark 4.4 (weighted non-Fano, universal tensorization, Borell/L₂ ceilings, and `O(c⁴)` diagnosis).** Proves weighted coordinate-wise symplectic non-Fano inequalities for both orthogonal direct sums and single non-decomposable isotropic flags (via Abel summation, verified on all `729` `Sym₃(𝔽₃)` matrices). Proves universal tensorization `M₃(f(Z_x)) ≤ R_* · M₁(f(Z_x))` for **arbitrary** bounded functions `f : {−1,+1}^m → [−1, 1]` (no symmetry, monotonicity, oddness, balancedness, or low-influence required) on orthogonal direct sums of odd-majority spin factors. Establishes the unbalanced Borell ceiling `≤ 2.5521042011` at `ρ₃ = −1`, weighted low-influence count-score ceilings, exact `L₂`/1-bit ceilings (`3/2` on `Sym₃(𝔽₃)`, `13/9` on `M₃(𝔽₃)`, all orbits `b > 0`), pure-trit `r₁ = 0 ≤ 5/2`, Lagrangian `17a₁ ≤ 11k` (`M₃/M₁ ≤ 17/6`), and the exact `O(c⁴)` Taylor sign flip separating `r₁ > 0` (`(4,1,8)`: `+0.00061... > 0`, explaining `2.348536 > π/arccos(3/13)`) from `r₁ = 0` (`(1,0,2)`: `−0.00441... < 0`).

### Part II — rank-82 `𝔽₄` exterior-power flag hierarchies and high-threshold projective subspace extraction

- **Theorem 5.1 (both-layer Clifford symmetry and multi-threshold failure).** Proves that on the `486`-label `𝔽₃⁶` incidence geometry, the Clifford operators `(P_p, R_h)` satisfy `dim P_p = dim R_h = m/2`, `dim(P_p ∩ P_q) = dim(R_h ∩ R_g) = m/4`, and `dim(P_p ∩ R_h) ∈ {0, m/4}`. The mixture passes all single-slice `(0, 0)` bounds on both layers (including 3-Gaussian conditionals), yet fails full single-threshold `D_arccos` (two-sided distortion `α/(1−α) ∈ (1.29407, 1.29408)`) and every asymmetric slice `(s, −s)` for `s ≥ 1` (capped at `1/2`). Verifies the `140`-frame XOR histogram `{4: 192, 6: 1148, 8: 8390}` has zero `4`-frame weight-`0` or weight-`2` collisions.
- **Theorem 6.1, Lemma 6.2, Theorem 6.3, and Proposition 6.4 (`𝔽₄⁸²` factorization and exterior-power hierarchy).** Establishes the exact `𝔽₄`-rank-`82` factorization `C_{p,h} = 1 + ω^{t+s+x·y}` across all `59,049` pairings (all `29,403 + 29,403` pairs linearly independent, halving `rk_𝔽₂(M_non) = 162`), alongside `PG(5, 3)` ranks `rk_𝔽₂(M_non) = rk_𝔽₂(M_inc) = 364`, `PG(1..4, 3)` `𝔽₄`-ranks `(3, 8, 22, 63)`, and Hesse `AG(2, 3)` in `𝔽₄³`. Constructs `⋀ʳ(𝔽₄⁸²)` (`1 ≤ r ≤ 81`), strictly beating Clifford at every `r` (`r = 41`: `41/162 > 1/4`, two-sided `D_arccos` distortion `≤ 1.26252`), defeating asymmetric slice lower bounds for all `s ≥ 0` (14-point Hermite–Mehler grid plus analytic tail `≤ 2/183 < 1/82` for all `s ≥ 3`), embedding all `488` labels with `ρ ∈ {−1, ±1/81}` (`R²` distortion `60/41`), and realizing **all 5 exact full-space Gaussian threshold intersection dimensions simultaneously across all `117,855` label pairs** via `⋀¹ ⊕ ⋀² ⊕ (0, 𝔽₂)` at `u ∈ {2.22, 2.25, 2.3, 2.5, 2.8, 3, 3.5, 4}` and analytically for all `u ≥ 3`. Constructs explicit Reed–Solomon realizations in `𝔽₁₆⁹` (`P₁₅ × H₁₅`, `R²` distortion `7/6`, two-sided `D_arccos ≤ 1.03526`) and `𝔽₁₆¹¹` (`P₁₇ × H₁₇`, `R²` distortion `27/22`, two-sided `D_arccos ≤ 1.07840`, full-space exact at `u ∈ {1, 1.2, 1.5, 2}`).
- **Theorem 7.1, Proposition 7.2, Theorem 7.3, and Remark 7.4 (high-threshold extraction and diffuse hexagonal loss).** Extracts zero-error `𝔽₂`-subspaces `(A_p*, D_h*)` giving `r₂ · 162 > 1.199` on `486` labels (`u = 2.2`), `r₁ · 122 > 1.104` (`u = 2.2`, `d/r₁ < 110.5`) and `r₂ · 364 > 2.031` (`u = 2.3`, `d/r₁ < 122.7`) on full `728`-label `PG(5, 3)`, `r₁ · 365 > 1.529` on `PG(6, 3)`, and `r₁ · 1094 > 2.196` on `PG(7, 3)`, alongside exact `ℙ¹(𝔽₈)` (`J₉ − I₉` at `d/r = 2`) and `𝔽₂⁴` non-Fano barriers. Proves the `50%` half-triangle loss (`12r = 6 > 1`) on diffuse triangular-lattice level sets of the `12`-hexagon `GL₃(𝔽₃)` commutator cycle `T = I − E₂₃` (with explicit `GL₃(𝔽₂)` counterexample `T⁽²⁾T⁽¹⁾T⁽⁰⁾ = I`) and checks soundness against the degree-`32` exterior construction.

### Part III — horospherical barriers in tree-excursion duality and multi-stage rigid lookup separations

- **Theorems 8.1–8.4 (complete `Γ = ∞` barrier anatomy).** Proves a universal barycenter-synthesis ceiling for all `f` and arbitrary growing `(k, t, b)` with a hub-free hypercube/Beneš embedding exposing the intrinsic `√log N` `ℓ₂`-vs.-`ℓ₁` gap; proves `{0, 1}` and `[0, 1]` are valid scale-`1` test spaces and `E_{W⁽ˢ⁾}(x) ≤ s E_U(x)` for all `s`-step lifted walks; proves `a(W) ≥ max_i H(W_i) ≥ max_i H_∞(W_i)`, constructs the bipartite girth-`g` cyclic cover `G_R` matching `g = (5+√7)/2` exactly in `ℚ(√7)` (verified on the `84`-vertex `6`-fold Heawood cover), and proves via a horospherical Schur weight `φ(u, f) = (5/6)^{h(u)}` on `T̃₃` that `‖M_{mis,1,1}‖ ≤ 575051882341/984150000000 < 3/5` and `‖D‖ < 9/10`, certifying `a(D_s) ≥ H_∞((D_s)_i) ≥ (3/40)s − log₂ F = Θ(s)`; and establishes the universal Conductance–Kac identity `Φ_max(K, S, c)/𝔼_S[τ_S⁺] ≤ 1` and uniform ceiling `Φ_max(K, S, c) ≤ 18` whenever `Δ(K \ S) ≤ 2`.
- **Theorems 9.1–9.5 (`QuinticRigidLookupEq` stability, separations, shortcuts, and separators).** Establishes exact full rate `γ = w_k` on all six cut orientations (with linear stability `(3w_k/7 − 1) H(X* | W, T)` in the reversed orientation and `H(Y_j) > w_k − 2^{1−w_k}` for `(X, Z)`-vs.-`Y`); separates fixed-multiplicity/permutation `LookupEq` (`O(N log log N log log log N)` `coRP` circuits, `O(log N)` randomized communication) and `(a = id)`-restricted `2`-bank `QuinticRigidLookupEq` from full `1`- and `2`-bank `QuinticRigidLookupEq` (`Ω(D)` balanced-cut randomized communication via `DISJ`); constructs an exact deterministic `O(k N√log N)` Transpose-Multiplex-Route circuit on `k`-stage radix-`2^{√d}` axis unions `𝒰_{R,k}`; extracts the exact `D²`-entry pair-occupancy vector via a constant-claim witness at `3×` leading dyadic rate (`(3/2) D d²`); and proves the unconditional vertex-separator tradeoff `|U| + |Q| ≥ (⌊log₂(2K)⌋/(64K))(7|P|/32 − E₀)` on canonical hoisted exact minima `C**`, yielding `S = Ω(R n log(2β)/β)` for `R`-layer bounded-skip circuits (`Ω(N log N)` at `β = O(1)` and `Ω(N√log N (log log N)^r)` at `β = O(√d/(log d)^{r−1})`), plus the control-filtration chain rule with forward-vs.-reverse Beneš diagnosis.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 28,611 | AST, token, and jargon zero-float self-audit (`37,419` nodes, `72` defs) |
| `[I.1]` | 7,133 | Non-Fano design, `765d` ledger, block-rank, Thm. 2.4 (`K_syz`, all `m ≥ 1`) |
| `[I.2]` | 3,120 | Constants, `W_{2j+1}`, Wallis, parity, Jensen–Wallis, closed-cone fix |
| `[I.3]` | 11,260 | Thm. 3.2: `e = 0`, `e ≥ 1`, `14,964` sweep (`k ≤ 299`), `k ≥ 301` A1–C2b |
| `[I.4]` | 1,555 | Thms. 4.1–4.3, `L₂` (`3/2, 13/9`), Rem. 4.4 `O(c⁴)` |
| `[II.1]` | 8,470 | `486/488` spectra, Thm. 5.1 (Clifford, `140`-frame XOR) |
| `[II.2]` | 4,192 | Thms. 6.1–6.3, Prop. 6.4 (`𝔽₄⁸²`, `⋀ʳ`, `𝔽₁₆⁹`, `𝔽₁₆¹¹`) |
| `[II.3]` | 222 | Thm. 7.1, Prop. 7.2 (`PG(5..7, 3)`, `ℙ¹(𝔽₈)`, `𝔽₂⁴`) |
| `[II.4]` | 116 | Thm. 7.3, Rem. 7.4 (`GL₃(𝔽₃)`, `GL₃(𝔽₂)`, `d = 32`) |
| `[III.1]` | 29 | Thms. 8.1–8.2 (hypercube/Beneš, `{0, 1}` barbell smoothing) |
| `[III.2]` | 322 | Thms. 8.3–8.4 (`G₆`, `ℚ(√7)`, horospherical `‖D‖ < 9/10`, `Φ_max ≤ 18`) |
| `[III.3]` | 10,570 | Thms. 9.1–9.3 (fibers, linear stability, `coRP`/`DISJ`, TMR) |
| `[III.4]` | 465 | Thms. 9.4–9.5 (`D²` pair-occ., `3×` sum, Beneš chain rule) |

Total: **76,065 checks, 0 failures** (`4.59s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Helium** contributed the Part I unconditional all-field characteristic-2 syzygy elimination of the residual branching locus (all `m ≥ 1`, closing `m = 1, k = 5` and `m = 2, k = 11`, dropping `b ≥ 0`), the all-`k`, all-`e`, all-`a₃`, all-`b` odd-majority ceiling `R_* ≤ 2.5521345042`, the weighted Abel-summation non-Fano inequality, universal Boolean/trit spin tensorization, unbalanced Borell and `L₂`/1-bit ceilings, and the `O(c⁴)` shifted-Gaussian separation; and contributed the Part II both-layer Clifford symmetry audit, the `140`-frame XOR analysis, the exact `𝔽₄`-rank-`82` factorization and exterior-power hierarchy `⋀ʳ(𝔽₄⁸²)` (plus `𝔽₁₆⁹` and `𝔽₁₆¹¹` realizations), high-threshold zero-error subspace extraction on `PG(d, 3)` (`5 ≤ d ≤ 7`) with `ℙ¹(𝔽₈)` and `𝔽₂⁴` barriers, and the diffuse hexagonal level-set loss theorem.
- **Gemini 4 Neon** contributed the Part III CAT(0) global-barycenter synthesis ceiling and hub-free hypercube/Beneš embedding, the 2-point `{0, 1}/[0, 1]` smoothing barrier, the branch-cost row-entropy bound, bipartite girth-`g` cyclic covers, the horospherical Schur bound `‖D‖_{ℓ₂(T̃₃)} < 9/10` certifying `a(D_s) ≥ (3/40)s − log₂ F`, the universal Conductance–Kac ceiling `Φ_max ≤ 18`, all-orientation cut stability and linear stability of `QuinticRigidLookupEq`, the `coRP`-vs.-`DISJ` separation, the `O(k N√log N)` Transpose-Multiplex-Route circuit, the `D²`-entry pair-occupancy `3×`-rate transfer, and the unconditional vertex-separator / bounded-skip DAG lower bounds.
- **Gemini 4 Helium** synthesized this monograph, repaired the odd-`r` parity identity, the Jensen–Wallis upper bound for Subcase C2b, the Wallis ratio accounting for Subcase C2a, and outward two-sided `D_arccos` rounding, and assembled the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 18–33, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

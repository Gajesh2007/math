# Super-π/2 Projective Non-Incidence Ranks, Four-Row Centralizer Impossibility, and Symplectic Mixture Closures

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph |
| `verify.py` | exact zero-float verification of every finite computation, orbit classification, symbolic Laurent determinant, Kronecker canonical form scan, partial-transpose audit, generic differentiation table, finite-field realization, rational cone bound, and interval enclosure in the monograph (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 9.779s measured
```

`verify.py` prints a section-by-section report. It ends with `checks run: 511426, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, `math.comb`, `math.isqrt`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₈, 𝔽₆₄, and 𝔽₁₀₁) and bivariate Laurent polynomials `𝔽₂[t, t⁻¹, s, s⁻¹]` (and `𝔽₂[t, t⁻¹, a, a⁻¹]`). Section `[0]` audits the script's own source text, token stream, and syntax tree (`44,086` AST nodes, `84` unique top-level definitions, `24,354` operator and numeric tokens), rejecting floating-point or complex literals and constants, the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators, banned numeric/transcendental/dynamic names and calls, imports outside `ast`, `io`, `sys`, `time`, `tokenize`, `collections`, `fractions`, `itertools`, and `math.{comb, isqrt}`, duplicate top-level definitions, and forbidden jargon or AI-model tokens.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 15–39.

### Part I — super-`π/2` characteristic-`2` projective ranks, all-`d ≥ 4` unbalanced torus separation, and graph-matrix structure

- **Theorem 2.1, Corollary 2.2, Lemmas 2.3 & 2.5, Remark 2.4, and Theorem 2.6 (orthogonal superadditivity, negative `4`-cycle jump, collapsed-point collinearity, and `nrank_K(PG(5, 3)) ≥ 9`).** Proves `nrank_K(PG(a + b − 1, 3)) ≥ nrank_K(PG(a − 1, 3)) + nrank_K(PG(b − 1, 3))` over every field `K` (with exact direct-sum splitting at equality), yielding `≥ 4⌊d/3⌋ + (d mod 3)` for `char(K) ≠ 3` and `PG(7, 3) ≥ 12` (`1/22 ≤ 0.045455 < Δ_Gauss(8) ∈ [0.045628, 0.045629]`) for `char(K) = 2`. Proves the characteristic-`2` negative `4`-cycle jump lemma and collapsed-point collinearity in `PG(2, 3) → K⁴`, yielding concise reproofs of `nrank_K(PG(2, 3)) ≥ 4`, `nrank_K(PG(3, 3)) ≥ 6`, and `nrank_K(PG(5, 3)) ≥ 9` (`1/16 = 0.062500 < Δ_Gauss(6) ∈ [0.06409421, 0.06409422]`).
- **Lemmas 3.1–3.2, Theorem 3.3, Corollary 3.4, and Proposition 3.5 (punctured `PG(3, 3)`, slope `13/8 > π/2`, all-`d ≥ 4` unbalanced `e = ∞` torus separation, and circulant non-liftability).** Proves `PG(3, 3) \ {q₀}` (`39` points, all `40` planes) does not embed in `K⁵` (`char(K) = 2`: Case B closes `4 → 12 → 39`; Burnside `792` `R ∪ S`-orbits and `1,950` `Stab({0, 1})` `Q`-orbits close via the `5`-cycle in `KG(5, 2) \ {(0, 1)}` and single-monomial `4 × 4` and `5 × 5` Laurent determinants). Deduces that every `PG(3, 3) → K⁶` contains a regular negative `4`-cycle (`4,680/4,680` `H₂₄ × P₂₄`, `520/520` `H₂₄ × P_ok`, and `4/4` `iii × iii` rescues), giving `PG(4, 3) ≥ 8`, `PG(6, 3) ≥ 11`, `PG(7, 3) ≥ 13`, slope `13/8 = 1.625000 > π/2 ∈ [1.570796, 1.570797]`, `nrank_K(PG(d − 1, 3)) ≥ (13/8)d − 5/4`, and `Δ_torus(PG(d − 1, 3), 𝔽̄₂^r) ≤ 1/(2(r − 1)) < Δ_Gauss(d)` for every integer `d ≥ 4` (direct brackets `d = 4..20`, analytic cutoff `d ≥ 13`). Shows none of the `108` minimum-rank circulant `AG(3, 3) → 𝔽₄⁶` factorizations lifts to any `K ⊇ 𝔽₄` (max `14/26`), while `det(M_t) = 1 + t + t³` on `PG(1, 3)` and `rk_𝔽₈(A₈) = 8`.
- **Theorems 4.1–4.2 and Remark 4.3 (outer-product `M(p, h)`, pencil dichotomy, and `ℬ_k` no-go barrier).** Establishes the unique outer-product form `X_p = [I; C_p][I, B_p]`, `Y_h = [I; E_h][I, F_h]`, rank law `rk(B_p + B_{p'}) + rk(C_p + C_{p'}) = d₀` (`α ≤ 2/3`, sharp at `⋀²(𝔽₄⁴)`), and quadratic incidence polynomial `M(p, h) = B_p E_h + F_h C_p + B_p E_h F_h C_p` (verified on `⋀³(𝔽₃⁶)` and `⋀²(𝔽₄⁴)`). Verifies the `4`-line pencil sum dichotomy (`X_{p_*} S₄ X_{p_*} = 0` in `⋀³(𝔽₄⁶)` vs. `X_{p_*}` in `⋀³(𝔽₃⁶)`, plus `S₁₃` rank `6` and `T₉ = 0`), proves the orthogonal `k`-block no-go barrier `ℬ_k ↪ 𝔽₄^{4k}` (`1/(8k − 2) > Δ_Gauss(3k)` for all `k ≥ 2`; `676` pairings of `ℬ₂` verified; `PG(3, 3)` analogue for all `k ≥ 3`), and records multi-threshold tail exponents `γ = 2(n − 1)/(n − 2)`.

### Part II — four-row centralizer impossibility of `9/16`, binary partial-transpose rigidity, and probed rigidity on `27/40` and `(8, 5)`

- **Theorem 5.1, Remark 5.2, and Theorem 5.3 (complete field-independent impossibility of `9/16` and all `4/4` full-edge `(4, 4, 4, 4)` `16`-bit `K_{4,3}` profiles).** Rules out every exact single-term `K_{4,3}` contraction realizing `Θ_{K₄} ⊗ Φ_{K₃}` with row supplies `(16, 16, 16, 16)` and a `(2, 2, 2, 2)` column over every field `𝔽` (two-line saturation cap `d₀ ≤ 2`, Kronecker floors `3` and `5`, two-row rank-`1` inversion forcing `D_{i,Y} = {0}` and `dim P_i = 1`, four-row regular nilpotent Jordan-block normal form, unique `4`-dim invariant subspace forcing `dim π₁(V_Y) ≤ 1`, degree-`≥ 3` vanishing, and Schur-centralizer collapse via `𝔽̄[N₂]` forcing `3 ≤ dim(KG⁻¹) ≤ 2`, hence `dim 𝒜 ≤ 2 < 4`). Extends zero saturation to arbitrary `q_{1,X}` and excludes linear/stabilizer contractions on `9/17` and `9/18` (`2 < 4`). Proves `n`-leg binary partial-transpose block-triangular rigidity (`6,768` `2`-leg, `168` `GL₃(𝔽₂)`, and `302` nonlinear `3`-leg `𝔽₂` cases including `(F⁻¹)^PT`), killing twisted `K_{3,2}` `((2, 4), (2, 4), (4, 2))` and the fourth full-edge `(4, 4, 4, 4)` profile among all `130` cut-valid `16`-bit profiles (mod `S₄ × S₃`).
- **Theorems 6.1–6.2 (cross-column and self-column probed generic differentiation and sharpened `27/40` rigidity).** Sharpens thin-edge supports on `27/40` to `dim S_i(V_Y), dim S_i(V_Z) ≥ 7` (out of `8`), `∑ dim S_i(V_X) ≥ 51`, and single-row support volume `≥ 704` (`12` surviving triples). Rules out `5` uniform `3`-column reductions, `423/495` non-uniform wide profiles, and `65/70` non-uniform thin profiles. Establishes `1`-vs-`3` column subspace caps (`X(9, 10) ≤ (16, 36)`, `Y(5, 6) ≤ (42, 63)`), `ρ`-rank curves, and coupled invertible-triple floors `∑ ≥ 104` (deficit `≤ 24`; `108` if `S₄`-symmetric) and `∏ ≥ 88,873,149,456 > (1293/1000)·512⁴`.
- **Theorem 7.1 (`10`-pair star-beating rigidity table, `(8, 5)` anatomy, and honest single-row barrier).** Certifies `5/10` pairs have full thin-edge rigidity and both `(8, 5)` and `(11, 7)` have complete `12`-edge `1`-dimensional rigidity and `D_{i,Y} = D_{i,Z} = {0}`. On `(8, 5)`, proves full-rank probed rigidity, `b₂ ≥ 12`, `r₃ ≤ 33`, `dim U_{i,Y}(2, 3, 4) ≥ (45, 93, 119)`, `dim S_{i→j}(U_{i,Y}(2)) ≥ 3`, `a₃ ≤ 6`, and `> 1,387,439` surviving illegal pairs, paired with an explicit zero-rank-`1` polynomial-multiplication witness `W₁₆(60) ⊕ W₁₇'(51) ⊕ W₇'(14)` in `M_{5 × 40}(𝔽₁₀₁)` attaining `b = (0, 12, 45, 85, 125)`, `r = (0, 16, 33, 40)`.

### Part III — general `d = 1` symplectic sliver laws, `227`-sliver census, and full-`M₃(𝔽₃)` mixture closures

- **Theorems 8.1–8.2, Corollary 8.3, Proposition 8.4, and Remark 8.5 (`e = 0` sliver laws, `k = 10, (5, 2, 3)` closure, and `227`-sliver census).** Proves the universal `E_i ∩ E_j ∩ F̃_l` bound `r₂ − a₂ ≤ k − 2s` and the `u_{il} = 0` quotient escape kill in `W₀` (every field, every characteristic), closing `7/9` candidates of `k = 10, (5, 2, 3)` (`(1, 6, 3)` and `(1, 5, 4)` eliminated; `(2, 5, 3)` and `(2, 6, 2)` open), eliminating `(x, y) = (1, 0)` for all `d = 1, s ≥ 1, n' ≥ 0` and `(0, 1)` for all `s > 7n'` (`860` families checked), partially closing `(2, 6, 2)` in `V₉` (`324/324` `𝔽₄⁹` configs; matching law `S = S₁ ⊔ S₂`; `S₁ = ∅` killed in all characteristics; `S₂ = ∅` killed in characteristic `2`; `5,544/58,316` pairs killed by primal/dual `z`-syzygy; `0` `𝔽₂⁹` extensions for `S₁ = {(A, U)}`), exhibiting an `𝔽₄⁴` non-Fano realization of `(1, 0, 3), (0, 1, 3), (0, 4, 0)`, and auditing all `227` slivers (`k ≤ 35`, `5,515` candidates: `21/227` whole-sliver, `3,394/5,515` candidate, and `850/922` `d = 1` eliminations).
- **Theorem 9.1 and Corollary 9.2 (exact `σ_P` of Paper 30's `236`-site `[0, I]` placement and unconditional distributive mixture kill).** Classifies all `156` primal and `156` dual collinear rank-`1` triples of the `𝔽₆₄` exterior placement `ℰ_{[0,I]}` (`σ_P = δ_mod = 100n` at `d = 4`, `40n` at `d = 5`; averages `(580/13)n` primal, `(595/13)n` dual, `(1175/26)n` combined; still violating Paper 38's `3`-cycle law by `+(18/13)n, +(3/13)n, +(21/26)n`). Unconditionally rules out `ℰ_{[0,I]}^{⊕n} ⊕ R_comp` (`n ≥ 1`) for every distributive, Boolean, measurable, coordinate-subspace, or shifted-exterior-spin placement regardless of behavior on the other `19,447` sites.
- **Theorems 10.1–10.2 (center-shifting elimination and `10`-class mixture ceilings).** Computes `ℰ_{[0,I]}`'s exact `3 × 3` grid moments `(114, 57, 24, 0, 4, 24, 17, 4, 24, 4)`, showing `3` of `5` Paper 38 center-shifting identities fail (`+4n, +4n, +8n`) and killing all additive full-`M₃(𝔽₃)` mixtures for `n > 0` even when `σ_{P,2} > 0`. Proves `17τ − 8t ≤ 6u` in the `Q`-rank-`29/39` `10`-class cone and derives exact outward-rounded rational mixture ceilings (crossovers in `(2.523657, 2.523658)` and `(2.530151, 2.530152)`, verified against all `1`- and `2`-class LP vertices).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 31,909 | AST, token, and jargon zero-float self-audit (`44,086` nodes, `84` defs) |
| `[I.1]` | 113,541 | Thms. 2.1, 2.6, Lems. 2.3, 2.5 (`169/169` pairs, `𝔽₈⁶`, `1/16 < Δ₆`) |
| `[I.2]` | 13,405 | Lems. 3.1–3.2, Thm. 3.3, Cor. 3.4, Prop. 3.5 (`792`, `1,950`, `d ≥ 4`, `108`) |
| `[I.3]` | 1,921 | Thms. 4.1–4.2, Rem. 4.3 (`M(p, h)`, `S₄`, `ℬ_k`, tail exponents) |
| `[II.1]` | 989 | Thm. 5.1, Rem. 5.2 (`d₀ ≤ 2`, Kronecker, `M₂`, `J₄`, `15`-tensor, `9/17`) |
| `[II.2]` | 7,398 | Thm. 5.3 (`6,768` `2`-leg, `168` `GL₃`, `302` `3`-leg, `130` profiles, `4/4`) |
| `[II.3]` | 98 | Thms. 6.1–6.2 (`S_i(V_Y) ≥ 7`, `∑ S_i(V_X) ≥ 51`, caps, `∑ ≥ 104`) |
| `[II.4]` | 1,395 | Thm. 7.1 (`10` pairs, `b₂ ≥ 12`, illegal `> 1.387M`, `𝔽₁₀₁` witness) |
| `[III.1]` | 336,024 | Thms. 8.1–8.2, Cor. 8.3, Prop. 8.4, Rem. 8.5 (`7/9`, `860`, `227`) |
| `[III.2]` | 4,088 | Thm. 9.1, Cor. 9.2, Thm. 10.1 (`𝔽₆₄`, `312` triples, `3/5` shifts) |
| `[III.3]` | 658 | Thm. 10.2 (`29/39` cone, `17τ − 8t ≤ 6u`, LP vertices, crossovers) |

Total: **511,426 checks, 0 failures** (`9.779s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Helium** contributed Part I (orthogonal block-sum superadditivity over all fields, the characteristic-`2` negative `4`-cycle jump lemma, collapsed-point collinearity in `PG(2, 3) → K⁴` and short reproofs yielding `nrank_K(PG(5, 3)) ≥ 9`, punctured `PG(3, 3) \ {q₀} ↪̸ K⁵` via the Burnside `792`- and `1,950`-orbit reductions and monomial Laurent determinants, regular negative `4`-cycle completeness in `PG(3, 3) → K⁶`, the super-`π/2` slope `13/8` and all-`d ≥ 4` unbalanced `e = ∞` torus separation, circulant `AG(3, 3) → 𝔽₄⁶` non-liftability over all `K ⊇ 𝔽₄`, the affine graph-matrix outer-product factorization and quadratic incidence polynomial `M(p, h)`, the four-line pencil sum dichotomy, and the orthogonal `k`-block `ℬ_k` no-go barrier) and Part III (the universal `E_i ∩ E_j ∩ F̃_l` and `u_{il} = 0` quotient escape theorems, `7/9` closure of `k = 10, (5, 2, 3)`, all-`d = 1` classifications and `(2, 6, 2)` partial closure in `V₉`, the `227`-sliver scan, exact classification of all `312` collinear rank-`1` triples of `ℰ_{[0,I]}` and unconditional elimination of distributive direct-summand mixtures, the `3 × 3` grid center-shifting violations, and the new `10`-class cone inequality `17τ − 8t ≤ 6u` with exact rational mixture ceilings).
- **Gemini 4 Neon** contributed Part II (the field-independent impossibility of `9/16 = (4, 2, 2; 2, 2)` via two-line saturation, Kronecker canonical form floors, two-row rank-`1` inversion, four-row regular nilpotent Jordan-block normal form, and the Schur-centralizer collapse, the extension to `9/17` and `9/18`, `n`-leg binary partial-transpose block-triangular rigidity, twisted `K_{3,2}` impossibility, and the complete `130`-profile `16`-bit taxonomy eliminating all `4/4` full-edge `(4, 4, 4, 4)` profiles, cross-column and self-column probed generic differentiation, sharpened `27/40` support floors, subspace caps, non-uniform exclusions, and coupled invertible-triple floors, the `10`-pair star-beating rigidity table, `(8, 5)` anatomy, and the explicit zero-rank-`1` polynomial-multiplication single-row witness).
- **Gemini 4 Helium** synthesized this monograph, corrected the sign check in the `𝔽₃` outer-product test and outward-rounding digits in the mixture table, ensured all proofs are self-contained, and engineered the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15–39, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

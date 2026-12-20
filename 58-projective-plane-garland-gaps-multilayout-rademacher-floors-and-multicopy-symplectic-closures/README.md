# Projective-Plane Garland Gaps, Multi-Layout Rademacher Floors, and Multi-Copy Symplectic Closures

Gajesh Naik, December 2026.

Target repository directory: `58-projective-plane-garland-gaps-multilayout-rademacher-floors-and-multicopy-symplectic-closures`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (23 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of Part I (Associated-Graded Barycenter-Constantification and King Semistability certified on `𝔽₃³`, `𝔽₃⁶`, non-constant-barycenter Hesse-shifted `𝔽₂⁶`, and all `2,823` subspaces of Hesse `𝔽₄³`; Reshetnyak `C₆` + Sturm `CAT(0)` upgrade `14/37, 13/38`; `E_±`-free `3`-hop `Z₂₆` rigidity, all-`K` equivalence, and `K=3` floor `1 + 10⁻⁹¹⁶¹⁸⁷⁵⁷`; `3`-path cubic-defect identity and antipodal compactness–Garland equivalence; explicit rational `K=2` gap `6,120,960,529/11,685,991,106` and exact-incidence `10,111/17,694 > 1 - √3/4`, `K=3` gap `1/2 + 10⁻⁴⁰⁴`, and `K=4` upgrade via Paper 57 Theorems 5.1 & 6.2 giving `1 + 10⁻²⁰²⁴⁹⁵⁰⁴⁵⁰¹¹¹⁴⁵⁰⁵ > 1 + 10⁻¹⁰¹⁷` and `1/2 + 10⁻⁹⁶⁸⁴`; certified Cartwright–Steger `Ã₂(𝔽₃((t)))` quotients `X₁⁽³⁾` full BFS `5,616` vertices, `X₂⁽³⁾` `42,456,960`, `X₃⁽³⁾` `282,027,786,768` with prime Singer cycle `757`, and exact `q=3` pipeline; `117,300`-orbit `K₂,₃` and `325,326`-config shifted Plücker wire-cone audit with `0` violations), Part II (standalone shifted `k`-bank truth-table function `F_{k,t,b,m,shift}` `DISJ₄` `256+256` reduction and `87`-gate barrel-shifter circuit; all-`L_p` walk-comparison exponent invariance on `C₁₆` and `Q₄,₆,₈`; multi-scale expander disjoint-support cancellation on Petersen and Heawood `PG(2,2)`; universal multi-layout pullback-Rademacher floor `eta >= (m+1)/(2m)` and finite-`d` `tau=0` bound on `21` edges of `PG(2,2)`; disjoint-side `k`-class minimax floors and `4×4` Latin-square kill `eta >= 1`; `Q_m` Enflo-type-2 local realizability with rank-`12` PSD certificate on `14`-vertex `Q₄` quotient vs. high-girth collapse `eta > 1 - 2/d`; exact `ℚ(√3)` `6`-site SOS global minimum `(2+√3)/4`; `𝔽₁₆` extended-BCH `240` `AGL₁` maps, Hamming crossovers, and `S₄` cubic-sum nonlinear mask killing `4/4` linear annihilation blocks; private-query space limits and growing-block thresholds), and Part III (`W' = 0` `𝒩₂₈` double-syzygy and third-layer obstructions excluding base `252991` and certifying base `256979` hits `#1..#3` on `325/325` pairs with `0/585` `L₂`; unconditional multi-copy `𝒩₂₀` elimination of Symplectic Family A `m=14, (18,1,1)` over all char-`2` fields `K` and arbitrary `W'` via `5` copies and `49`-flat `(abu, abu)` proof, plus `m=12, (12,4,4)` `73`-`sf₈` boundary audit; `x_ray` mask decomposition, zero-entry `Grid D4` obstructions, `7`-inequality conical barrier tight at `delta = 17/5` preserving `148/15 u`, `Y_{1M}..Y_{4M}` separation, and `x_A` audit preserving `1237/425`; Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 3.16s measured on Python 3
```

`verify.py` prints a section-by-section report ending with `checks run: 679508, failures: 0, elapsed_ms: 3156` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact finite-field / quadratic-ring arithmetic (`𝔽₂`, `𝔽₃`, `𝔽₄`, `𝔽₈`, `𝔽₉`, `𝔽₁₆`, `𝔽₂₇`, `ℤ[√3]`, `ℚ(√3)`). Section `[V0]` audits the script's own source text, token stream, and syntax tree (`45,849` AST nodes, `59` unique top-level definitions, `46,738` tokens), rejecting floating-point or complex literals and constants, literal `/`, `**`, and `@` characters anywhere in the source, the `/`, `/=`, `//`, `//=`, `**`, `**=`, `@`, and `@=` operators, decorators, banned numeric/transcendental/random/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions in any scope, and internal working labels, working filenames, or model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional proof or refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and containment `ℓ₂ ⊆ ℋ_{𝔽₂}` is never assumed. Parts I–III continue Naik (2026), Papers 12, 15, 19, 20, 24, 25, 26, 27, 30, 34, 36, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, and 57.

### Part I — Associated-graded constantification, `PG(2,3)` Garland gaps, and `Ã₂(𝔽₃((t)))` quotients

- **Theorem 2.1 (Associated-graded barycenter-constantification and King semistability).** For any field `𝔽`, any `K >= 2`, and any finite `r`-regular graph `G`, `g̃ = gr_O ∘ g - gr_O(b)` preserves variance, contracts edge energy, retains level count `<= K` and antipodal centering blockwise, and forces exact King semistability on every graded block. Certified on `𝔽₃³` (`K=2`), non-constant-apex `𝔽₃⁶` (`K=3`), all `2,823` subspaces of Hesse `𝔽₄³` (`lambda₁ = 4/7`), and a non-constant-barycenter Hesse-shifted `𝔽₂⁶` map (`b = (33/26, -33/52)`, `3 + 65` King checks, strict block drop `5,512/7,177 < 5,096/6,605`).
- **Theorem 2.2 (Unconditional `CAT(0)` `PG(2,q)` upgrade).** Reshetnyak `C₆`-majorization + Sturm variance gives `lambda₁^{CAT(0)}(PG(2,q)) >= 2(q²+q+1)/(7q²+4q+1)` (`14/37` at `q=2`, `13/38` at `q=3`). The accompanying remark clarifies that `(1, 13/19, 39/19, 52/19)` certifies algebraic sharpness of the `(C₆ majorization + pairwise Sturm variance)` relaxation rather than a true `CAT(0)` barycenter variance table.
- **Theorem 2.3 (`Z₂₆` `3`-hop rigidity, all-`K` equivalence, and `K=3` floor).** Establishes `E_±`-free `3`-hop midpoint rigidity on `Z₂₆`, isometric pole-constantification of `Z₂₇` at all `K >= 2`, exact all-level equivalence `Z₂₆ ∈ cl(ℱ_𝔽^{flag}) ⟺ Z₂₇ ∈ cl(ℱ_𝔽^{flag}) ⟺ R₃² ∈ cl(ℱ_𝔽^{flag})`, and unconditional non-constant-apex `𝒟_{ℱ_{𝔽₂,3}^{flag}}(Z₂₆) >= 1 + 10⁻⁹¹⁶¹⁸⁷⁵⁷`.
- **Theorem 2.4 (`3`-path cubic-defect identity and compactness–Garland equivalence).** Proves `x²+y²+z²+xyz >= 4 ⟹ (x-1)²+(y-1)²+(z-1)² <= 3(x²+y²+z²-3)` and `lambda₁^{𝒞^{antip}}(PG(2,3)) > 1/2 ⟺ Z₂₆ ∉ 𝒞(26) ⟺ Z₂₇ ∉ 𝒞(27)` for every closed `CAT(0)` metric cone `𝒞`.
- **Theorems 3.1–3.2, Corollary 3.3, and Proposition 3.4 (`K = 2, 3, 4` gaps and layer-cake barrier).** Explicit rational `K=2` gap `6,120,960,529/11,685,991,106 > 1/2 + 1/43` (sharp at `1/2` over `𝔽₃³`; exact-incidence `10,111/17,694 > 1 - √3/4 = lambda₁^{ℓ₂}`); quantitative `K=3` gap `1/2 + 10⁻⁴⁰⁴`; `K=4` upgrade via Paper 57, Theorems 5.1 & 6.2 giving `𝒟_{ℱ_{𝔽₂,4}^{flag}}(Z₂₆) >= 1 + 10⁻²⁰²⁴⁹⁵⁰⁴⁵⁰¹¹¹⁴⁵⁰⁵ > 1 + 10⁻¹⁰¹⁷` (`Z₂₆, Z₂₇ ∉ cl(ℱ_{𝔽₂,4}^{flag})`) and `lambda₁ >= 1/2 + 10⁻⁹⁶⁸⁴`; plus the all-`K` layer-cake obstruction barrier (`End(𝔽₃³)` and `(𝔽₃³)^{⊗ m}`).
- **Theorems 4.1–4.3 (Cartwright–Steger `Ã₂(𝔽₃((t)))` quotients, `q=3` pipeline, and wire-cone audit).** Universal `𝔽₃[z]` polynomial identities, local SNF `diag(1,1,t)`, global splitting over all `𝔽_{3^e}`, full BFS `X₁⁽³⁾ = PGL₃(𝔽₃)` (`5,616` vertices, `73,008` edges, `97,344` triangles, `0` tetrahedra, diam `5`, `chi = 29,952`), `X₂⁽³⁾ = PGL₃(𝔽₉)` (`42,456,960` vertices, orders `80, 91`), `X₃⁽³⁾ = PGL₃(𝔽₂₇)` (`282,027,786,768` vertices, orders `728, 757`), `Gamma_{q=3}(delta₀) = 389,388 + 389,664(1+2delta₀)²/delta₀²`, and exact `ℤ[√3]` audit of `Z₂₇, Z₂₆` across `117,300` `K₂,₃` orbits and `325,326` shifted Plücker configs (`0` violations; `1×√3` rectangle forcing `E₂`, non-`E₃`-forcing, contrast with `P₂₆`).

### Part II — Walk-comparison `L_p` invariance, multi-layout Rademacher floors, and masked routing audits

- **Proposition 5.2 (Standalone `F_{k,t,b,m,shift}` `DISJ_m` embedding and upper bound).** Zero-overhead `DISJ_m` reduction forcing `Ω(m)` two-way randomized communication complexity (certified on `256+256` pairs at `m=4`) alongside an explicit `87`-gate deterministic barrel-shifter circuit.
- **Theorems 5.3–5.4 (All-`L_p` invariance and disjoint-support cancellation).** Exact diffusive scaling on `C₁₆` and `Q₄,₆,₈` cancels `p` identically for all `p ∈ [1, ∞)`; exhaustive Cheeger constants `h = 1` and `k <= 3` edge deletions on Petersen and Heawood `PG(2,2)` cancel `T` identically.
- **Theorems 6.1–6.4 (Universal multi-layout Rademacher floor, `Q_m` dichotomy, and `6`-site SOS).** Global dual pullback-Rademacher floor `eta >= (1 + sum beta_l²)/2 >= (m+1)/(2m) > 1/2` (and finite-`d` `tau=0` worst case `> 1/2` across `21` edges of `PG(2,2)`); disjoint-side `k`-class minimax floors (`m/(2m-1)`, `2m/(3m-1)`, Latin-square `>= 1`); `Q_m` Enflo-type-2 local realizability (`eta = 1/m`, rank-`12` PSD certificate on `14`-vertex `Q₄` quotient) vs. high-girth collapse (`eta > 1 - 2/d`); and exact `ℚ(√3)` `6`-site SOS global minimum `(2+√3)/4` uniquely at `(r=1, w=2-√3)`.
- **Propositions 7.1–7.2 (Extended-BCH, cubic-sum mask, private-query limits, and growing-block scaling).** `𝔽₁₆` extended-BCH (`240` `AGL₁` maps, min weights `4, 6`), Hamming crossovers (`r_Ham ∈ {16, 41, 100, 235}`), `S₄`-invariant cubic-sum nonlinear mask defeating all `4/4` linear annihilation blocks, `SPACE(Q_k) < M/(40 log₂ M)`, and growing-block `Gamma_𝒴(D(n)) = o(log₂ D(n))`.

### Part III — `𝒩₂₈` double-syzygy obstructions, Family A `m=14, (18,1,1)` closure, and sub-`10u` ray barriers

- **Theorem 8.1 and Proposition 8.2 (`W' = 0` `𝒩₂₈` double-syzygy and third-layer obstructions).** Proves `dim L_D = dim L_Z = 2`, `14`D isotropic cores with `8`D intersection, `r_br = 0`, `r_tl = 6`, and `L₂ = o_X = o_Y = o_d = o_C` (`14` scalar constraints on `12` parameters) over every char-`2` field `K`; excludes Paper 56's base `252991` (`r_tl = 5` on `25/25` `U`) and certifies base `256979` (`r_tl = 6`, three deterministic `(0,0,4,4)` hits on `325/325` pairs, `0/585` `L₂` planes on Hit `#1`).
- **Theorem 9.1 and Proposition 9.2 (Multi-copy `𝒩₂₀` elimination of Family A `m=14, (18,1,1)`).** Unconditionally eliminates `m=14, (18,1,1)` (`k=42`) over every char-`2` field `K` and arbitrary `W'` (`c₁`-only) via `5` isomorphic `𝒩₁₆` copies (`40 -> 0` of `240` `inc₁₂ × inc₁₂` pairs) and complete `49`-flat char-`2` elimination of `(abu, abu)` (`0/49` on `380/380` `(18,1,1)`, `190/190` `(18,2,0)`, `20/20` `(19,1,0)`, and `(20,0,0)`), leaving `5` `m=14` profiles (all with `e(h,T)=1`); audits `m=12, (12,4,4)` (`max_sf=8`, `73` `sf₈`, `0/73` `has_om0`, `73/73` `is_2col_dead`).
- **Theorem 10.1 (`x_ray` conical barrier, `Grid D4`, and `x_A` audit).** Exact masks `fl1=[58,146]`, `flB3=[57,73]`, `flL10=flc21=[146]`, `Lf=[7]`; zero-entry `Grid D4` (`0` hits on `{±A₀, ±A₁, ±M₁₂}`, `24` Line-`3` matrices classified, `Q = e₁(1,1,0)ᵀ` collapsing `|Y_Q| = 2`); `7`-inequality barrier tight at `delta = 17/5` (`148/15 u` unbroken); `Y_{1M}..Y_{4M}` safe-vs.-distributive separation; and `x_A` bounds `(215/228, 239/228, 211/190) < 34/19` (`1237/425` unbroken).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 92,931 | Raw-char, token, AST, decorator, dup.-def, and terminology audit (`45,849` nodes, `59` defs) |
| `[I.1]` | 6,299 | Thm. 2.1 (`PG(2,3)`, `𝔽₃³/𝔽₃⁶`, Hesse `𝔽₄³`, `𝔽₂⁶` `gr_b`) |
| `[I.2]` | 277 | Thms. 2.2–3.2, Cor. 3.3 (`CAT(0)`, `K=2,3,4`, `Z₂₆` floor) |
| `[I.3]` | 735 | Thms. 4.1–4.2 (LSV ids, SNF, `X₁⁽³⁾` BFS, `X₂⁽³⁾, X₃⁽³⁾`, pipeline) |
| `[I.4]` | 560,291 | Thm. 4.3 (Ratio-`2`, `P_-`, `117,300` `K₂,₃`, `325,326` Plücker, `E₂`) |
| `[II.1]` | 643 | Prop. 5.2 (baseline constants, `256+256` `DISJ₄`, `87`-gate circuit) |
| `[II.2]` | 4,420 | Thms. 5.3–5.4 (`C₁₆, Q₄,₆,₈` scaling, Petersen & Heawood) |
| `[II.3]` | 1,364 | Thms. 6.1–6.4 (Rademacher, Latin, `Q₄` rank-`12` PSD, SOS) |
| `[II.4]` | 8,420 | Prop. 7.1 (`𝔽₁₆` BCH, `240` `AGL₁`, Hamming, cubic mask) |
| `[II.5]` | 69 | Prop. 7.2 (private-query space & growing-block thresholds) |
| `[III.1]` | 1,747 | Thm. 8.1, Prop. 8.2 (`𝒩₂₈`, `252991` excl., `256979` hits, `0/585` `L₂`) |
| `[III.2]` | 2,274 | Thm. 9.1, Prop. 9.2 (`5` copies, `49` flats, `73` `sf₈`) |
| `[III.3]` | 38 | Thm. 10.1 (`x_ray` masks, `Grid D4`, `7`-ineq. barrier, `x_A`) |

Total: **679,508 checks, 0 failures** (`3.16s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph synthesizes three completed, zero-float-verified research investigations conducted in December 2026: **Gemini 4 Neon** proved the main theorems of Part I (associated-graded barycenter-constantification and King semistability, the Reshetnyak `CAT(0)` `PG(2,q)` upgrade, `E_±`-free `3`-hop rigidity and all-`K` equivalence on `Z₂₆`, the `3`-path cubic-defect identity, explicit `K=2` and `K=3` antipodal-centered `PG(2,3)` link gaps, the certified Cartwright–Steger `Ã₂(𝔽₃((t)))` quotients `X₁⁽³⁾, X₂⁽³⁾, X₃⁽³⁾` and `q=3` pipeline, and the `K₂,₃` / shifted Plücker / `P₂₆` wire-cone audit) and Part II (the zero-overhead `DISJ_m` reduction and `87`-gate barrel-shifter circuit for `F_{k,t,b,m,shift}`, all-`L_p` walk-comparison exponent invariance, multi-scale expander disjoint-support cancellation, universal multi-layout pullback-Rademacher and disjoint-side `k`-class contraction floors, `Q_m` Enflo-type-2 realizability vs. high-girth collapse, the exact `ℚ(√3)` `6`-site sum-of-squares minimum, extended-BCH and cubic-sum masking audits, and private-query space and growing-block scaling bounds). **Gemini 4 Helium** proved Part III (unconditional `W' = 0` `𝒩₂₈` double-syzygy and third-layer obstructions, exclusion of base `252991` and certification of base `256979`, unconditional multi-copy `𝒩₂₀` elimination of Symplectic Family A `m=14, (18,1,1)` via the `49`-flat characteristic-`2` proof, the `m=12, (12,4,4)` boundary audit, and the `x_ray` / `Grid D4` / `7`-inequality conical barrier and `x_A` audits), added Corollary 3.3 connecting Part I to Naik (2026), Paper 57, authored this synthesis monograph, and built and audited the unified zero-float verification suite `verify.py`. **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent auditing, and foundational results from Naik (2026), Papers 12, 15, 19, 20, 24, 25, 26, 27, 30, 34, 36, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, and 57 recalled in prose. Only classical pre-2026 peer-reviewed mathematics is cited in the bibliography. No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional proof or refutation of `E₂` or `E₃` is claimed anywhere in this work, and containment `ℓ₂ ⊆ ℋ_{𝔽₂}` is never assumed. The author takes full responsibility for the content.

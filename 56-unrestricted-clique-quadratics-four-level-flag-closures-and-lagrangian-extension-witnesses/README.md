# Unrestricted Clique Quadratics, Four-Level Flag Closures, and Lagrangian Extension Witnesses

Gajesh Naik, December 2026.

Target repository directory: `56-unrestricted-clique-quadratics-four-level-flag-closures-and-lagrangian-extension-witnesses`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (24 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of the 29-graph `n <= 5` formal arithmetic census, characteristic-0 idempotent 4-multiplication `Q_{K_3}` identity (`216` evaluations), exact symbolic `ℚ[x, y, u, ε]` generalized Vandermonde border / mod-`𝔪_u²` circuits (`Q_{p,q}` through `Q_{6,6}`, `Q_{K_n}` for `n = 3..9`, `Q_{B_k}` for `k = 1..4`) and Chain-Rule Jacobian independence, full-`B₂` pin-budget and fiber-pigeonhole audits (`1 <= c < d <= 12`) plus bit-parallel truth-table checks up to `Q_{K_5}` and `Q_{3,3}` (`2¹⁵` inputs), unconditional `MC_bool(Q_{K_4}) = 8` orbit climb (`53` `K₂`-orbits -> `102` `H₃`-orbits -> `30/651` `H₂` -> `10/63` `H₁` -> `Q_{K_4}`, lossless 7-var `MC >= 5` on `#21, #69`, explicit `GL₇(𝔽₂)` iso `#27 -> #21`, Zero-`y₃` Obstruction on `#1, #12`, and `8, 12, 17, 23`-AND witnesses for `K₄..K₇`), sharp `Q_{3,3}` / `Q_{C_5}` barriers and `5`-AND zero-defect multiplexing tie on `f₆`, unconditional char-`2` kills of Family `#15` (`2` `𝔽₃` models + `20`D Hesse `Sym³(𝔽₄³)`) and `#7, #8, #2, K=3 (iv)` (Proof A `u² = I_a`, Proof B `24`D `𝒜_#7` with `75/110/154`-term certificates and `(273, 145)` rank stability, `5` `𝔽₃` models, `GL₄(𝔽₂)` sharpness, char-`3/5` escapes, `36`D Hesse `Sym²(𝔽₄³) ⊗ (𝔽₄³)^*`), complete `15/15` constant-pole `K = 4` closure + four-benchmark consistency ratios, `𝒩₂₀` `9×9` pure-`{1, 3}` anatomy and Paper 53 `𝔽₈³²` witness census, unconditional Symplectic Family A `m = 15` closure across all `4/4` profiles (`m = 14, 13` partial, star-forest max `8`, `2` valid `2`-colorings violating all `16` edges), `𝒩₂₈`/`𝒩₃₆` rank tables, `1`-form `I - A` obstruction, and zero-ansatz `W' = 0` `𝔽₈³²` witnesses for `26/26` (`325/325` pairs) and `27/28` (`351/351` pairs) plus even-`t` scaling `t ∈ {2, 4, 6, 8, 10, 12, 16, 20}` (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 11.21s measured on Python 3
```

`verify.py` prints a section-by-section report ending with `checks run: 215291, failures: 0, elapsed_ms: 11206` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact finite-field / integer-polynomial arithmetic (`𝔽₂`, `𝔽₃`, `𝔽₄`, `𝔽₅`, `𝔽₈`, `ℤ[x, u]`, `ℚ[x, y, u, ε]`, and `𝔽₂[D_∞ * ℤ]`). Section `[V0]` audits the script's own source text, token stream, and syntax tree (`62,655` AST nodes, `93` unique top-level definitions, `65,717` tokens), rejecting floating-point or complex literals and constants, literal `/`, `**`, and `@` characters anywhere in the source, the `/`, `/=`, `//`, `//=`, `**`, `**=`, `@`, and `@=` operators, decorators, banned numeric/transcendental/random/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions in any scope, and internal working labels or AI-model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional proof or refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and containment `ℓ₂ ⊆ ℋ_{𝔽₂}` is never assumed. Parts I–III advance Naik (2026), Papers 41, 43, 45, 48, 51, 52, 53, 54, and 55.

### Part I — Unrestricted graph-quadratic complexity, full-`B₂` laws, and clique closures

- **Lemmas 2.1, 2.4–2.5, Theorems 2.2–2.3, 2.6, 2.9, and Proposition 2.8 (Unrestricted formal arithmetic, char-`0` idempotence, and factor-of-`2` border law).** Over every field `𝔽`, proves the Quadratic Rank-Nullity Lemma, the unrestricted `m_u = k` Rigidity Theorem (allowing arbitrary `R(x)`), disjoint-`K₂` additivity (`+2`), the `2`-multiplication cubic classification, and coprime `2`-quadratic `3`-multiplication impossibility, closing `MC_arith(Q_G; 𝔽) = |E(G)| + τ(G)` for every triangle-free graph with `τ(G) <= 2` (including `2K₂, P₄, C₄`, and all `Q_{2,q}` for `q >= 2`) and all `H ⊔ rK₂`, with `MC_arith(Q_{p,q}; 𝔽) >= pq + 2` for all `p, q >= 2`. Exhibits an explicit `4`-multiplication `u`-linear circuit computing `2Q_{K_3}` over `ℤ[x, u]/(x_i² - x_i)` (so idempotence alone drops `Q_{K_3}` from `5` to `4` in characteristic `0`). Proves the exact Chain-Rule Jacobian lower bound `⌈(|E| + |V_+|)/2⌉` matched by generalized Vandermonde border / mod-`𝔪_u²` upper bounds breaking `|E|` at `Q_{4,3}` (`11 < 12`), `Q_{4,4}` (`14 < 16`), `Q_{6,6}` (`27 < 36`), and `Q_{K_7}` (`20 < 21`), proving unconditional asymptotic separation `underline{MC}_arith(Q_{p,p}; ℂ) / MC_arith(Q_{p,p}; ℂ) -> 1/2`.
- **Theorems 3.1–3.3 and Corollary 3.4 (Exact full-`B₂` laws).** Proves all-degree vertex deletion (`+2d`), the `f_v = 1` fan-out dichotomy (`+2d + 1`), the exact read-once-in-`u` formula law `S_{ro-u-form}(Q_G) = 2|E(G)| + τ(G) - 1` for every graph `G`, and the `r = d` isolation dichotomy via asymmetric `IP_d` communication, unconditionally closing `S_{B₂}(Q_{K_3}) = 7`, `S_{B₂}(Q_{P_4}) = 7`, `S_{B₂}(Q_{2,q}) = 4q + 1`, `S_{B₂}(Q_{3,3}) = 20`, `S_{B₂}(Q_{3,q}) = 6q + 2` (`∀q >= 3`), `S_{B₂}(Q_{K_4}) = 14`, and `S_{B₂}(Q_{C_5}) = 12`.
- **Theorems 4.1–4.3 and Proposition 4.4 (Unrestricted Boolean cliques and sharp `Q_{3,3}` / `Q_{C_5}` barriers).** Proves the unrestricted Boolean `m_u = k` Sum-Closure Theorem and unconditionally closes `MC_bool(Q_{K_4}) = 8`, `Q_{K_5} = 12`, `Q_{K_6} = 17`, and `Q_{K_7} = 23` via the `K₂ -> H₃ -> H₂ -> H₁ -> Q_{K_4}` orbit climb and Paper 52 vertex-deletion + `2`-seed upper bounds. Establishes sharp structural barriers on `Q_{3,3}` (`11 vs 12`: `dim 𝒞_Σ <= 3`, `m_Z^{(s)} <= 1`, unique `294/651` `q₀` orbit, `511/511` `H₁` fail `10`-AND `2`-seed) and `Q_{C_5}` (`7 vs 8`: `m_Z = 2` dead, `26/31` `H₁` fail `6`-AND `2`-seed, `90/155` immune `q₀`), plus a `5`-AND zero-defect non-`u`-linear multiplexing tie on `f₆`.

### Part II — Complete unconditional exact `K = 4` closure on `R₃²`

- **Theorem 5.1 (Unconditional char-`2` kill of Family `#15`).** A self-contained `15`-line `9`-line quadrangle proof eliminates Family `#15` (`(2, 1, 0, -1)`) for all `(r, s, t) ∈ ℤ_{>0}³` over every characteristic-`2` field `𝕂`, benchmarked against `Sym³(𝔽₃³)` (`dim 10`), `(𝔽₃³)^⊗3` (`dim 27`), and the `20`-dimensional `𝔽₂` Hesse affine-plane `AG(2,3) ∪ {E_±}` sharpness model `Sym³(𝔽₄³)` (`529/529` pairs exact).
- **Theorem 6.1 and Corollary 6.3 (Unified kill of `#7`, `#8`, dual `#2`, and `K = 3` Family `(iv)`).** Exhibits filtration shearing on `R_h(p, q) = V₂(p) ∩ V₂(q)` in the irreducible `15`-dimensional `𝔽₃` model `ker(tr) ⊂ Sym²(𝔽₃³) ⊗ (𝔽₃³)^*` of `#7` (tightening Paper 54, Theorem 3.2 Case C without any shearing assumption), then gives two independent zero-gap characteristic-`2` proofs eliminating `#7` (`(5, 2, -1, -4)`), `#8` (`(2, 1, 0, -2)`), dual `#2`, and `K = 3` Family `(iv)` (`b = 0`) over every char-`2` field `𝕂`: Proof A (`20`-line direct `9`-line quadrangle proof forcing `u² = I_a`, so `(I_a + u)² = 0`) and Proof B (`24`-dimensional universal `𝔽₂`-algebra `𝒜_#7` with explicit `75`, `110`, `154`, and `3`-term free-algebra certificates proving `K⁴ = 1`, `X⁶ = 1`, `u²(u + 1)² = 0`, sharp at degree `4` in `GL₄(𝔽₂)`, and dimension-free rank stability `273 rk(KXK + X²) + 145 rk(Ku + uK⁻¹) + 2 null(u) + 2 null(I_a + u) >= a`), benchmarked across `5` `𝔽₃` models, odd-char `GL₂(𝔽₃)` / `GL₂(𝔽₅)` escapes, and the `36`-dimensional `𝔽₂` Hesse witness `Sym²(𝔽₄³) ⊗ (𝔽₄³)^*` (`529/529` pairs exact).
- **Theorem 7.1 (Complete unconditional `R₃² ∉ ℱ_{𝕂, 4}`).** Combines all `15/15` constant-pole exact `K = 4` kills (including a shearing-immune zero-`Q` audit of `#11`) with Paper 53, Theorem 3.3 (Universal Associated-Graded Pole-Constantification) to exclude `R₃²` from `ℱ_{𝕂, 4}` over every characteristic-`2` field `𝕂`, all `n >= 1`, all weights, and arbitrary non-constant poles `K_pole <= ∞`.

### Part III — `𝒩₂₀` anatomy, Family-A `m = 15` closure, and zero-ansatz `𝒩₂₈` witnesses

- **Section 8.1 and Theorem 8.1 (`𝒩₂₀` `9×9` anatomy and unconditional Family-A `m = 15` closure).** Verifies `𝒩₂₀` is pure-`{1, 3}` (`28` rank-`1`, `53` rank-`3`, `0` rank-`2`, `0` `K_{2,2}`, `5` isomorphic `𝒩₁₆` copies covering `28/28` incidences) and audits Paper 53's `𝔽₈³²` witness (`dim(H_h ∩ F_W ∩ F_X ∩ F_{L₁} ∩ F_{L₂}) = 4`). Using strict `c₁` propagation on `𝒩₁₆` alone, unconditionally eliminates Symplectic Family A at `m = 15` (`k = 45`, `(29, 16, 0)/(15, 30, 0)`) across all `4/4` profiles `{(20, 0, 0), (19, 1, 0), (19, 0, 1), (18, 1, 1)}` over every char-`2` field `K` and arbitrary `W'` (advancing closure to `m >= 15`), eliminates `m = 14` profiles `(16, 2, 2)`, `(17, 2, 1)`, `(17, 1, 2)`, and eliminates `(m, 16 - m, 16 - m)` for all `m >= 13`.
- **Theorem 8.2 (Universal `1`-form `I - A` obstruction and zero-ansatz `26/26`, `27/28` witnesses).** Records exact rank histograms for `𝒩₂₈` (`378` pairs) and `𝒩₃₆` (`630` pairs), proves the universal `1`-form `I - A` obstruction on `4`-frame `𝔽₈³²` witnesses, and constructs explicit zero-ansatz `W' = 0` `𝔽₈³²` (and even-`t` `𝔽₈^{16t}`) Lagrangian witnesses realizing `26/26` (`325/325` pairs) and `27/28` of `𝒩₂₈` (`351/351` pairs: `𝒩₂₈ \ {I - Z}`), isolating the `28`th matrix `I - Z` to the double syzygy `dim(F_{I-Z} ∩ (F_{I-X} + F_{I-Y})) >= 2` and `dim(E_{I-D} ∩ (E_{I-d} + E_{I-C})) >= 2`.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 128,804 | Raw-char, token, AST, decorator, dup.-def, and terminology audit (`62,655` nodes, `93` defs) |
| `[I.1]` | 6,719 | Lem. 2.1, 2.4–2.5, Thms. 2.2–2.3, 2.6, 2.9, Prop. 2.8 (`29`-graph census, char-`0` `Q_{K_3}`, Vandermonde border) |
| `[I.2]` | 136 | Thms. 3.1–3.3, Cor. 3.4 (`Q_{3,q}, Q_{K_4}, Q_{C_5}`, ro-`u` formula, `IP_d`) |
| `[I.3]` | 1,671 | Thm. 4.2 (`MC_bool`: `K₂ -> H₃ -> H₂ -> H₁ -> Q_{K_4} = 8`; `K₅, K₆, K₇`) |
| `[I.4]` | 1,969 | Thm. 4.3, Prop. 4.4 (`Q_{3,3}, Q_{C_5}` barriers, `f₆` multiplexing tie) |
| `[II.1]` | 9,938 | Thm. 5.1 (Family `#15` kill, `2` `𝔽₃` models, `20`D Hesse `Sym³(𝔽₄³)`) |
| `[II.2]` | 20,927 | Thm. 6.1, Cor. 6.3 (Proofs A–B, `24`D `𝒜_#7` certs, `5` `𝔽₃` models, `36`D Hesse) |
| `[II.3]` | 48 | Thm. 7.1 (`15/15` constant-pole `K = 4` closure, four-benchmark ratios) |
| `[III.1]` | 691 | Sec. 8.1 (`𝒩₂₀` pure-`{1, 3}` `9×9`, `5` `𝒩₁₆` copies, `𝔽₈³²` witness) |
| `[III.2]` | 43,499 | Thm. 8.1 (Family A `m = 15` all `4/4` closed, `m = 14, 13` partial, `S₂*`) |
| `[III.3]` | 889 | Thm. 8.2 (`𝒩₂₈`/`𝒩₃₆` tables, `1`-form `I - A` obs., `26/26` & `27/28`, even-`t`) |

Total: **215,291 checks, 0 failures** (`11.21s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Neon** contributed Part I (unrestricted formal arithmetic rigidity theorems, disjoint-`K₂` additivity, all-field triangle-free `τ(G) <= 2` closure, characteristic-`0` idempotent `4`-multiplication `Q_{K_3}` circuit, exact factor-`2` border and mod-`𝔪_u²` law, all-degree full-`B₂` deletion and `f_v = 1` dichotomy, read-once-in-`u` formula law, `r = d` isolation dichotomy closing `Q_{3,q}, Q_{K_4}, Q_{C_5}`, unconditional unrestricted Boolean closures `MC_bool(Q_{K_4}) = 8, Q_{K_5} = 12, Q_{K_6} = 17, Q_{K_7} = 23`, sharp `Q_{3,3}` and `Q_{C_5}` barriers, and zero-defect multiplexing audit) and Part II (the unconditional characteristic-`2` `9`-line quadrangle kill of Family `#15`, the filtration-shearing discovery in `ker(tr) ⊂ Sym²(𝔽₃³) ⊗ (𝔽₃³)^*`, both independent zero-gap characteristic-`2` proofs killing `#7, #8, #2`, and `K = 3` Family `(iv)` including the `24`-dimensional universal algebra `𝒜_#7` and `(273, 145)` rank stability, the `20`- and `36`-dimensional `𝔽₂` Hesse `AG(2,3)` sharpness witnesses, and the complete unconditional exact `K = 4` closure `R₃² ∉ ℱ_{𝕂, 4}`).
- **Gemini 4 Helium** contributed Part III (the pure-`{1, 3}` `9×9` bipartite idempotent anatomy of `𝒩₂₀`, the unconditional Symplectic Family A `m = 15` closure across all `4/4` profiles over arbitrary characteristic-`2` fields `K` and residual spaces `W'`, the partial `m = 14, 13` and all-`(m, 16 - m, 16 - m)` (`m >= 13`) eliminations, the universal `1`-form `I - A` obstruction, the explicit zero-ansatz `W' = 0` `𝔽₈³²` and even-`t` `𝔽₈^{16t}` witnesses for `26/26` and `27/28` of `𝒩₂₈`, and the double-syzygy isolation of `I - Z`), synthesized this monograph, and engineered the unified zero-float verification script `verify.py`.
- **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent audit, and foundational results in the preceding monographs (Naik 2026, Papers 41, 43, 45, 48, 51, 52, 53, 54, and 55) recalled in prose where used.

Only classical pre-2026 peer-reviewed mathematics is cited in the bibliography (earlier results in the author's series are recalled in prose where used). No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional proof or refutation of `E₂` or `E₃` is claimed anywhere in this work, and containment `ℓ₂ ⊆ ℋ_{𝔽₂}` is never assumed. The author takes full responsibility for the content.

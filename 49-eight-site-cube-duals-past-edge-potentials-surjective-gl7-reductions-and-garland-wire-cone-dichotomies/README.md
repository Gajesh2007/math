# Eight-Site Cube Duals Past Edge Potentials, Surjective $\mathrm{GL}_7(\mathbb{F}_2)$ Reductions, and Garland Wire-Cone Dichotomies

Gajesh Naik, December 2026.

Target repository directory: `49-eight-site-cube-duals-past-edge-potentials-surjective-gl7-reductions-and-garland-wire-cone-dichotomies`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (23 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of every five-site fold bound (`liminf d/n >= 43/100`), eight-site `Q₃` cube-topology dual (`112 -> 97 -> 89`), Jordan–Hölder irreducibility (`r <= 11`, `r = 12`), `GL₇(𝔽₂)` two-class reduction and surjectivity inputs, `Q_{a,6} + ⟨m^{2,4,6,12}⟩` and mixed `3/6` Todd–Coxeter closures, pure span-floor reformulation, universal characteristic-`2` `(1/6, 0)` elimination (`ε_i <= 41/252`), `End(V)` non-collapse, five core characteristic-`2` product kills, seven sanity-filter checks, metric trees in `ℱ_𝔽₂`, `Cone(G, 2π/g)` separation and saturation, `C₄` simultaneous-diagonal dichotomy and `C₄((2,2),(2,2))` analysis, `ℝ`-tree spectral-gap identity, Garland–barycenter contraction, `PG(2, q)` zero-gap wall, `π₁ = 1` rigidity, and `log₂ M` bootstrap algebra (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 16.03s measured on Python 3
```

`verify.py` prints a section-by-section report ending with `checks run: 321520, failures: 0` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact arithmetic over finite fields (`𝔽₂`, `𝔽₃`, `𝔽₈`, `𝔽₆₄`) and quadratic fields `ℚ(√D)` (`D ∈ {2, 3, 5, 6}`). Section `[V0]` audits the script's own source text, token stream, and syntax tree (`107,470` AST nodes, `78` unique top-level definitions, `129,657` tokens), rejecting floating-point or complex literals and constants, the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators, literal `@` characters anywhere in the file, decorators, banned numeric/transcendental/random/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions in any scope, and internal working labels or AI-model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 15, 19, 24, 25, 32, 41, and 45–48.

### Part I — Eight-site cube duals past `G₁₄` and five-site fold bounds past `3/7`

- **Theorem 2.1 (exact `Q₃ = K_{4,4} \ M` refutation to `d_max <= 89`, breaking `G₁₄`).** Combines `Aut(Q₃)`-reduced coarse edge-potential pruning (`W_y` plus critical tightened keys) with box-specific `12`-edge Farkas potentials `f[12][8]` (checked over all full unordered triples `(n₀, n₁, n₂) ∈ {1..7}³`) and an exact `O(65)` upper-concave-hull plus jump-compressed `n_h`-copy dynamic program (`hull_dp_ub`). Shatters Paper 46's `14`-vertex edge-potential barrier `G₁₄` (`752/7 ≈ 107.43`) via two rounds (`112 -> 97`, `tight = 113`, `13` survivors; `97 -> 89`, `tight = 242`, `108` survivors; sole split box `(0,2,8,8 | 8,10,0,2)` closed across all `4` sub-boxes with `0` survivors). Corollaries: `v_max <= 5`, `CAP_C_LE[89] = 261`, `min(max_A d, max_B d) <= 89`, `max_A d + max_B d <= 178`, and all eight ranks `>= 423/512`. (`d_min <= 24` and `∑ d_v <= 468` unchanged; `d_max <= 85` and `T = 0` open.)
- **Theorem 3.1 (five-site `I_n tr(XYZ)` asymptotic floor `liminf d/n >= 43/100 = 0.430`).** Replaces Paper 46's `3/7` `M(q)` barrier with a uniform `4/9` Path I + Path II theorem (verified over all `67` padded subintervals of `[0, 1/3]` plus `[1/3, x]` for both `q_eff = 4301/10000` and `u_cut = 440/1000 < 4/9`), paired with two-pass fixpoint propagation (`build_cv_w1_v2`), exact closed-form `t_lo` quadratic feasibility (`make_etlo`, `bal_tlo`, `p_pole_tlo`), sound box-local Regime 3 (`r3_vc_sound`, true denominator `1 - y₁`, `N₀ = 10^{18}`, `m >= 60`, `vc_min = 143`), and a gaplessly padded `145`-leaf Regime 4 split tree (`129` `tlo`, `16` `make_e_fast`). Strictly clears `3/7 ≈ 0.42857`. (`m = 9: d >= 219` and `m = 13: d >= 3,521` cited unchanged from Paper 46.)

### Part II — Surjective `GL₇(𝔽₂)` reductions, `Q_{a,6} + ⟨m^{2k}⟩` closures, and span-floor eliminations

- **Theorems 4.1–4.2 (Jordan–Hölder irreducibility for `r <= 11`, `r = 12` `(6, 6)` structure, and unconditional `GL₇(𝔽₂)` surjectivity).** Proves every `Γ + GOOD` representation in `GL_r(𝔽₂)` is irreducible over `𝔽₂` for `r ∈ {7, 8, 9, 10, 11}` (and absolutely irreducible over `𝔽̄₂` for prime `r ∈ {7, 11}`), and every reducible `r = 12` representation splits as `(6, 6)` and factors through `Q_{a,6} + ⟨b⁶⟩` (with `(C₁, C₁)` obeying `m¹² = I`). Reduces `GL₇(𝔽₂) = PSL₇(2)` (order `163,849,992,929,280`) to two mutually inverse mixed-order `GOOD` classes `C₁, C₂ = C₁⁻¹` (`ord(m) = 42`, `|C(m)| = 84`, class size `1,950,595,153,920`, semisimple `z₀ = m²` of odd order `21`, `rk(m²¹ + I₇) = 2`), proves palindromic `charpoly(a)` divisible by `x + 1`, and deduces `ρ(Γ) = ρ(Γ₀) = GL₇(𝔽₂)` via the maximal-subgroup classification of `PSL₇(2)`.
- **Lemma 4.3, Theorem 4.4, and Remark 4.5 (all-`r` kill of `Q_{a,6} + ⟨m^{2k}⟩` for `k = 1..13` and mixed `3/6` families).** Proves the normal `2`-subgroup fixed-point reduction (`V^P ≠ {0}` preserving `GOOD` and `S = 0`) and eliminates `Q_{a,6} + ⟨m^{2k}⟩` for all `k = 1..13` (odd `k`: `P ≅ C₂²` central, `|G| = 4|Q_{2k}|`; even `k`: `P ≅ D₄ ◁ G`, `|G| = 8|Q_{2k}|`, killing Paper 48's open `Q_{a,6} + ⟨m¹²⟩` of order `5,184`, `nc = 317,514`) plus `b³ + a⁶ + m^{2k}` (`k = 1..10`), `a³ + b⁶ + m^{2k}` (`k = 1..7`), and `a³ + f⁶ + m^{2k}` (`k = 1..7`). Larger coset tables beyond the pure-Python `verify.py` range are transparently documented as certified by an auxiliary C enumerator (Remark 4.5, analogous to Paper 47, Remark 7.7 and Paper 48, Remark 4.3 — not shipped in this four-file package).
- **Theorems 5.1–5.2, Lemma 5.3, Theorem 5.4, and Remark 5.5 (span-floor form, `(1/6, 0)` kill, and five product kills).** Reformulates Paper 48, Theorem 5.1(3) as `s̄_{pt,i} + s̄_{ln,i} <= 1 + 4ῑ_i`; eliminates `(ε_i = 1/6, ῑ_i = 0)` universally in characteristic `2` with stability `ε_i <= 41/252 < 1/6` (contrasting with `𝔽₃³ ⊕ (𝔽₃³)*` in characteristic `3`); proves the `End(V)` non-collapse lemma via Paper 15, Theorem A; and eliminates `𝔰𝔩₇(𝔽₆₄)^{⊗2}`, `End(𝔽₆₄⁷)^{⊗2}`, `𝔰𝔩₇(𝔽₆₄) ⊗ (𝔽₆₄⁷ ⊕ (𝔽₆₄⁷)*)`, `(𝔽₆₄⁷ ⊕ (𝔽₆₄⁷)*)^{⊗2}`, and `𝔰𝔩₇(𝔽₆₄) ⊗ ⋀²(𝔽₈⁴)` (both score conventions) for all `m >= 1` and all non-equivariant `𝔽₂`-linear middle layers, passing all seven sanity-filter checks.

### Part III — Binary-wire cone separation, `C₄` diagonal dichotomy, and Garland wire-cone rigidity

- **Definition 6.1 and Theorems 6.2–6.4 (weighted metric trees, real-tree collapse under `¬E₂`, and cone separation).** Proves scale-`1` admissibility of every finite weighted metric tree `(T, w)` with `∑ w_e <= 1` in `ℱ_𝔽₂` (via Naslund partition-rank induction and Behrend `m`-cycle broadcast along `P_{xy}`-anchored DFS tours, plus `3`-star unscaled gluing failure at `c = 1/2`); proves exact real-tree collapse `¬E₂ ⇔ ℱ̄_𝔽₂ = {complete ℝ-trees}`, `ℓ₂`-product non-closure, universal girth-`g >= 4` Buneman defects, and `Ω(log₂ M)` distortion of `Cone(G_M, 2π/g)` under `¬E₂`; and establishes zero-violation status of `Cone(G, 2π/g)` under `E₂` (`3`-Helly, `Star_m ×_{ℓ₂} Star_m` isometry, exact tangent saturation `= 1`, and Berg–Nikolaev `5 > 4` vs. exact `4 <= 4` on `3`-star).
- **Theorems 7.1–7.2 (exact `C₄` simultaneous-diagonal dichotomy and `C₄((2,2),(2,2))`).** Proves the zero-gap dichotomy `c_diag^* ∈ {2, 2√2}` (`2√2 ⇔ E₂`, `2 ⇔ ¬E₂`) with stabilization on `(0, 1/2]`, exact `min(2, 2c)` under `¬E₂`, and unconditional strict sub-optimality `g_{C₄,c} < min(2, 2√2 c)` on `(1/2, 1)` via submodular box tiling (`n = 4` kills `c = 1/√2` via `98 > 64`). Certifies no exact `k = 1` realization of `C₄((2,2),(2,2))` over `𝔽₂` (all `18,496` pairs) alongside an explicit `(n + 1)`-term ordinary `𝔽₂` Laurent extraction of cost `4c`.
- **Theorems 8.1–8.3 (`ℝ`-tree gap identity, Garland–barycenter contraction, and `log₂ M` bootstrap dichotomy).** Proves `λ₁^{ℝ-tree}(G) = λ₁^{ℓ₂}(G)` and `γ_{ℝ-tree}(G) <= 2γ_ℝ(G)` via the Planar Polygon Lemma (so `¬E₂` yields `Γ < ∞` on classical degree-`4` expanders); proves universal `CAT(0)` Garland–barycenter contraction `λ₁^{𝒞}(L) > 1/2 ⇒ γ_{𝒞}(X^{(1)}) <= 2λ₁/(√(2λ₁) − 1)² < ∞`, the exact `PG(2, q)` zero-gap wall (`λ₁^{ℓ₂} = 1 − √q/(q+1) > 1/2` vs. `λ₁^{Cone} = 1/2`), and positive-gap `π₁ = 1` rigidity; and proves the universal `log₂ M` bootstrap dichotomy reducing `Γ < ∞` on `ℱ̄_𝔽₂` (absent Hadamard expanders) to three explicit finite-comparison criteria.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 179,237 | AST, token, character, decorator, dup.-def, and terminology audit (`107,470` nodes, `78` defs) |
| `[I.1]` | 4,188 | Thm. 3.1 (`make_etlo`, `bal_tlo`, `kr_valid_rc_int`, `build_cv_w1_v2`, `OI_int_S` regressions) |
| `[I.2]` | 1,065 | Thm. 3.1 (`liminf d/n >= 43/100`, `4/9` Path I/II, `N₀ = 10^{18}`, `145`-leaf R4 cover) |
| `[I.3]` | 22,457 | Thm. 2.1 (`G₁₄ = 752/7`, `hull_dp_ub`, sound `get_md`, rounds `112 -> 97 -> 89`, `0` survivors) |
| `[II.1]` | 103,492 | Thms. 4.1–4.2, 4.4 (JH `r <= 11`, `r = 12`, `GL₇(𝔽₂)`, `Q_{a,6} + m^{2,4,6,12}`, mixed `3/6`) |
| `[II.2]` | 270 | Thms. 5.1–5.2, 5.4, Lem. 5.3 (`41/252`, `5` product kills, `7` sanity checks) |
| `[III.1]` | 4,573 | Thm. 6.2 (Naslund RREF, Flanders, Behrend `m = 3, 4, 5`, DFS tours, `3`-star) |
| `[III.2]` | 206 | Thms. 6.3–6.4 (`ℚ(√{2,3,5})` cones, Buneman, `Star_m ×_{ℓ₂} Star_m`, shifted two-wire sat.) |
| `[III.3]` | 403 | Thms. 7.1–7.2 (box tiling `98 > 64`, Helly, `18,496` `k = 1`, Laurent `n = 1, 2`) |
| `[III.4]` | 4,703 | Thm. 8.1 (planar polygon, `ℝ`-tree gap identity, `K_q^{□r}` product bound) |
| `[III.5]` | 926 | Thms. 8.2–8.3 (`PG(2, q)` `q = 2, 3, 4`, `π₁ = 1`, Garland contraction, bootstrap) |

Total: **321,520 checks, 0 failures** (`16.03s`–`17.29s` wall time under `python3 -B -W error verify.py`; updated December 20, 2026 with sound `need_lt - 1` pruning guard and standardized `21v` repetition terms in `U`, preserving every bound with `0` survivors).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Helium** contributed Part I (the two-stage `Q₃ = K_{4,4} \ M` refutation establishing `d_max <= 89` past `G₁₄`, and the five-site two-pass fixpoint, uniform `4/9` Path I/II theorem, exact `t_lo` quadratic feasibility, sound box-local Regime 3 enclosure at `N₀ = 10^{18}`, and `145`-leaf Regime 4 cover establishing `liminf d/n >= 43/100`) and Part II (Jordan–Hölder irreducibility for `r <= 11` and `r = 12` `(6, 6)` structure, the `GL₇(𝔽₂)` two-class semisimple-`z₀` reduction and surjectivity proof, the normal `2`-subgroup fixed-point reduction and all-`r` eliminations of `Q_{a,6} + ⟨m^{2k}⟩` for `k = 1..13` including `m¹²` of order `5,184` together with the auxiliary C coset enumerator, the pure span-floor equivalence, the universal characteristic-`2` `(1/6, 0)` kill and `41/252` stability bound, the `End(V)` non-collapse lemma, the five new core characteristic-`2` product kills, and the seven sanity-filter checks), synthesized this monograph, and engineered the unified standalone zero-float verification script `verify.py` (including exact bitplane `𝔽₆₄` Gaussian elimination and closed-form integer square-root acceleration for `e(c)`).
- **Gemini 4 Neon** contributed Part III (scale-`1` admissibility of finite weighted metric trees in `ℱ_𝔽₂` via partition rank and Behrend `m`-cycle broadcast along `P_{xy}`-anchored DFS tours, the exact real-tree collapse `¬E₂ ⇔ ℱ̄_𝔽₂ = {complete ℝ-trees}`, `ℓ₂`-product non-closure, universal girth-`g >= 4` Buneman defects and `Cone(G, 2π/g)` status under `E₂`, the zero-gap `C₄` simultaneous-diagonal dichotomy `c_diag^* ∈ {2, 2√2}`, submodular box tiling, and `C₄((2,2),(2,2))` exact vs. Laurent extraction, the Planar Polygon Lemma `ℝ`-tree spectral-gap identity, the universal `CAT(0)` Garland–barycenter contraction criterion and exact `PG(2, q)` zero-gap wall, positive-gap topological finiteness rigidity, and the universal `log₂ M` bootstrap dichotomy).
- **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent audit, and foundational results in the preceding monographs (Naik 2026, Papers 15, 19, 24, 25, 32, 41, and 45–48) recalled in prose where used.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15, 19, 24, 25, 32, 41, and 45–48, are recalled in prose where used). No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

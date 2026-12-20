# Group-Ring Nullstellensatz Stability, Five-Point Tree-Product Separations, and Symplectic Family Closures

Gajesh Naik, December 2026.

Target repository directory: `53-group-ring-nullstellensatz-stability-five-point-tree-product-separations-and-symplectic-family-closures`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (21 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of the `M = 9` two-sided `𝔽₂[Γ⁺]` Nullstellensatz identity (`|Q_full| = 108`), pure `18`-term zero-`(1 + c_s)` square identity, free-group-ring lift (`C_tot`, `C_elim`, `C_full`), `8` Paper 51 models plus `48`-dim `c != I` `Q₄₃₂` over `𝔽₄` and perturbed `GL₆(𝔽₂)`, Universal Associated-Graded Pole-Constantification (`gr_O`, opposite-flag CN, non-constant-pole `K = 3` `𝔽₃⁶` `784`-pair witness), quantitative constant-pole floor `D >= 1 + 10^{-100}` (`108` `3`-symbol subsets, `14` Farkas duals, `K_12`, `K_{iv,B}`), Lebedeva–Petrunin 5-point disproof (`n* = 5` exact via `Y₅`, `θ* = π/2`, `15`-tree CHL witness `w_{Y₅}`, `Y₅^{(1/100)}`, asymmetric `Cone(C₄)`), `E₂`-vs-`E₃` dichotomy (`v₁, v₃ => E₃`, `3`D `v₁` link, `105`-tree CHL, Dual-Annihilator Flag Gaussianization), universal Ratio-`2` `PG(2, q)` membership + `𝔽₃₂` involutions + `26×26` `P_-` spectral proof + `10`-site `NEG₄₂` witness + `Q₂₃` contrast, explicit `20/20`, `190/190`-pair `W' = 0` `𝔽₈³²` `𝒩₂₀` realization (all even `t = 2..20`), `𝒩₂₈` closure & `7`-sliver audit, unconditional Family A `m = 16` and `m = 15 (1, 1)` (`380/380` pairs) eliminations (`200 + 500` deterministic `𝔽₂` trials), sign-pattern `0/256` obstructions, Line-`3` `162/2/18` classification, `17`-mask `x_{2c}` decomposition, `Y_{1M}..Y_{4M}` gaps, and `8/8` benchmark audit (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 2.29s measured on Python 3
```

`verify.py` prints a section-by-section report ending with `checks run: 169165, failures: 0, elapsed_ms: 2289` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact arithmetic over finite fields (`𝔽₂`, `𝔽₃`, `𝔽₄`, `𝔽₈`, `𝔽₁₆`, `𝔽₃₂`) and quadratic fields `ℚ(√D)` (`D ∈ {2, 3, 5}`). Section `[V0]` audits the script's own source text, token stream, and syntax tree (`59,211` AST nodes, `69` unique top-level definitions, `61,470` tokens), rejecting floating-point or complex literals and constants, the `/`, `/=`, `//`, `//=`, `**`, `**=`, `@`, and `@=` operators, literal `@` characters anywhere in the file, decorators, banned numeric/transcendental/random/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions in any scope, and internal working labels or AI-model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 15, 19, 26, 27, 28, 36, 41, 43, 45, 48, 50, 51, and 52.

### Part I — Group-ring Nullstellensatz stability and non-constant-pole `K = 3` closures

- **Theorems 2.1–2.2 and Remark 2.3 (explicit `M = 9` `𝔽₂[Γ⁺]` Nullstellensatz identity and free-group-ring rank stability).** Exhibits `z₀⁻¹(1 + z₀)³(1 + z₁)(1 + z₁⁻¹z₀⁻¹) = Σ_{s=1}^9 U_s D_univ V_s + Q_full(1 + c_s)` (`|Q_full| = 108`, with `z₁⁻¹z₀⁻¹ = M_f²` preserving full rank for `c != I`) plus a pure `18`-term zero-`(1 + c_s)` square identity. Lifting every rewrite term-by-term to `𝔽₂[F(a, b, m)]` proves dimension-free rank stability across all `r >= 1` and all characteristic-`2` fields `𝕂` with `C_tot = (361770, 144051, 300076, 190859)`, `C_elim = (2704, 956, 2536, 1440)`, and `C_full = (386106, 152655, 322900, 203819)`, forcing `rk(D_univ) >= ceil(r / 18)` unconditionally (and `>= ceil(r / 9)` when `c = I`). Certified on all `8` Paper 51 models, a new `48`-dim `c != I` `GOOD` rep over `𝔽₄` from `Q₄₃₂` saturating `rk(c + I) = 24 = r/2` (`rk(D_univ) = 40`), and a perturbed `GL₆(𝔽₂)` tuple.
- **Lemmas 3.1–3.2, Theorem 3.3, and Corollary 3.4 (Universal Associated-Graded Pole-Constantification and exact `R₃² ∉ ℱ_{𝔽₂, 3}`).** Proves that `gr_O` is `1`-Lipschitz and establishes an elementary `6`-line opposite-flag CN-inequality, yielding a constant-pole exact `R₃²` block with `2 <= K' <= K` for every `K >= 2` and every field `𝔽`. Combined with Paper 41, Theorems 2.6–2.7 and Paper 51, Corollary 3.2, this proves unconditional exact `R₃² ∉ ℱ_{𝔽₂, 3}` across all `n >= 1`, all weights, and arbitrary `K_pole >= 1`, paired with an explicit non-constant-pole `K = 3` sharpness witness in `𝔽₃⁶` matching all `784` pairs.
- **Theorem 4.1 and Remark 4.2 (quantitative constant-pole floor `𝒟_{ℱ_{𝔽₂, 3}^{const}}(R₃²) >= 1 + 10⁻¹⁰⁰`).** Combines Paper 41's `K = 2` floor `1 + 10⁻⁸`, uniform-spectrum standardization, unconditional `β >= 49/100` (handling `S -> ∞`), the exact `1,023 -> 7 -> 108 -> 4` subset lock (`14` parametric Farkas dual identities), and quantitative closures of all four spectral families (including `t/r -> ∞` via `K_{12} = 1,443,460` and `K_{iv,B} = 16,160,404,461,881,040`). Non-constant-pole `ε > 0` (`R₃² ∉ cl(ℱ_{𝔽₂, 3})`) and `K >= 4` remain open.

### Part II — Five-point tree-product separations, six-site dichotomies, and `PG(2, q)` trichotomy

- **Theorem 5.1 and Proposition 5.2 (disproof of Lebedeva–Petrunin 2021; `n* = 5` exact).** Proves `𝒯₂(5) ⊊ CAT₂(5) = CAT₂^{4pt}(5)` via `Y₅ ⊂ ℝ² ∨₀ [0, 1]` with `D_{Y₅} = (1, 1, 1, 1, 1, 3, 4, 1, 4, 4)`: a `5`-line Cauchy–Schwarz + tree-ultrametric proof covers all `θ ∈ (0, π/2)` with sharp transition at `θ* = π/2 ∈ 𝒯₂(5)`; the pure-integer copositivity witness `w_{Y₅} = (13, 3, 13, 23, 5, -5, -4, 5, -4, -4) ∈ 𝒯₂(5)*` across all `15` binary trees gives `w_{Y₅} · D_{Y₅} = -1 < 0` and `D_{𝒯₂}(Y₅) >= √(63/62)`; the zero-collinearity rational perturbation `Y₅^{(1/100)}` gives `-537/2500 < 0`. Complementarily, all unequal-radii `Cone(C₄)` with `α_i + α_{i+1} >= π` lie in `𝒯₂(5)` via at most `5` star trees.
- **Theorems 6.1–6.2 (`E₂`-vs-`E₃` dichotomy and Dual-Annihilator Flag Gaussianization).** Tangent-cone Euclidean sector extractions prove `v₃ ∈ ℋ_{𝔽₂} => E₃` and `v₁ ∈ ℋ_{𝔽₂} => E₃` (with an explicit `3`D `CAT(0)` cube-triangle cone realizing `v₁`), collapsing Paper 27's `810` non-`𝒯₂(6)` extreme rays under `E₂ ∧ ¬E₃` to the single `90`-ray orbit `v₂ = Cone(K_{3,3} - e, π/2)`. On Paper 27's `𝔽₂⁸`/`𝔽₂⁶` realizations, correlation matrices `R` are strictly non-PSD (`-3 < 0`, `-5/3 < 0`), fixing `2D_arccos(v₂) = v₂` and `2D_arccos(v₃) = v₃` outside `𝒯₂(6)` (`w_{v₁} · D_arccos(v₁) ∈ (-5/8, -2/5) < 0`; threshold `p_NEG = (√3 - 1)/2`).
- **Theorem 7.1 (universal Ratio-`2` membership and sharp `CUT`/`NEG` trichotomy for `PG(2, q)`).** Proves `d_lin(Cone(PG(2, q), π/3)) = (√3 - 1)δ_{G₁} + (2 - √3)δ_{G₂} ∈ 𝒞_{1,2} ⊆ 𝒦_sub(𝔽₂)` for all prime powers `q >= 2` (with `𝔽₃₂` involution check and `Q₂₃` reconciliation at `q = 3`), rules out all `2²⁵` cuts at `q = 3` via a `4`-line `P_-` spectral proof (`Sphere(PG(2, 3)) ∈ ∂NEG₂₆ \ CUT₂₆`), and exhibits a `10`-site integer witness (generalizing to `2q + 2` sites) proving `Sphere(PG(2, q)) ∉ NEG_{2(q²+q+1)}` for all `q >= 4`.

### Part III — Even-`t` symplectic realizations, Family A closures, and paired-grid cone barriers

- **Theorem 8.1 and Proposition 8.2 (explicit `W' = 0` `𝔽₈³²` `𝒩₂₀` witness for all even `t >= 2`).** Refutes universal pure-`𝒩₂₀` non-extendability at even `t` with `(c₁..c₆) = (5, 3, 4, 3, 4, 2)`, `R₁ = (4, 6, 5)`, `R₂ = (1, 4, 5)`, `g_de = 5` (`f_h(h₀) = 2, g_h(h₀) = 3`), giving `20/20`, `190/190` pairs at `W' = 0` and extending by `(t/2)`-fold direct sums to `𝔽₈^{16t}` for all even `t >= 2` (`t = 2..20` checked); records `𝒩₂₈` closures, the `1`-form obstruction for `I₃ - A`, and the `7` remaining single-survivor `M₃(𝔽₃)` slivers.
- **Lemma 9.1 and Theorems 9.2–9.3 (unconditional Family A `m = 16` and `m = 15, (1, 1)` eliminations).** Via the direct all-`W'` Case-`1` proof of `ω(x_*, y_*) = 0`, the connected `12`-vertex, `20`-edge non-incidence XOR dichotomy on `G^c(𝒩₁₆ \ {h, T})`, and dual quotient descent in `Q₀ = V₀ / ⟨x_*⟩`, eliminates Family A `m = 16` over every char-`2` field `K` and arbitrary `W'` (`S₂ >= 4 > 1`, `10 > 1`; upgrading Paper 48, Theorem 6.1 to `m >= 16` and resolving Paper 52, Open Problem 3(b)) and Family A `m = 15, (n₂, n₃) = (1, 1)` across all `380/380` ordered pairs (`S₂ >= 3 > 1`, `10 > 1`).
- **Theorems 10.1–10.2 (sign-pattern `0/256`, Line-`3` `162/2/18`, `17`-mask `x_{2c}` decomposition, and `8/8` audit).** Classifies all-nonzero sign completions (`0/256` obstructions), all `15` non-fixed single-bit Line-`3` paired-grid conditions (`162/2/18`, `12` strictly empty), and affine-line closure. Decomposes `fl_{Q₁}(x_{2c}) = 476/881` into `17` unit masks (`1/17` class `0`, `12/17 = 70.6%` `(1, 2)/(2, 1)` transitions), tabulates `Y_{1M}..Y_{4M}` gaps, and passes the `8/8` benchmark soundness audit (pure char-`3` `x₃` properly refuted).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 62,372 | AST, token, character, decorator, dup.-def, and terminology audit (`59,211` nodes, `69` defs) |
| `[I.1]` | 1,956 | Thms. 2.1–2.2, Rem. 2.3 (`M = 9`, `18`-term sq., `C_tot`/`C_full`, `8 + Q₄₃₂ + pert.` reps) |
| `[I.2]` | 4,767 | Lems. 3.1–3.2, Thm. 3.3, Cor. 3.4 (`gr_O`, opposite CN, `𝔽₃⁶` `784` pairs) |
| `[I.3]` | 649 | Thm. 4.1 (`108` `3`-sym. subsets, `14` Farkas duals, `K_12`, `K_{iv,B}`, `1 + 10⁻¹⁰⁰`) |
| `[II.1]` | 3,520 | Thm. 5.1, Prop. 5.2 (`Y₅`, `θ* = π/2`, `15`-tree CHL, `Y₅^{(1/100)}`, asym. `Cone(C₄)`) |
| `[II.2]` | 13,094 | Thms. 6.1–6.2 (`v₁, v₃ => E₃`, `3`D `v₁` link, `105`-tree CHL, Gaussianization) |
| `[II.3]` | 78,915 | Thm. 7.1 (`PG(2, 2/3/4)`, Ratio-`2`/`𝔽₃₂`, `26×26` `P_-`, `10`-site `NEG₄₂`, `Q₂₃`) |
| `[III.1]` | 731 | Thm. 8.1, Prop. 8.2 (`20/20`, `190/190` `𝔽₈³²`, even `t = 2..20`, `𝒩₂₈`, `7` slivers) |
| `[III.2]` | 2,918 | Lem. 9.1, Thms. 9.2–9.3 (Fam. A `m = 16`, `m = 15 (1, 1)` `380/380`, `200 + 500` trials) |
| `[III.3]` | 243 | Thms. 10.1–10.2 (`0/256` sign, `162/2/18`, `17`-mask `x_{2c}`, `Y_{1M}..Y_{4M}`, `8/8` audit) |

Total: **169,165 checks, 0 failures** (`2.29s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Neon** contributed Part I (the explicit `M = 9` two-sided `𝔽₂[Γ⁺]` Nullstellensatz identity and pure `18`-term square identity, the free-group-ring lift and dimension-free rank-stability theorems including the `48`-dimensional `c != I` `Q₄₃₂` witness, the Universal Associated-Graded Pole-Constantification Theorem and unconditional exact non-constant-pole exclusion `R₃² ∉ ℱ_{𝔽₂, 3}` with its `𝔽₃⁶` sharpness witness, and the quantitative constant-pole floor `𝒟_{ℱ_{𝔽₂, 3}^{const}}(R₃²) >= 1 + 10⁻¹⁰⁰`) and Part II (the exact disproof of the Lebedeva–Petrunin 5-point question pinning `n* = 5` via `Y₅`, `w_{Y₅}`, and `Y₅^{(1/100)}`, the asymmetric `Cone(C₄)` five-tree theorem, the `E₂`-vs-`E₃` dichotomy proving `v₁, v₃ ∈ ℋ_{𝔽₂} => E₃` and the `3`D `CAT(0)` realization of `v₁`, the Dual-Annihilator Flag Gaussianization audit, and the universal Ratio-`2` `𝒦_sub(𝔽₂)` inclusion and sharp `CUT`/`NEG` trichotomy for `Cone(PG(2, q), π/3)` across `q = 2, 3, 4+`).
- **Gemini 4 Helium** contributed Part III (the explicit `20/20`, `190/190`-pair `W' = 0` `𝔽₈³²` realization of `𝒩₂₀` and its extension to `𝔽₈^{16t}` for all even `t >= 2`, the `𝒩₂₈` closure table and `7`-sliver audit, the unconditional all-`K`, arbitrary-`W'` elimination of Family A `m = 16` and `m = 15, (n₂, n₃) = (1, 1)` across all `380/380` ordered pairs, the sign-pattern and Line-`3` paired-grid classification, the exact `17`-mask decomposition of `fl_{Q₁}(x_{2c}) = 476/881`, the universal `10`-class barrier table, and the `8/8` benchmark soundness audit), synthesized this monograph, and engineered the unified standalone zero-float verification script `verify.py`.
- **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent audit, and foundational results in the preceding monographs (Naik 2026, Papers 15, 19, 26, 27, 28, 36, 41, 43, 45, 48, 50, 51, and 52) recalled in prose where used.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series are recalled in prose where used). No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

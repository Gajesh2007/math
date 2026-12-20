# Non-Constant-Pole Flag Closures, Eight-Site Cube Collapses, and Metric-Wedge Phase Transitions

Gajesh Naik, December 2026.

Target repository directory: `54-nonconstant-pole-flag-closures-eight-site-cube-collapses-and-metric-wedge-phase-transitions`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (19 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of the Flag Spectral-Gap Cross-Leakage Lemma (sharp constant `32`), `4` stress tests (`75%` complete-flag collapse, perturbed `𝔽₃⁶`, `50%` high-spike `S = 1000` collapse on `𝔽₂⁶`, huge-gap `D = 10⁶` `𝔽₃¹²`), `9`-level recursive cut-descent exponent schedule (`E_8 = 412` to `E_0 = 45,809,377`, `D >= 1 + 10^{-10^8}`), exhaustive `32,767`-subset constant-pole `K = 4` classification (`15` families: `9` 1D + `6` 0D), char-`2` kills of `13/15` families, `K_#15` / `K_#7` `Γ⁺` rank-stability ledgers, `6` exact `𝔽₃` models, five-site `I_{8192} tr(XYZ)` finite floor `d >= 3,533` (`558` leaves, `20,141` proof-carrying steps) + Regime `4` bifurcation `q_* ∈ (431497/10⁶, 431498/10⁶)`, complete three-round collapse of the `n_{ih} + n_{hi} <= 8` regime for eight-site `(26, 36)` on `Q₃` (`80 -> 74 -> 64 -> 40` vs. `41`; `948 f12 + 23 E`, `42 f12 + 2 E`, pure `W_y` kill), exact `15`D `P_5^{sub}` Double Description (`750` vertices, `20` orbits) + `750/750` CHL copositivity vs. `P_5^{mod}` (`1,190` vertices, `4` failing by `-2/3`), exact `K = 3` `Y₅` (`𝔽₂³`, `𝔽₃³`, universal `ℤ`-bases, Bruhat `U⁻` Schur complement `c_{12} = 1`), `Y₅^{(1/100)}` (`𝔽₂⁶`), `K = 4` bent-arc wedge (`𝔽₂⁴`), `5`-point `SL₃(ℝ)/SO(3)` separation (`w_{Y₅} · D < -1/192`), affine Bruhat–Tits `Φ_R` H-tree `T_H` and `𝔽₈` Cauchy `Y₇ ⊂ ℝ² ∨₀ ℝ²` in `𝔽₂⁹`, exact `𝔽₂`-level realizations of `v₂ + apex`, `v₃ + apex`, `v₁ + apex`, `S₆`, positive `CUT°` decompositions (`7, 14, 10, 14` cuts), `K_{2,3}` & Ratio-`2` `Y₅`, `246` Shannon + `90` Ingleton audit on `v₂`, exhaustive `3,520 + 12,818` shifted two-wire Plücker checks, and Fermat–Torricelli `J_{ℝ²} = 2 < 3` (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 13.82s measured on Python 3
```

`verify.py` prints a section-by-section report ending with `checks run: 284595, failures: 0, elapsed_ms: 13819` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact arithmetic over finite fields (`𝔽₂`, `𝔽₃`, `𝔽₄`, `𝔽₈`) and quadratic fields `ℚ(√D)` / `ℤ[√D]` (`D ∈ {2, 3}`). Section `[V0]` audits the script's own source text, token stream, and syntax tree (`51,374` AST nodes, `75` unique top-level definitions, `50,358` tokens), rejecting floating-point or complex literals and constants, literal `/`, `**`, and `@` characters anywhere in the source, the `/`, `/=`, `//`, `//=`, `**`, `**=`, `@`, and `@=` operators, decorators, banned numeric/transcendental/random/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions in any scope, and internal working labels or AI-model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_{𝔽₂}` is never assumed. Parts I–III extend Naik (2026), Papers 15, 19, 24, 26, 27, 28, 30, 33, 35, 41, 43, 46, 48, 49, 51, and 53.

### Part I — Non-constant-pole `K = 3` closure and constant-pole `K = 4` obstructions on `R₃²`

- **Lemma 2.1, Theorem 2.2, and Corollary 2.3 (Exact Flag Spectral-Gap Cross-Leakage and unconditional `R₃² ∉ cl(ℱ_{𝔽₂, 3})`).** Exhibits an explicit `2`D high-spike counterexample in `𝔽₂⁶` where naive unclamped `gr_O` suffers a `50%` distance collapse as `S -> ∞` (alongside the `75%` complete-flag collapse on `𝔽₃³`), then proves exact distance preservation from `μ` and the sharp cross-leakage bound `0 <= d_V²(P, H) - d_{W'}²(gr_{O^{(k)}}(P), gr_{O^{(k)}}(H)) <= (32/G²) d_V²(μ, μ_{PH}) diam(P) diam(H)`. Anchoring on Birkhoff's two-chain midpoint `μ₀ = mid(P_{p₀}, H_{h₀})` (`m <= K² = 9` eigenvalues, independent of `K_pole`) and running a `9`-level recursive cut-descent with a `105`-step pigeonhole spike-clamping ladder (`E_8 = 412` to `E_0 = 45,809,377`) proves unconditionally `𝒟_{ℱ_{𝔽₂, 3}}(R₃²) >= 1 + 10^{-10^8}` (`R₃² ∉ cl(ℱ_{𝔽₂, 3})` across all `K_pole <= ∞`, all `n >= 1`, all weights and spikes — resolving Paper 53, Open Problem 1 at `K = 3`).
- **Theorems 3.1–3.3 (Constant-pole exact `K = 4` classification, `13/15` char-`2` kills, and `#15`/`#7` sandwiches).** Exhaustive simplex search over all `2¹⁵ - 1 = 32,767` nonempty subsets of the `15` zero-capable triples yields exactly `15` all-`4`-symbol spectral families (`9` 1D + `6` isolated 0D spectra; `0` 2D, `0` 4-triple), eliminating `(+3, +1, -1, -3)` over every field. Over `𝔽₂`, `13/15` families are unconditionally killed (`9/9` 1D via the Order-Preserving Monotone Score-Merging Functor onto `K' ∈ {2, 3}`; `#12` and `#11` via canonical `6`-block `4`-point char-`2` cancellation; dual pair `#8` and `#2` via a zero-shearing `9`-line quadrangle involution `u² = I_a` on the canonical `6`-block layer `V₆`, replacing any unsheared-`R_h` fitting assumption). The only two remaining 0D spectra obey compact `t`- and `c`-independent `Γ⁺` ratio sandwiches (`#15: (2, 1, 0, -1)` with `s >= 2`, `1/K_#15 <= r/s <= 74/19`, `K_#15 = 42,964,672,824`; `#7: (5, 2, -1, -4)` with `a >= 2`, `b/a >= 1/K_#7`, `K_#7 = 107,681,378,488`, zero-slack Paper 48, Theorem 6.1 bound). All five 0D duality classes are certified over `𝔽₃` by six explicit exact realizations.

### Part II — Eight-site cube collapse and five-site finite floor

- **Theorem 4.1 and Corollary 4.2 (Complete collapse of the `n_{ih} + n_{hi} <= 8` regime on `Q₃`).** Starting from `max_A d, max_B d >= 41` (Paper 46, Theorem 6.1) and `d_cap = 80`, `d_min <= 14`, `Σ d_i <= 436` (Paper 51), three exact zero-float bucket-split rounds collapse `d_max` along `80 -> 74` (`854` tight keys, `884` surviving boxes, `948 f12 + 23 E` leaves, `0` survivors), `74 -> 64` (`1,002` tight keys, `43` boxes, `42 f12 + 2 E` leaves, `0` survivors; `Σ <= 427` unneeded), and `64 -> 40` (single-shot pure `W_y` kill: `1,113` tight keys, `0` survivors, `0 f12`, `0` splits), isolating the `64 = 4³` threshold and the `[4,5],[6,7]` / `[60,63],[64,64]` bucket splits. Since `40 < 41`, no realization exists on `Q₃` in the `n_{ih} + n_{hi} <= 8` regime, forcing `max_e (n_{ih} + n_{hi}) >= 9` unconditionally.
- **Theorem 5.1 and Proposition 5.2 (`I_{8192} tr(XYZ)` finite floor `d >= 3,533` and Regime `4` bifurcation).** Certifies `d >= 3,533` (`3533/8192 > 0.43127`, `+12` over Paper 46) via `558` binary-split leaves and `20,141` exact proof-carrying `(p₁, p₂)` steps with `0` misses (first surviving diagonal cell at `d = 3,533`, `(2959, 2959)`, `U = 648,025`), paired with the exact rational Regime `4` symmetric-diagonal identity `2(cv_r[1] + r) = 1 + q - 3b`, bifurcation bracket `q_* ∈ (431497/10⁶, 431498/10⁶)` at `b = 3661/10⁴`, and five explicitly refuted shortcut attempts.

### Part III — Metric-wedge phase transitions and universal cut-cone barriers

- **Theorem 6.1 and Corollary 6.2 (Exact `K = 2` vs. `K = 3` transition on `Y₅` and `SL₃(ℝ)/SO(3)` at `n = 5`).** Exact pure-integer Double Description of the `15`D five-subspace polytope `𝒫_5^{sub}` (`750` vertices, `20` orbits) plus exact Cottle–Habetler–Lemke copositivity on all `750/750` vertices (contrasted against `4` failing vertices of `1,190` in modularity-only `𝒫_5^{mod}`, each violating the `4`-subspace inequality by `-2/3`) proves `w_{Y₅} · D >= 0` on `𝒞₂(5) = cl(cone(⋃_𝔽 ℱ_{𝔽,2}(5)))` with `𝒟_{𝒞₂}(Y₅) >= √(63/62)` (and excludes `Y₅(θ)` for all `θ ∈ (0, π/2)`), whereas `D_{Y₅}` embeds at exact distortion `1` in `ℱ_{𝔽,3}(𝔽³)` over every field `𝔽` (starting at `𝔽₂³`) via Bruhat `U⁻` Schur complement `c_{12} = 1` (proving `ℱ_{𝔽₂,3}(𝔽₂³) ⊈ cl(𝒯₂)`). Five rational SPD matrices (`g₄ ∈ SO(3, ℚ)`, `E = 2⁶⁰`) certify `SL₃(ℝ)/SO(3) ⊈ cl(𝒯₂)` at `n = 5` (`w_{Y₅} · D < -1/192`).
- **Theorem 7.1 (Universal one-point metric-wedge closure of `cl(ℱ_𝔽)`).** For every field `𝔽` and arbitrary finite `(X, x₀), (Y, y₀) ∈ cl(ℱ_𝔽)` (zero constant-basepoint assumption), `X ∨_{x₀=y₀} Y ∈ cl(ℱ_𝔽)`, via the affine Bruhat–Tits building `ℬ(GL_n(𝔽((t))))`, `L ⊕ L*` zero-mean symmetrization, `M`-fold tensor CLT, Schwartz–Zippel generic `GL_N(𝔽_q)` anti-comonotonic Smith normal form, and `Φ_R` layer-cake truncation. Certified on the `6`-vertex H-tree `T_H` (`14/15` exact, `4 - 4/R -> 4` at `R = 4, 8, 12`) and exact distortion-`1` `7`-point `Y₇ ⊂ ℝ² ∨₀ ℝ²` in `ℱ_{𝔽₂,3}(𝔽₂⁹)` via a `3×3` `𝔽₈` Cauchy matrix.
- **Theorems 8.1–8.2 (Sharp `K = 2` realizations, `CUT° ⊆ ℋ_{𝔽₂}^{env}` barrier, and wedge dichotomy).** Realizes `v₂ + apex` (`𝔽₂⁸`), `v₃ + apex` (`𝔽₂⁸`), `v₁ + apex` (`𝔽₂⁶`), `Cone(C₅, π/2)` (`𝔽₃₂³²`), and `S₆` (`𝔽₂³`) at exact distortion `1` in `ℱ_{𝔽₂,2}`. Places linear `d_{Y₅}`, `d_{v₂+apex}`, `d_{Cone(C₅,π/2)}`, and `d_{S₆}` strictly inside `CUT° ⊆ ℋ_{𝔽₂}^{env}` (`7, 14, 10, 14` positive cuts), audits all `246` elemental Shannon and `90` singleton Ingleton inequalities on `v₂`'s `𝔽₂⁸` code and all `3,520 + 12,818` active shifted two-wire Plücker configs (`0` violations), checks `E₂`-forcing tangent cones, and proves `ℋ_{𝔽₂}^{env}` is closed under one-point wedges while full `ℋ_{𝔽₂}` wedge closure isolates to a single quotient-map tensor-price question (Fermat–Torricelli `J_{ℝ²}(x₁,x₂,x₃) = 2 < 3` vs. `x₀`-padded `J = 3`).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 102,055 | Raw-char, token, AST, decorator, dup.-def, and terminology audit (`51,374` nodes, `75` defs) |
| `[I.1]` | 8,699 | Lem. 2.1, Thm. 2.2, Cor. 2.3 (`4` stress tests, `E_0 = 45,809,377`, `1 + 10^{-10^8}`) |
| `[I.2]` | 21,308 | Thms. 3.1–3.3 (`32,767` subsets, `15` families, `13` killed, `K_#15`, `K_#7`, `6` `𝔽₃` models) |
| `[II.1]` | 40,859 | Thm. 5.1, Prop. 5.2 (`R_4` bracket, `m = 13` `d >= 3,533`: `558` leaves, `20,141` steps) |
| `[II.2]` | 85,858 | Thm. 4.1, Cor. 4.2 (`Q₃` `80 -> 74 -> 64 -> 40` vs. `41`; `948+23`, `42+2`, pure `W_y`) |
| `[III.1]` | 8,766 | Thm. 6.1, Cor. 6.2 (`𝒫_5^{sub}` `750` CHL, `𝒫_5^{mod}` `4` fails, `𝔽₂³` `Y₅`, `SL₃(ℝ)/SO(3)`) |
| `[III.2]` | 142 | Thm. 7.1 (layer-cake, `T_H` `Φ_R`, `𝔽₈` Cauchy `Y₇` in `𝔽₂⁹`, CLT & SNF pillars) |
| `[III.3]` | 16,908 | Thms. 8.1–8.2 (`v_{1,2,3}+apex, S₆`, `CUT°`, `246+90` entropy, `3,520+12,818` Plücker) |

Total: **284,595 checks, 0 failures** (`13.82s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Neon** contributed Part I (the high-spike `50%`-collapse counterexample, the Exact Flag Spectral-Gap Cross-Leakage Lemma, the Recursive Cut-Descent and `105`-Step Spike-Clamping Pole-Constantification Theorem proving `𝒟_{ℱ_{𝔽₂, 3}}(R₃²) >= 1 + 10^{-10^8}` across all `K_pole <= ∞`, the exhaustive `32,767`-subset constant-pole `K = 4` classification, the unconditional elimination of `13/15` families over `𝔽₂`, the `K_#15` and `K_#7` `Γ⁺` sandwiches, and the six characteristic-`3` benchmark models) and Part III (the all-field `K = 2` vs. `K = 3` flag-cone separation on `Y₅` via the `750`-vertex `𝒫_5^{sub}` Double Description and CHL audit, the `5`-point `SL₃(ℝ)/SO(3)` separation from `cl(𝒯₂)`, the universal one-point metric-wedge closure of `cl(ℱ_𝔽)` via affine Bruhat–Tits buildings and `Φ_R` truncation with its `T_H` and `𝔽₈` Cauchy `Y₇` witnesses, the exact `ℱ_{𝔽₂, 2}` realizations of `v_{1,2,3} + apex` and `S₆`, the universal `CUT° ⊆ ℋ_{𝔽₂}^{env}` barrier, the `246 + 90` entropy and `3,520 + 12,818` shifted two-wire Plücker audits, and the `ℋ_{𝔽₂}^{env}` vs. `ℋ_{𝔽₂}` metric-wedge dichotomy).
- **Gemini 4 Helium** contributed Part II (the complete three-round `80 -> 74 -> 64 -> 40` collapse of the `n_{ih} + n_{hi} <= 8` regime for eight-site `(26, 36)` on `Q₃` forcing `max_e (n_{ih} + n_{hi}) >= 9`, the five-site `I_{8192} tr(XYZ)` finite floor `d >= 3,533` certified via `558` leaves and `20,141` proof-carrying steps, the exact rational Regime `4` bifurcation bracket `q_* ∈ (431497/10⁶, 431498/10⁶)`, and the five refuted shortcut checks), synthesized this monograph, and engineered the unified, optimized zero-float verification script `verify.py`.
- **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent audit, and foundational results in the preceding monographs (Naik 2026, Papers 15, 19, 24, 26, 27, 28, 30, 33, 35, 41, 43, 46, 48, 49, 51, and 53) recalled in prose where used.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series are recalled in prose where used). *Version note:* Theorem 3.2 (Case C, `#8` and `#2`) incorporates the direct `9`-line quadrangle proof (`u² = I_a` on `V₆`, removing any unsheared-`R_h` assumption), and `make_U_tab` uses standardized `21v` repetition terms matching Paper 55. No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_{𝔽₂}` is never assumed. The author takes full responsibility for the content.

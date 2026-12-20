# Graph-Quadratic Multiplicative Laws, Stationary Tangent Hulls, and Lagrangian Witness Barriers

Gajesh Naik, December 2026.

Target repository directory: `52-graph-quadratic-multiplicative-laws-stationary-tangent-hulls-and-lagrangian-witness-barriers`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (25 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of the formal `u`-linear arithmetic law `|E(G)| + τ(G)`, universal unrestricted vertex deletion and `3/4 <= inf <= 4/5` ratio barrier, logarithmic complete-graph excess compression (`K_3..K_8`), exact `|E|+1` classification and depth-`2` `MAJ₃` `4`-AND circuit for `Q_{3,1}`, Triangle-Free Rigidity/Antichain, `29`-graph `n ∈ {3, 4, 5}` census, exact `u`-linear `Q_{C₅} = 8` and `Q_{K₄} = 8`, unconditional unrestricted `Q_paw = 6 = Q_diamond`, full-`B₂` Degree-`1`/`2` vertex deletion and `S_{B₂}` certificates, unconditional all-`q >= 2` `Q_{2,q}` (`MC = 2q+2`, `S_{B₂} = 4q+1`), Exterior-Hadamard Rigidity (`5,424` identities) and `MC_{u-lin}(Q_{3,3}) = 12`, quantitative `ℛ_B` defect decomposition and constructive multi-output Baur–Strassen compiler (`d = 0..3`), Stationary-Subspace Tangent-Hull Compression (`dim M_eff`, `F₁₀₁` zero-slack `115, 123, 131 / 135`, unfiltered `(8, 5)` `124 -> 112`, `10/12` uniform pairs, `b₂ <= 23` on `d = 8`), Constant-Rank Subbundle Thom–Porteous and Schubert-hyperplane rigidity reducing seven-site `27/40` `411,601 -> 349 -> 292` (`99.9291%` killed, unique min-sum `115` / min-vol `442,314,522,624`, `p_X` `72 -> 68`, `p_Y` `13 -> 12` killing `(6,6,6,8)`), flag-regular Laurent kills `19 -> 21/34` (`(9,6)`, `(12,8)`), Case B `t`-adic Smith-exponent ceiling (`P_Q` `12 <= 16`, `P_{F₂}` `8 == 8`), depth-`d` pure-modular Target-Localization Lemma (`500+500` `𝔽₂¹²`), zero-defect `4δ` hybrid `F₇⁻` on `Y₄` (`LHS_{4,safe} = 23 -> 10u`, `LHS_{4,dist} = 24`), `24/24/24` inner-line census, `R_{4b} = 84/881`, `x_{2c}` deficit `392/881`, all-odd-`t` closure of `(8t,5t,3t,0)/(2t,6t,0)` on `M₃(𝔽₃)` with separated `227`-sliver censuses, unique `𝒩₂₀` (`110+110`), zero-ansatz `585/585` non-extendability of Paper 48's `𝔽₈³²` witness, and Family A `m = 16` `13/14` common hyperplane and all-char-`2` `ω(x_*, y_*) = 0` (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 15.64s measured on Python 3
```

`verify.py` prints a section-by-section report ending with `checks run: 324665, failures: 0, elapsed_ms: 15639` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact arithmetic over finite fields (`𝔽₂`, `𝔽₃`, `𝔽₈`, `𝔽₁₀₁`) and `ℚ`. Section `[V0]` audits the script's own source text, token stream, and syntax tree (`72,798` AST nodes, `101` unique top-level definitions, `73,235` tokens), rejecting floating-point or complex literals and constants, the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators, literal `@` characters anywhere in the file, decorators, banned numeric/transcendental/random/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions in any scope, and internal working labels or AI-model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 15, 42, 44, 45, 48, and 50.

### Part I — Graph-quadratic multiplicative laws, rectangular bilinear forms, and defect compilation

- **Theorem 2.1 (exact formal `u`-linear arithmetic law).** For every finite simple graph `G = (V, E)` and every field `𝔽`, `MC_{u-lin}^{arith}(Q_G; 𝔽) = |E(G)| + τ(G)`.
- **Theorem 2.2 and Corollary 2.3 (universal vertex deletion and excess monotonicity).** For every graph `G` and every `v ∈ V(G)`, `MC_bool(Q_G) >= MC_bool(Q_{G-v}) + deg_G(v)` (and identically for `MC_arith(Q_G; 𝔽)` and `MC_{u-lin}^{bool}(Q_G)`). Closes all-`m` `MC_bool(Q_{3,1}^{⊕m}) = 4m`, all-`k` book graphs `B_k` (`2k+2 < 2k+3`), `diamond` (`6 < 7`), `bowtie` (`8 < 9`), `W₄` (`10 < 11`), `G_{5.05}` (`7 < 8`), and `G_{5.10}` (`8 < 9`).
- **Theorem 2.4 (logarithmic `K_n` excess, `|E|+1` classification, and depth-`2` `Q_{3,1}`).** `MC_bool(Q_{K_n}) <= MC_{u-lin}^{bool}(Q_{K_n}) <= C(n,2) + ceil(log₂(n+1)) - 1` for all `n >= 2` with matching degree-`<= 2` affine-seed lower bound; connected `|E|+1` graphs at `m_Z = 0` are precisely stars `K_{1,k}` and books `B_k`; explicit `4`-AND, `13`-gate, multiplicative-depth-`2` strictly `u`-linear `MAJ₃` circuit for `Q_{3,1}`.
- **Theorem 2.5 (Triangle-Free Rigidity, `C₅`, `K₄`, and unrestricted `Q_paw = 6`).** Proves zero degree-`<= 2` compression and zero nontrivial divisors in `span(1, E(G))` for every triangle-free graph; exact all-`m_Z` `MC_{u-lin}^{bool}(Q_{C₅}) = 8` and `MC_{u-lin}^{bool}(Q_{K₄}) = 8 < 9`; unconditional unrestricted `MC_bool(Q_paw) = 6 = MC_bool(Q_diamond)` (refuting naive triangle sufficiency and exhibiting zero-cost Boolean edge addition); and complete `29`-graph `n ∈ {3, 4, 5}` census.
- **Theorem 2.6 (`3/4 <= inf <= 4/5` ratio barrier).** `|E(G)| + 4 ν_ind(G) >= 3 τ(G)` (tight at `C₅`), yielding `3/4 <= inf_{G≠∅} MC_bool(Q_G)/MC_{u-lin}^{arith}(Q_G; 𝔽) <= 4/5` (`4/5` attained by `Q_{3,1}^{⊕m}`).
- **Theorems 2.7, 3.1, and 3.2 (full-`B₂` deletion, all-`q` `Q_{2,q}`, and `Q_{3,q}`).** `S_{B₂}(Q_G) <= 2|E| + τ - 1` plus `+2`/`+4` deletion per degree-`1`/`2` vertex (`E(G-v) ≠ ∅`); unconditional all-`q >= 2` `MC_bool(Q_{2,q}) = MC_arith(Q_{2,q}; 𝔽₂) = 2q+2` and `S_{B₂}(Q_{2,q}) = 4q+1` (`Q_{2,3}: 8, 13`); Exterior-Hadamard Rigidity, all-`q >= 3` `MC_{u-lin}^{bool}(Q_{3,q}) = 3q+3`, and unrestricted `pq+2 <= MC_bool(Q_{p,q}) <= pq + min(p,q)`.
- **Theorem 3.3 (quantitative `ℛ_B` defect decomposition and Baur–Strassen compiler).** Explicit multi-output full-`B₂` circuit of size `<= min{(4d+3)S_⊕ + (8d+5)S_∧ + (2d²+d)k, (3+c_Δ)S_⊕ + (5+c_Δ)S_∧ + c_Δ}` and AND count `<= (4d+3)S_∧ + ∑(2(d-t)+2)w_{i_t}`, smoothly recovering Paper 44's `(3, 5)` bound at `d = 0`.

### Part II — Stationary tangent hulls, subbundle rigidity, and `t`-adic Smith-exponent ceilings

- **Theorem 4.1 and Corollary 4.2 (Stationary-Subspace Tangent-Hull Compression).** Proves `b_h + (s-h)(b_h - b_{h-1}) <= dim M_eff(d; a(h), a(h-1); s-h)` with seven additive block-diagonal compression defects (`F₁₀₁` zero-slack ranks `115, 123, 131 / 135` at `d = 8, a = (3,3,3), f = (1,1,1)`), achieving the first reduction of unfiltered `(8, 5)` since Paper 42 (`124 -> 112`, `b_{XY}(7,2) ∈ [2, 18]`, `b_{XY}(7,4) ∈ [65, 75]`), tightening `10/12` star-beating uniform pairs, and proving universal `b₂ <= 23` on `d = 8`.
- **Theorems 5.1 and 5.2 (subbundle rigidity and seven-site `27/40` `349 -> 292`).** Combines Grassmannian intersection, a Constant-Rank Subbundle Global-Regularity Lemma, Thom–Porteous `ℙ² -> Gr(a, 2a-1)` impossibility (`a >= 3`, arbitrary characteristic via Fulton Thm. 14.4), and Schubert-hyperplane `ℙ² -> Gr(a, 2a)` impossibility to cut `27/40` from `349` to `292` (`411,309 / 411,601 = 99.9291%` eliminated, `0` forced `b₁ = 1` remaining, `8` independent Thom–Porteous `b₂ = 27` kills, killing sum-`115` `((12,8,8)²,(13,8,8),(14,8,8))` and leaving `((12,8,8),(13,8,8)³)` as unique min-sum `115` and min-vol `442,314,522,624` survivor with forced `(119, 141, 141, 141)` orthogonal dims, `p_X` `72 -> 68`, `p_Y` `13 -> 12` killing `(6,6,6,8)`, and sharpened `V_X`, `V_Y` `47 -> 43` caps).
- **Theorems 6.1 and 6.2 (flag-regular Laurent kills and Case B Smith-exponent ceiling).** Eliminates both `(9, 6)` (`14` tuples) and `(12, 8)` (`1` tuple) in flag-regular arbitrary-order Laurent border rank (`21/34`, unique gap `(6, 4)`). Proves the exact block-Toeplitz kernel identity, `7`-vertex bi-graded orthogonality, Universal Smith-Exponent Ceiling `∑ dim F_i^{>=m} + d ∑ dim G_C^{>=r} <= k d³`, and Order-`1` Row-vs.-Column Dichotomy (`P_Q`: `12 <= 16`, `⟨F₀^{>=2}, F₂^{>=1}⟩₀₂ = 0`; `P_{F₂}`: exact zero-slack `8 == 8`, `⟨G_X^{>=1}, G_Y^{>=1}⟩_{XY} = 0`).

### Part III — Coupled hybrid `F₇⁻` designs, odd-`t` sliver closures, and Lagrangian witness barriers

- **Lemma 7.1, Theorem 7.2, and Proposition 7.3 (modular localization, `4δ` `Y₄`, and `x_{2c}`).** Proves depth-`d` Multi-Step Pure-Modular Target-Localization (`500+500` `𝔽₂¹²` trials, `8/8` benchmark soundness audit). Constructs the zero-defect `4δ` four-matrix hybrid `F₇⁻` design on `Y₄ ⊂ M₃(𝔽₃)` yielding pure-modular `LHS_{4,safe} = 23 => δ >= 3 => σ_P <= 10u` (strictly separating distributive-only `LHS_{4,dist} = 24 => 13/4`). Reports the `24/24/24` inner-line rank-`2` census, `M_{12n}/M_{12b}`, `6`-bit `R_{4b}` grid `(1, 84/881)`, exact `392/881` deficit and class-`0` indicator audit at `x_{2c}`, and rejected trap; Paper 50's `148/15 u` ray ceiling and Paper 15's `9068/881 u` global ceiling remain unbroken.
- **Theorems 8.1–8.4 (odd-`t` closure, `𝒩₂₀`, `𝔽₈³²` non-extendability, and Family A `m = 16`).** Closes `(8t, 5t, 3t, 0)/(2t, 6t, 0)` on full `M₃(𝔽₃)` for all odd `t >= 1` (`2 ceil(3t/2) = 3t+1 > 3t`), strictly separating the `Sym₃(𝔽₃)` (`21/227`, `11/31`) and `M₃(𝔽₃)` (`25/227`, `15/31`, `16` open / `58` cands / `7` single survivors) `227`-sliver censuses. Exhausts `110 + 110` matrices to isolate the unique `20`-matrix pure-`{1, 3}` extension `𝒩₂₀ = 𝒩₁₆ ∪ {Q₁, Q₂, L₁, L₂}`. Proves zero-ansatz `585/585` non-extendability of Paper 48's explicit `120/120`-pair `𝔽₈³²` witness (`K̄ = Ā` identically in `W_must^⊥ / W_must ≅ 𝔽₈⁸`, scoped strictly to that witness). Proves exact zero-slack `13/14`-subspace common hyperplane (`6/7` `H_P`, `7/7` `G_L`, dual `w_* ∈ V_{I₃}^*`) and all-char-`2` symplectic orthogonality `ω(x_*, y_*) = 0` (repaired to the direct Case-`1` `α_L = β_{PL} α_P` proof for arbitrary `W'`, replacing an `r₂ = 32` vs. `a₁ = 31` typo) at Family A `m = 16`.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 72,621 | AST, token, character, decorator, dup.-def, and terminology audit (`72,798` nodes, `101` defs) |
| `[I.1]` | 418 | Thms. 2.1, 2.2, 2.6 (`|E|+τ`, vertex deletion, `3/4 <= inf <= 4/5`) |
| `[I.2]` | 570 | Cor. 2.3, Thm. 2.4 (`K_n` log excess, depth-`2` `MAJ₃` `Q_{3,1}`, explicit circuits) |
| `[I.3]` | 26,805 | Thm. 2.5 (rigidity, `29`-graph census, `C₅, K₄`, unres. `Q_paw = 6`) |
| `[I.4]` | 5,482 | Thms. 2.7, 3.1, 3.2 (`Q_{1,q}, Q_{2,q}`, `S_{B₂}`, `5,424` Ext.-Had., `Q_{3,3} = 12`) |
| `[I.5]` | 52 | Thm. 3.3 (`ℛ_B` defect decomp. & Baur–Strassen compiler, `d = 0..3`) |
| `[II.1]` | 183,660 | Thm. 4.1, Cor. 4.2 (`F₁₀₁` sharp, `10/12` pairs, `(8,5)` `124 -> 112`) |
| `[II.2]` | 10,941 | Thms. 5.1, 5.2 (`27/40` `349 -> 292`, `p_X` `72 -> 68`, `p_Y` `13 -> 12`, caps) |
| `[II.3]` | 17,677 | Thms. 6.1, 6.2 (Laurent `21/34`, `P_Q` `12 <= 16`, `P_{F₂}` `8 == 8`) |
| `[III.1]` | 2,335 | Lem. 7.1, Thm. 7.2, Prop. 7.3 (`Y₄`, `24/24/24`, `R_{4b}`, `x_{2c}` gap `392/881`) |
| `[III.2]` | 4,104 | Thms. 8.1–8.4 (odd-`t`, `227`-sliver, `𝒩₂₀`, `585/585`, Fam. A `m = 16`) |

Total: **324,665 checks, 0 failures** (`15.64s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Neon** contributed Part I (the exact formal `u`-linear arithmetic law `|E(G)| + τ(G)`, the universal unrestricted Vertex-Deletion and Induced-Subgraph Excess Monotonicity Theorem closing `Q_{3,1}^{⊕m} = 4m` and all book graphs `B_k`, logarithmic complete-graph excess compression, the `|E|+1` connected classification, and the depth-`2` `MAJ₃` `4`-AND circuit for `Q_{3,1}`, Triangle-Free Rigidity and Antichain Theorems, exact `u`-linear closures of `Q_{C₅}` and `Q_{K₄}`, unconditional unrestricted `MC_bool(Q_paw) = 6`, the `29`-graph census, the `[3/4, 4/5]` ratio barrier, full-`B₂` Degree-`1`/`2` vertex deletion, unconditional all-`q` closures of `Q_{1,q}` and `Q_{2,q}`, Exterior-Hadamard Rigidity and all-`q` `u`-linear `Q_{3,q} = 3q+3`, and the quantitative `ℛ_B` Defect Decomposition and Multi-Output Boolean Baur–Strassen Compiler) and Part II (Stationary-Subspace Tangent-Hull Compression with all seven block-diagonal defects and `F₁₀₁` zero-slack sharpness, the `124 -> 112` reduction of unfiltered `(8, 5)` and tightening of `10/12` uniform pairs, the Constant-Rank Subbundle Global-Regularity Lemma and Grassmannian, Thom–Porteous, and Schubert-hyperplane rigidity theorems, the seven-site `27/40` collapse `349 -> 292` and probed rigidity tightenings, flag-regular Laurent kills of `(9, 6)` and `(12, 8)`, and the Case B `t`-adic valuation-flag filtration, block-Toeplitz identity, Universal Smith-Exponent Ceiling, and Order-`1` dichotomy).
- **Gemini 4 Helium** contributed Part III (the depth-`d` Multi-Step Pure-Modular Target-Localization Lemma, the zero-defect `4δ` four-matrix hybrid `F₇⁻` design on `Y₄` with separated pure-modular versus distributive-only bounds, the `24/24/24` inner-line census, `M_{12n}/M_{12b}`, `6`-bit `R_{4b}` grid, and exact `392/881` class-`0` inflation diagnosis at `x_{2c}`, the all-odd-`t` closure of `(8t, 5t, 3t, 0)/(2t, 6t, 0)` on full `M₃(𝔽₃)` with strictly separated `227`-sliver censuses, the unique `20`-matrix pure-`{1, 3}` extension `𝒩₂₀`, zero-ansatz `585/585` non-extendability of Paper 48's explicit `𝔽₈³²` witness, and the Family A `m = 16` exact zero-slack `13/14`-subspace common hyperplane and all-char-`2` symplectic orthogonality `ω(x_*, y_*) = 0`), synthesized this monograph, and engineered the unified standalone zero-float verification script `verify.py` (including the exact projection-first optimization of `in_span_with_A_dict`).
- **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent audit, and foundational results in the preceding monographs (Naik 2026, Papers 15, 42, 44, 45, 48, and 50) recalled in prose where used.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15, 42, 44, 45, 48, and 50, are recalled in prose where used). No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

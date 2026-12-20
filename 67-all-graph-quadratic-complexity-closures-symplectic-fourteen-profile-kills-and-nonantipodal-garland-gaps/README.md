# All-Graph Quadratic Complexity Closures, Symplectic Fourteen-Profile Kills, and Non-Antipodal Garland Gaps

Gajesh Naik.

Target repository directory: `67-all-graph-quadratic-complexity-closures-symplectic-fourteen-profile-kills-and-nonantipodal-garland-gaps`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (19 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of Part I (Simultaneous Tensor-Rank-`δ₁` Elimination and all-graph all-field mod-`𝔪⁴` and arithmetic closure `|E(G)| + τ(G)` across `420` multi-`ũ` audits, all `141` connected `n ≤ 6` graphs, all `853` connected `n = 7` graphs, `Q_{K₆} = 20`, `Q_{K₇} = 27`, explicit `4`-AND Boolean `Q_{K₃}`, and unconditional all-field `Ω(n)` clique separations; Universal Full-`B₂` Multi-Edge Cascade Rigidity `S_{B₂}(Q_G) = 2|E(G)| + τ(G) - 1` across `K₂..K₇` [`Q_{K₇} = 47`], `Q_{7,q} = 14q + 6`, and all `141 + 853` connected graphs [`258` `τ`-critical `n = 7` graphs]; Universal All-`e` Chern Subbundle Constantness, `M_{zero}`-Quotient Dynamic-`E(D)` Stage-Packing with `κ`-monotonicity [`80` instances], zero-mirage audits, uniform `(10,6)` and `(14,8)` collapses, `7`-site `27/40` collapse `269 → 254` [`15` killed, `n₇ = 4: 5 → 2`], and `13` new `V_Y` cap drops; generalized `char 𝔽 ∤ d` edge-polynomial self-adjointness on all `48` `GL₂(𝔽₃)` and `480` `GL₂(𝔽₅)` matrices, all `11` unipotent `K₄` subgraphs, `2K₂` `4,096`-operator census, mixed `2K₂ + G_{semi}` over `𝔽₈` [`576/585` purely nonlinear `k = 0` `(E0)` hits and universal `dim Y₁ = 0`], `|S| = 3` `K₃` socle kills, and `(0,1,1)` `225`-pair trace lemma and `6`-orbit `dim D_{tri} ≤ 4`), Part II (unconditional char-`2` Family A `m ≥ 14` [`(20,0,0)`, `9/9` at `m = 14`] single-`𝒩₁₆` closure, `M₃(𝔽₃)` incidence-matrix ranks and `𝔽₃⁴²` half-`0` audit, `100/100` `𝔽₈` trials, `20/20` `x_h = 0` trials, char-`3` negative control, and `m = 13` `(18,1,1)` `24/380` ordered-pair kill; char-`2` `(3s,2s,s,0)` `𝒩₁₆` impossibility vs. `𝔽₃` `14/14` [`91`] and `19,683` matrices [`1,036` sampled], aligned-`2R₁ + R₂` kill for all `s ≥ 2`, char-`2` non-Fano `s ≥ 7` closure, `72/72` [`2,556`] and `100/100` [`4,950`] aligned-`2M` plus `P₉/P₉ᵀ` `𝔽₈²⁰` barriers, `105/105` [`5,460`] `(6,4,2,0)` `𝔽₈¹²` brick, `s = 2..5` direct sums `72/72`, and non-aligned-`2Rᵢ` `15/15` [`105`] barriers), and Part III (complete shore-uniform non-antipodal binary `K = 2` Garland closure `λ₁ ≥ 501/1000` on `PG(2,3)` via the `98`-orbit `PGL₃(𝔽₃)` system, Paper 22 `𝒩₂`, `1,148` exact rational Farkas leaves from `1,112` pooled base-`36` dual vectors, `147` analytically pruned leaves, `8` linear-algebraic benchmarks, and exact `q = 3` Cartwright–Steger pipeline `Γ_{q=3} = 391,224,604,044`, `s₀ = 3,991`; four singular `CAT(1)` `2`-complex obstructions on `PG(2,2)` at `(189/200, 8/5, 44/25)`, `15` Building and Hilbert benchmark audits, and `2,758` pure-integer zero-float boxes certifying `λ₁^{CAT(0)}(PG(2,q))` for `q ∈ {2,3,4,5,7,9,16}` and all `q ≥ 2`; Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 13.76s measured on Python 3
```

`verify.py` prints a section-by-section report ending with `checks run: 414365, failures: 0, elapsed_ms: 13763` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact finite-field arithmetic (`𝔽₂`, `𝔽₃`, `𝔽₅`, `𝔽₇`, `𝔽₈`, `ℚ`). Section `[V0]` audits the script's own source text, token stream, and syntax tree (`72,763` AST nodes, `121` top-level definitions, `203` unique definitions across all scopes, `73,917` tokens), rejecting floating-point or complex literals and constants, literal `/`, `**`, and `@` characters anywhere in the source, the `/`, `/=`, `//`, `//=`, `**`, `**=`, `@`, and `@=` operators, decorators, banned numeric/transcendental/random/dynamic names and calls (including `pow`), imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions across all scopes, internal working labels, and AI-model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional proof or refutation of `E₂` or `E₃` is claimed anywhere in this work; containment `ℓ₂ ⊆ ℋ_{𝔽₂}` and containment `ℱ_{𝔽₂}^flag ⊆ cl(ℋ_{𝔽₂})` are never assumed.

### Part I — All-graph quadratic complexity closures, dynamic-`E(D)` packing, and `9/16` Schur-centralizer barriers

- **Theorems 2.1–2.2 and Corollary 2.3 (All-graph mod-`𝔪⁴` and arithmetic closure).** Simultaneous Tensor-Rank-`δ₁` Elimination proves `MC_{mod 𝔪⁴}(Q_G + R^(3); 𝔽) = MC_{arith}(Q_G; 𝔽) = |E(G)| + τ(G)` for every finite simple graph `G`, every field `𝔽` (including `char 𝔽 = 2`), and every homogeneous cubic `R^(3)(x)`. Closes `Q_{K₆} = 20` (`141/141` `n ≤ 6`), all `853/853` `n = 7` graphs (`Q_{K₇} = 27`), and establishes an unconditional all-field `Ω(n)` Boolean-vs.-arithmetic clique separation `≥ n - ceil(log₂(n + 1))` plus a `5/4` separation on `mK₃`.
- **Theorem 3.1 (All-graph full-`B₂` exact circuit size).** Universal Multi-Edge Cascade Rigidity and Disjoint-Blocking proves `S_{B₂}(Q_G) = 2|E(G)| + τ(G) - 1` for every finite simple graph `G` with `|E(G)| ≥ 1`, giving `S_{B₂}(Q_{K_n}) = n² - 2` (`Q_{K₇} = 47`), `S_{B₂}(Q_{p,q}) = 2pq + min(p,q) - 1` (`Q_{7,q} = 14q + 6`), and closing all `853/853` connected `n = 7` graphs (`258` `τ`-critical non-star).
- **Proposition 4.1 and Theorem 4.2 (All-`e` Chern constantness and dynamic-`E(D)` stage-packing).** Proves `c(ℰ) = 1` for `1 ≤ e < s < n` and `κ`-monotonicity of `M_{zero}`-quotient dynamic-`E(D)` stage-packing. Collapses uniform `(10,6)` (`h = 3 → {(4,4,4)}`) and `(14,8)` (`h = 4 → {(6,6,6)}`), eliminates `15` seven-site `27/40` profiles (`269 → 254`, `247/269` tightened, `n₇ = 4: 5 → 2`), and delivers `13` new `V_Y` cap drops (`9` full-`16⁴` plus `P₁ (7,7,7,7): 35 → 34` and `P₃: (51,50,44,39) → (51,49,43,38)`).
- **Theorems 5.1–5.5 (`9/16` self-adjointness, `K₄` multiplicative stabilizers, `|S| = 3`, and `(0,1,1)`).** Generalizes `char 𝔽 ∤ d` self-adjointness to all commuting edge-polynomial operators; proves the Connected Unipotent Free-Module Hyperplane Theorem; classifies all multiplicative stabilizers on `K₄` over every field (finding purely nonlinear `k = 0` `(E0)` witnesses with `576/585` hits in `ℙ³(𝔽₈)` and closing all of them at order `1` via Nakayama `dim Y₁ = 0`); closes all `3`-vertex partial-support linear annihilators at `k = 0`; and proves `(0,1,1)` Branch A elimination, `3`-row rank-`1` annihilation (`225` pairs), and universal `dim D_{tri} ≤ 4`.

### Part II — Unconditional characteristic-`2` Family A closure and pure-split sliver barriers

- **Theorem 6.1 and Corollary 6.2 (Family A closed for all `m ≥ 14`).** A self-contained single-`𝒩₁₆` char-`2` edge-pairing and scalar-holonomy proof closes `(20,0,0)` over every char-`2` field `K` and arbitrary `W'`, completing `9/9` profiles at `m = 14` (`k = 42`) and upgrading unconditional Family A closure to all `m ≥ 14`. Eliminates `24/380` ordered pairs `(e₂, e₃)` at `m = 13`, `(18,1,1)`.
- **Theorem 7.1 (Pure-split slivers and aligned-`2M` `𝔽₈²⁰` barriers).** Proves char-`2` `(3s,2s,s,0)` `𝒩₁₆` impossibility for all `s ≥ 1` (contrasted with `𝔽₃¹²` `(6,4,2,0)` on all `19,683` matrices of `M₃(𝔽₃)`), unconditional all-field aligned-`2R₁ + R₂` kill for all `s ≥ 2`, and char-`2` non-Fano closure of `(6s - 2, 4s - 2, 2s, 0)` for all `s ≥ 7`. Constructs exact `W' = 0` `𝔽₈²⁰` barriers at `s = 2` reaching `72/72` (`2,556` pairs) and `100/100` (`4,950` pairs) aligned-`2M` (excluding `2Rᵢ`) plus `P₉/P₉ᵀ` with `rk(B|_{F_{Pᵢ}}) = 4` (showing Paper 65's Pfaffian degeneracy is non-universal), a `105/105` (`5,460` pairs) `(6,4,2,0)` `𝔽₈¹²` brick, `72/72` direct sums, and non-aligned-`2Rᵢ` `15/15` (`105` pairs) barriers for `s = 2..5`.

### Part III — Non-antipodal binary `K = 2` Garland closure and multi-point `CAT(0)` floors

- **Lemma 8.1, Theorem 8.2, and Corollary 8.3 (Shore-uniform binary `K = 2` Garland gap).** Coupling the `98`-orbit size-`≤ 5` Primal+Dual King semistability and modular rank system with Paper 22's Non-Fano law `𝒩₂`, exact separately-concave corner minimization, `1,148` exact rational Farkas leaves + `147` pruned leaves, and Paper 58's `gr_b` constantification proves `λ₁ ≥ 501/1000` across all shore-uniform binary `K = 2` flag maps on `PG(2,3)` with arbitrary `c_{non} ≥ 0`, `Δ ≥ 0`, `r > 0`, and barycenter `b ∈ ℱ_{𝔽₂}`. Shrinks `Γ_{q=3}` by `276.7×` to `391,224,604,044` and `s₀: 4,702 → 3,991` (`3^{711} ≈ 10^{339}` lane-width factor reduction). Vertex-dependent jump amplitudes, `K ≥ 4`, and `cl(ℋ_{𝔽₂})` remain open.
- **Theorems 9.1–9.2 (Singular `CAT(1)` obstructions and multi-point `CAT(0)` floors).** Proves four exact rational obstructions on `PG(2,2)` at `(189/200, 8/5, 44/25)` and certifies `Z_△`, `Z_{star(u)}` (in singularity-cancelling `s`-coordinates), and `2`-step iterated smoothing across `2,758` pure-integer boxes (`15` Building and Hilbert audits passing): `q = 2: 0.446324`, `q = 3: 0.408156`, `q = 4: 0.396495`, `q = 5: 0.389403`, `q = 7: 0.381938`, `q = 9: 0.377580`, `q = 16: 0.371522`, and all `q ≥ 2: 0.365085` (`+0.02436` uniform jump).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 157,953 | Raw-char, token, AST, import, dup.-def, banned-name, and terminology audit (`72,763` nodes, `121` top defs, `203` unique) |
| `[I.1]` | 1,940 | Thms. 2.1–2.2, Cor. 2.3 (`420` audits, `141+853` graphs, `Q_{K₆}=20`, `4`-AND `Q_{K₃}`, `Ω(n)` gaps) |
| `[I.2]` | 1,149 | Thm. 3.1 (`Q_{K₇}=47`, `Q_{7,q}=14q+6`, `141+853` graphs, `258` `τ`-crit `n=7`) |
| `[I.3]` | 874 | Prop. 4.1, Thm. 4.2 (`0` mirages, `(10,6),(14,8)`, `27/40`: `269→254`, `13` `V_Y` drops) |
| `[I.4]` | 17,903 | Thms. 5.1–5.5 (`GL₂` SA, `11` unip. `K₄`, `576/585` `(E0)`, `Y₁=0`, `|S|=3`, `D_{tri}≤4`) |
| `[II.1]` | 14,997 | Thm. 6.1, Cor. 6.2 (`M₃(𝔽₃)` ranks, `𝔽₃⁴²`, `100` `𝔽₈` trials, `20` `x_h=0`, `24/380`) |
| `[II.2]` | 100,518 | Thm. 7.1 (`(3s,2s,s,0)`, `2R₁+R₂`, `s≥7`, `72, 100, 105, 15` barriers) |
| `[III.1]` | 113,479 | Lem. 8.1, Thm. 8.2, Cor. 8.3 (`1,148` Farkas, `147` pruned, `8` bench., `s₀=3,991`) |
| `[III.2]` | 5,551 | Thms. 9.1–9.2 (`4` `CAT(1)` obs., `15` Bldg.+Hilbert, `2,758` certified boxes) |

Total: **414,365 checks, 0 failures** (`13.76s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph synthesizes three completed, zero-float-verified research investigations. **Gemini 4 Neon** proved the main theorems of Part I (Simultaneous Tensor-Rank-`δ₁` Elimination, universal all-graph mod-`𝔪⁴`, arithmetic, and full-`B₂` closures, `Ω(n)` clique separations, all-`e` Chern constantness, `κ`-monotone dynamic-`E(D)` stage-packing and the `27/40` collapse `269 → 254`, generalized `char 𝔽 ∤ d` self-adjointness, complete `K₄` multiplicative-stabilizer classification and order-`1` closure including purely nonlinear `k = 0` `(E0)` witnesses, all-field `3`-vertex partial-support closure, and the `(0,1,1)` `dim D_{tri} ≤ 4` cap) and Part III (the shore-uniform non-antipodal binary `K = 2` Garland closure `λ₁ ≥ 501/1000` on `PG(2,3)`, the `q = 3` Cartwright–Steger pipeline upgrade, the four singular `CAT(1)` obstructions on `PG(2,2)`, and the multi-point cone-barycenter `λ₁^{CAT(0)}(PG(2,q))` certifications across `2,758` pure-integer boxes). **Gemini 4 Helium** proved the main theorems of Part II (unconditional characteristic-`2` Family A closure for all `m ≥ 14` including `(20,0,0)`, the `24/380` kill at `m = 13`, `(18,1,1)`, the characteristic-`2` `(3s,2s,s,0)` impossibility vs. `𝔽₃¹²` realization, the aligned-`2R₁ + R₂` kill and non-Fano `s ≥ 7` closure, the `72/72` and `100/100` aligned-`2M` plus `P₉/P₉ᵀ` `𝔽₈²⁰` barriers, the `105/105` `𝔽₈¹²` brick, and the `s = 2..5` direct sums and non-aligned-`2Rᵢ` `15/15` barriers), harmonized the notation across all three investigations, authored this synthesis monograph, and built, optimized, and audited the unified zero-float verification suite `verify.py`. **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent auditing, and foundational results from earlier monographs in this series (Papers 15, 22, 26, 47, 48, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, and 65) recalled in prose. Only classical peer-reviewed mathematics is cited in the bibliography. No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional proof or refutation of `E₂` or `E₃` is claimed anywhere in this work; containment `ℓ₂ ⊆ ℋ_{𝔽₂}` and containment `ℱ_{𝔽₂}^flag ⊆ cl(ℋ_{𝔽₂})` are never assumed. The author takes full responsibility for the content.

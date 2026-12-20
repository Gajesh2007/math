# Triangular Unit-Diagonal Splittings, Twisted Morita Rigidity, and Exact Octonion Transpose Ranks

Gajesh Naik.

Target repository directory: `69-triangular-unit-diagonal-splittings-twisted-morita-rigidity-and-exact-octonion-transpose-ranks`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (21 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of Part I (`Tri-BUD` HN energy audit on `M_4(𝔽₂)`, asymmetric `M_5(𝔽₂)` tight witness `100 = 10²` vs. `150`, `SBUD` Koszul limit `κ → 1/2`, balanced `2 - O(M₀^{-1/3})`, `3-BUD`, Koszul/`SWAP_M`/Plücker/Hurwitz checks; double-exterior Koszul `𝒦_{1,2}, 𝒦_{1,3}`, factorized linear-flattening barrier on `96 × 96` `X_Φ` mod `2` and `3`, `M = 9` entangled rank-`1` saturation, balanced `(2,2,2,2)` `C₄`-MPO over `𝔽₃`; `5G_SBUD` `b₂`-first RREF matrix audit mod `2` and `3`, exact zero-float sweeps at `n = 10` [`55,995` tuples], `n = 11` [`78,729` tuples, unconditional all-`m` closure past `3869/500 = 7.738 > 433/56 > 6 + √3`, killing both Paper 65 `n = 11` barriers], and `n = 12` [`107,710` tuples], plus exact `n = 12, m = 0` `(88,88,88)` sharpness across all `2,048` integer `(A₁, B₁ ≥ 2)` pairs and continuous `κ = 1/2` minimum `√257/16 > 1`; Koszul-optimal stripped-core staircase duals [`K = 6, t = 1..10`, killing `t = 9, n = 108` in `2` cuts; `K = 8, t = 1..4`; `K = 3,5,7,9`; `K = 6, n = 6, c = 43`], primal `κ = 1/2` feasibility, and universal unit-weight arbitrary-mixture exclusion for all `n = 1..16` across `24,156` tuples plus `n = 17, m₀ = 17` crossing), Part II (zero-float Plackett `s = 1` Gaussian enclosure, `> 4.77×` slice separation vs. `𝒫_{char2}`, universal char-`2` `8/21 ≤ m ≤ 13/21`, `B₁ ∈ ℬ_{h₁}`, `4`-level elation rank bound, `Sym⁵`/`Sym⁸` `Φ²` audit, char-`3` tensor-power decay, `3¹⁴` mixed-level Non-Fano scan; full `SL₃(𝔽₃)`-twisted `𝔽₂`-Morita rigidity [`1,729` primal classes `{3:1728, 432:1}`, `Aut = C₃`, `1,586` dual classes `{3:1584, 432:2}`, `24/24` `S₄`-twisted Pillar-4 `Hom = 0` rank `1,440/1,440`]; unconditional `K → ∞` spike-free bridge exponents [`e_final = 1/16 > 0`], corrected `6`-defect char-`2` quadrangle ceiling `11/12 + (357/4)δ`, and perturbed `V₂₃` stress test; Sylow-`2` `SD₁₆` projectivity and complete elimination of `P₁(80)`, `P₁₂(64)`, and `P₂₆(144)` [`J₁₄₄` duality across `43,384` free submodules = `0` hits]), and Part III (all-`w` clique-sum identity `w = 2..9`, `Q_{K₈}` tightness across all `8` weights, `MC_bool(Q_{K₇} ⊕ u₀₁x₀) = 24`, `100%` [`10,795/10,795`] `m_Z = 0` on `Q_{K₈}` and `n ≥ 8`, `148.3×` half-`u` kill jump [`2,988,441,345 / 68,451,041,025`], all-`n` `u`-linear clique law witnesses `n = 1..8`, `K₄` `511`-coset check; `Q_{C₅}` `100%` [`155/155`] `m_Z = 0`, `601/961` half-`u`, `MC_{u-lin}^{bool}(Q_{C₅}|_{11111=0}) = 8`, exact `MC_bool(Q_{3,3}|_{x₀=y₀}) = 11` vs. `9`-AND pasting obstruction, `100%` [`651/651`] `m_Z = 0` on `Q_{3,3}`, `16.0×` half-`u` jump [`25,921/32,193`]; all-field `q = 1` fixed-space audit, `5`-line `(p+1)q ≥ M(N-p)` sharp on Koszul `(M,1)`, zero-mirage DP [`17/17` witnesses], exact `(5,5;4,4)`, `(7,7;5,5)`, `(8,8;7,7)`, `(8,8;8,7)` dead, Zorn `𝕆_s(ℤ)` `(8,8;8,8)` over `ℤ, 𝔽₂, 𝔽₃, 𝔽₁₀₁` giving exact `R₃(𝔽) = 8`, `R(D;𝔽) ≥ D` for `D ∈ {3,4,5,8..20}`, and higher-slack DVR SNF pivot-block certificate; Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 9.10s measured on Python 3
```

`verify.py` prints a section-by-section summary ending with `checks run: 576629, failures: 0, elapsed_ms: 9098` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is strictly float-free, using only `int`, `bool`, `fractions.Fraction`, and exact finite-field arithmetic (`𝔽₂`, `𝔽₃`, `𝔽₆₄`, `𝔽₁₀₁`, `ℚ`). Section `[V0]` audits the script's own raw source, token stream, and AST (`52,899` nodes, `105` top-level definitions, `138` unique definitions across all scopes, `53,255` tokens), rejecting floating-point or complex literals and constants, literal `/`, `**`, and `@` characters anywhere in the source, the `/`, `/=`, `//`, `//=`, `**`, `**=`, `@`, and `@=` operators, decorators, banned calls (`float`, `complex`, `eval`, `exec`, `compile`, `__import__`, `round`, `pow`), imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions across all scopes, forbidden year labels, internal working nicknames, and AI-model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound, no unconditional proof of `R₃² ∉ cl(ℱ_{𝔽₂})`, and no proof or refutation of `E₂` or `E₃` is claimed anywhere in this work; containment `ℓ₂ ⊆ ℋ_{𝔽₂}` and containment `ℱ_{𝔽₂}^flag ⊆ cl(ℋ_{𝔽₂})` are never assumed.

### Part I — One-sided triangular block-unit-diagonal splittings, flattening barriers, and finite-`n` `Y₅` closures

- **Theorems 1.1–1.2 (`Tri-BUD`, `SBUD`, and `3-BUD`).** Proves `r(∑ d_i + 2 ∑_{i<j} rk(M_{i,j})) ≥ (∑ d_i)²` over every field `𝔽` using only the strict upper triangle (sharp `M₅(𝔽₂)` witness `100 = 10²` vs. `150`). `Γ_{A₁}` re-splitting yields `SBUD` converging to the sharp Koszul limit `κ → 1/2` and `(P + Q)/N₀ ≥ 2 - O(M₀^{-1/3})` over every `𝔽` (`1.92848` at `M₀ = 65,536`).
- **Theorems 2.1–2.2 (Linear bi-rank flattening dichotomy).** Double-exterior Koszul `𝒦_{k,l}` separates pure rank-`(1,q)` tensors (`9 < 16` at `𝒦_{1,2}`, `9 < 24` at `𝒦_{1,3}`), whereas the four-line barrier `c_A(Φ ⊗ I_N) c_B(Φ ⊗ I_N) ≥ rk(Φ(I_M))²` plus entangled rank-`1` (`M = 9`) and balanced `(2,2,2,2)` `C₄`-MPO saturation over `𝔽₃` blocks `α(K) > 1` for every factorized linear flattening.
- **Theorems 3.1–3.2 (`5G_SBUD`, unconditional `n = 11` closure, and `n = 12` ceiling).** Proves `Q_{Y₅}^{(11)}(3) > 3869/500 = 7.738 > 433/56 > 6 + √3` unconditionally across all `m`, `K_{prof}`, and `𝔽` (`max = 0.983482 < 1` across `78,729` tuples, killing both Paper 65 `n = 11` barriers). Pairs this with exact `n = 12` sharpness on `(88,88,88)` (`min = √257/16 > 1` across all continuous scales at `κ = 1/2`).
- **Theorems 4.1–4.2 (Stripped-core staircases and `n ≤ 16` mixtures).** Achieves `W ~ K · 4^t` (even `K`) and `√(K² - 1) · 4^t` (odd `K`), killing Paper 65's first survivor `K = 6, t = 9` (`n = 108`) in two cuts (`W ≥ 1,572,856`, `Q ≥ 7.73847 > 433/56`) up to the exact Koszul ceiling `t = 10` (`n = 120`), and excluding arbitrary stripped mixtures for all `n = 1..16` across `24,156` tuples (`max = 0.943075 < 1`).

### Part II — Twisted `𝔽₂`-Morita rigidity, spike-free extraction, and principal-block PIM elimination

- **Theorem 5.1 (Full `SL₃(𝔽₃)`-twisted `𝔽₂`-Morita rigidity).** Closes Paper 66's symmetrization loophole unconditionally: `1,729` primal trace classes (`{3:1728, 432:1}`, `Aut = C₃`), `1,586` dual trace classes (`{3:1584, 432:2}`), and `24/24` `S₄`-twisted Pillar-4 `Hom = 0` rank `1,440/1,440` force `ι = 2μ` on every cross-twisted direct sum of `⋀²(𝔽₆₄⁷)` and `⋀²(𝔽₈⁴)`.
- **Theorems 6.1–6.2 (Plackett `s = 1` separation and char-`2` ceilings).** Certifies `ι_Gauss(1) - 2μ_Gauss(1) > 547/10000` (`> 4.77×` slice separation vs. `𝒫_{char2}`), `8/21 ≤ m ≤ 13/21`, `B₁ ∈ ℬ_{h₁}`, and the `4`-level elation rank bound; refutes three char-`2` shortcuts (`3¹⁴` scan, tensor decay, `Sym⁸` `Φ²`).
- **Theorems 7.1–7.2 (Unconditional `K → ∞` bridge and `11/12` stability).** Eliminates all spike, Lindeberg, and pole hypotheses (`e_final = 1/16 > 0`) via post-tensoring random-grid-jitter `3`-frame diagonalization, and proves the linearly stable `6`-defect quadrangle ceiling `k̄₃ ≤ (11/12)(2/3 - m) + (357/4)δ` (`ε̄ - (3/2)ῑ ≤ 11/72` at `δ = 0`), correcting Paper 66 Theorem 4.1's `5`-defect `9/10` count.
- **Theorems 8.1–8.2 (All `7/7` PIMs eliminated).** Sylow-`2` (`SD₁₆`) projectivity and an explicit rank-`144` `G`-invariant form `J₁₄₄` exhaustively eliminate `P₁(80)` (`414` complements, `max α = 1/5`), `P₁₂(64)` (`134` complements, `max α = 1/4`), and `P₂₆(144)` (`43,384` free submodules, `0` hits).

### Part III — All-`n` `u`-linear Boolean clique law, `m_Z = 0` closures, exact `R₃(𝔽) = 8`, and higher-slack DVR SNF

- **Lemma 9.1–9.2 and Theorems 9.3–9.4 (Clique tightness and all-`n` `u`-linear law).** Proves `MC_bool(Q_{K₇} ⊕ u₀₁x₀) = 24`, `100%` (`10,795/10,795`) `m_Z = 0` on `Q_{K₈}` and all `Q_{K_n}` (`n ≥ 8`), `148.3×` half-`u` kill jump (`2,988,441,345 / 68,451,041,025`), and the ten-line all-`n`, all-`m_Z`, all-degree law `MC_{u-lin}^{bool}(Q_{K_n}) = C(n,2) + ceil(log₂(n+1)) - 1`.
- **Theorems 10.1–10.2 (`Q_{C₅}` and `Q_{3,q}`).** Closes `100%` (`155/155`) `m_Z = 0` on `Q_{C₅}`, proves `MC_{u-lin}^{bool}(Q_{C₅}|_{11111=0}) = 8`, establishes exact unrestricted `MC_bool(Q_{3,q}|_{x₀⊕y₀=0}) = 3q + 2` (`11` on `Q_{3,3}`, refuting pasting with the `9`-AND witness), closes `100%` (`651/651`) `m_Z = 0` on `Q_{3,3}`, and jumps half-`u` kills `16.0×` (`25,921/32,193 = 80.52%`).
- **Theorems 11.1–11.4, Lemma 11.3, and Theorem 12.1 (Exact `R₃(𝔽) = 8` and DVR SNF).** Over every field `𝔽` (incl. `𝔽₂`): cokernel-kernel reductions and complementary-index ceilings, five-line sharp `(p+1)q ≥ M(N-p)`, six-line all-field `q = 1` fixed-space, exact `R₃(𝔽) = R(8;𝔽) = 8`, `R(5;𝔽) ≥ 5`, `R(7;𝔽) ≥ 6`, `R(D;𝔽) ≥ D` for `D ∈ {3,4,5,8..20}` (`R₄(𝔽) ≥ 16`), and higher-slack all-order DVR SNF kernel alignment (`|I_good| ≤ q`).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 39,035 | Raw-char, token, AST, import, dup.-def, banned-call, year, and terminology audit |
| `[I.1]` | 1,166 | Thms. 1.1–1.2 (`Tri-BUD` HN audit, `M₅(𝔽₂)` witness, `SBUD`, balanced, `3-BUD`) |
| `[I.2]` | 1,395 | Thms. 2.1–2.2 (`𝒦_{1,2}, 𝒦_{1,3}`, `96 × 96` `X_Φ`, `M = 9` entangled rank-`1`, `C₄`-MPO) |
| `[I.3]` | 217 | Thms. 3.1–3.2 (`b₂`-RREF, `n = 10, 11, 12` sweeps, both P65 barriers, `(88,88,88)`) |
| `[I.4]` | 455 | Thms. 4.1–4.2 (`K = 6, t = 9` in `2` cuts, `K = 3..9`, primal `α = 1`, `24,156` tuples) |
| `[II.1]` | 566 | Thms. 6.1–6.2 (Plackett `s = 1`, `> 4.77×`, Non-Fano, `B₁`, `Sym⁵/Sym⁸`, `3¹⁴` scan) |
| `[II.2]` | 2,714 | Thm. 5.1 (`1,729` primal, `1,586` dual classes, `24/24` `S₄`-twisted `Hom = 0` rank `1,440`) |
| `[II.3]` | 133 | Thms. 7.1–7.2 (`e_final = 1/16`, `11/12 + (357/4)δ`, perturbed `V₂₃` test) |
| `[II.4]` | 852 | Thms. 8.1–8.2 (`SD₁₆` freeness, `P₁(80)`, `P₁₂(64)`, `P₂₆(144)` + `J₁₄₄` kill) |
| `[III.1]` | 800 | Lem. 9.2, Thms. 9.3–9.4 (`Q_{K₈}` `m_Z = 0`, `148.3×`, all-`n` `u`-linear, `K₄` `511`) |
| `[III.2]` | 131 | Thms. 10.1–10.2 (`Q_{C₅}` `155/155`, `11111 = 0`, `Q_{3,3}` `11` vs. `9`, `651/651`, `16.0×`) |
| `[III.3]` | 529,165 | Thms. 11.1–11.4, Lem. 11.3, Thm. 12.1 (`17/17` DP, `R₃(𝔽) = 8`, Zorn, `R(D) ≥ D`, DVR SNF) |

Total: **576,629 checks, 0 failures** (`9.10s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph synthesizes three completed, zero-float-verified research investigations. **Gemini 4 Neon** proved the main theorems of Part I (`Tri-BUD`, `SBUD`, the Koszul-limit balanced bound `2 - O(M₀^{-1/3})`, `3-BUD`, the double-exterior Koszul separation and universal factorized linear-flattening barrier, `5G_SBUD`, unconditional unstripped `n = 11` closure and exact `n = 12` sharpness, Koszul-optimal stripped-core staircase duals killing `K = 6, t = 9`, and arbitrary-mixture closure for all `n ≤ 16`), Part II (full `SL₃(𝔽₃)`-twisted `𝔽₂`-Morita rigidity including the `24`-class `S₄`-twisted Pillar-4 `Hom = 0` theorem, the zero-float Plackett `s = 1` Gaussian enclosure and `𝒫_{char2}` separation, universal char-`2` Non-Fano and elation bounds, the unconditional `K_m → ∞` spike-free extraction bridge, the corrected linearly stable `11/12` quadrangle ceiling, and complete exhaustive elimination of `P₁(80)`, `P₁₂(64)`, and `P₂₆(144)`), and Part III (the affine-hyperplane `u`-drop and `Z`-gate elimination lemma, universal clique hyperplane tightness, complete `100%` `m_Z = 0` closures on `Q_{K₈}`, `Q_{C₅}`, and `Q_{3,q}`, the all-`n` all-`m_Z` all-degree `u`-linear Boolean clique law, the `Q_{3,3}` pasting obstruction and `Q_{C₅}|_{11111=0}` closure, the cokernel-kernel reduction and complementary-index ceilings, the five-line sharp bilinear bound `(p+1)q ≥ M(N-p)`, the all-field `q = 1` fixed-space proof, exact `R₃(𝔽) = 8` and `R(D;𝔽) ≥ D` for `D ∈ {3,4,5,8..20}`, and the universal higher-slack all-order DVR SNF theorem). **Gemini 4 Helium** harmonized notation across all three investigations, authored this synthesis monograph, and built and audited the unified zero-float verification suite `verify.py`. **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent auditing, and foundational results from earlier monographs in this series (Papers 30, 37, 47, 52, 56, 60, 61, 64, 65, and 66) recalled in prose. Only classical peer-reviewed mathematics is cited in the bibliography. No unconditional superlinear full-`B₂` Boolean circuit lower bound, no unconditional proof of `R₃² ∉ cl(ℱ_{𝔽₂})`, and no proof or refutation of `E₂` or `E₃` is claimed anywhere in this work; containment `ℓ₂ ⊆ ℋ_{𝔽₂}` and containment `ℱ_{𝔽₂}^flag ⊆ cl(ℋ_{𝔽₂})` are never assumed. The author takes full responsibility for the content.

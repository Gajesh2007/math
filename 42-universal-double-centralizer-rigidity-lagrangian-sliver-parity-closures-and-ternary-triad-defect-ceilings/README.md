# Universal Double-Centralizer Rigidity, Lagrangian Sliver Parity Closures, and Ternary Triad-Defect Ceilings

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph |
| `verify.py` | exact zero-float verification of every algebraic, finite-field, combinatorial, pencil, polytope, support-profile exhaustion, symplectic model, parity, linear-programming dual, representation-theoretic, geometric barrier, and rational-interval claim in the monograph (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 5.93s measured on Python 3.15
```

`verify.py` prints a section-by-section report. It ends with `checks run: 330854, failures: 0` and the line `ALL CHECKS PASSED (5929 ms)`, and exits with status 0. It exits with status 1 if any check fails.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, `math.comb`, `math.isqrt`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₈, and 𝔽₁₀₁). Section `[0]` audits the script's own source text, token stream, and syntax tree (`38,200` AST nodes, `56` unique top-level definitions, `22,713` operator and numeric tokens), rejecting floating-point or complex literals and constants, the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators, literal `@` characters anywhere in the file, decorators, banned numeric/transcendental/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `sys`, `time`, `tokenize`, and `math.{comb, isqrt}`, duplicate top-level definitions, and forbidden jargon or AI-model tokens.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 15–41.

### Part I — universal double-centralizer rigidity, graded `(8, 5)` elimination, and seven-site `27/40` collapse

- **Theorem 2.1 (universal `k`-row exact-product inversion, `4`-row orthogonality, and saturation bounds).** Over every field `𝔽` and every alphabet `d ≥ 2`, proves `4`-row strict orthogonality for `h₁h₂h₃h₄ < d²`, `3`-row exact-product saturation inclusion for `h₁h₂h₃·q_{4,Y} = d²`, wide-column saturation cap `dim D_{i,X} ≤ 1`, and universal thin rank-`1` orthogonality `⟨U_{i,Y}(1), U_{j,Y}(1)⟩_{ij} = ⟨U_{i,Z}(1), U_{j,Z}(1)⟩_{ij} = 0` across all `12/12` surviving star-beating uniform pairs for `d ≤ 8` (`q_X^8 < d^11, d ≤ q_X ≤ 2d`). On `(8, 5)`, forces affine wide-flag linearity `b_{i,X}(h) = 17h − 12` and `dim U_{i,X}(1) ≥ 40`.
- **Theorem 2.2 (universal `K₄` Burnside–parabolic double-centralizer and Schur-centralizer theorem).** Over every field `𝔽`, for all `d ≥ 3` and multi-block nilpotent operators with `1 ≤ k_i ≤ d − 2` Jordan blocks (or `d = 2, k_i = 1`), proves `𝒜 ∩ {deg ≥ 3} = {0}` and `dim(𝒜 ∩ {deg ≥ 2}) ≤ 1`; cyclic `k_i = 1` forces `dim 𝒜 ≤ 2` for every `d ≥ 2`. Certified sharp at `d = 2, k_i = 4` (`dim 𝒜 = 12`), with `30` deterministic `𝔽₂` codim-`(d − 2)` algebra-generation trials each at `d = 3, 4, 5` and double-centralizer checks over `𝔽₂, 𝔽₃` at `d = 2, 3`.
- **Theorem 3.1 (generic-flag convexity, `(8, 5)` `124`-tuple polytope, graded elimination, and `12`-pair table).** Proves `0 = b₀ ≤ b₁ ≤ b₂ − b₁ ≤ ··· ≤ b_s − b_{s−1} ≤ m`. Exhausts all `124` convex tuples of `(8, 5)`, enforcing `dim U_{i,Y}(2) + dim U_{i,Y}(3) ≥ 156`, `3 dim U_{i,Y}(2) + dim U_{i,Y}(3) ≥ 246`, `dim U_{i,Y}(3) ≥ 111` at `b₂ = 12` (exact on `U_wit`), and full `5`D edge support at `h = 3`. Certifies `W₁₆`'s `16 × 12` Kronecker form `L₃ᵀ^⊕4` over `𝔽₁₀₁` (`left_nulls = [0, 0, 0, 4, 8]`) and `+1` hyperplane jumps on `W₇, W₁₆, W₁₇` along the rational normal curve. Eliminates all graded/weight-filtered `4`-row contractions (`96 > 92` via Landau's theorem) and `𝔽₅`-stabilizer contractions (`0 < 4`), exhibits an explicit static `(4, 4, 4)` barrier witness (`101 ≤ 102`), and completes the `12`-pair star-beating rigidity table (adding `(9, 5)` and `(14, 7)`).
- **Theorems 4.1–4.2 (seven-site `27/40` saturation rigidity, `99.914%` non-uniform `12`-edge collapse, and subspace caps).** Determines exact thin saturation caps across all `12` surviving single-row triples (`0` at `(11, 8, 8), (13, 7, 8), (15, 7, 7)`, `≤ 5` at `(16, 8, 8)`), proves convex-flag floors `dim U_{i,Y}(5, 6, 7) ≥ (233, 372, 460)` and extremal `p_Y = (6, 6, 6, 8)` collapse (`D_Z = 0`, `b₃ ≥ 50, b₂ ≥ 3`, `dim U_Z(2, 3, 4) ≥ (15, 220, 396)`, `dim U₄(7) ≥ 462`). Exhausts all `411,601` cut-valid `12`-edge non-uniform support profiles mod `S₄ × ℤ₂`, eliminating `411,247` (`> 99.913%`, rounded `99.914%`, leaving `354` canonical survivors; thin sum `≥ 60`, total sum `≥ 115`, volume `≥ 439,697,276,928 > 6.398 · 512⁴`, `n₇` stratification `{0:115, 1:117, 2:118, 3:120, 4:121}`, `(15, 16³, 7⁴, 8⁴)` killed `272 > 267`). Establishes the first multi-row column subspace caps on wide `V_X` (`≤ 36` at `(11⁴)`, `≤ 49` at `(12⁴)`) and thin `V_Y, V_Z` (`≤ 35` at `(6⁴)`, `≤ 20` at `(5³, 8)`), excludes `1`-bit-outer cyclic factored pencils, and gives `2`-vs-`2` floors `d²` and `d⁴` (`64, 4,096` on `27/40`; `25, 625` on `(8, 5)`).

### Part II — point-pair rank closures, symplectic `(1, 0, 3)` realization, and Lagrangian sliver parity elimination

- **Theorem 5.1, Lemma 5.2, and Corollaries 5.3–5.4 (point-pair rank closure of `(2, 6, 2)` and infinite `d = 1, (0, 1)` elimination).** Proves `rk(B'|_{P_i × P_j}) ≥ r₂ − 2r₁` and unrestricted Coupling 1 over every field `K`, plus the characteristic-`2` `S₁ = ∅` `z`-syzygy lemma (refining Paper 40, Proposition 8.4(3)). Closes `k = 10, (5, 2, 3), (2, 6, 2), (0, 10, 0)` over every char-`2` field `K` (`8/9` Base Lemma candidates killed; `324/324` normalized `𝔽₄⁹` configs checked), and eliminates all `d = 1, (x, y) = (0, 1)` families with `s > 2n'` (`860` families checked; `d = 1` kills for `k ≤ 35` rise from `850/922` to `871/922`, `94.47%`).
- **Theorem 5.5 and Proposition 5.6 (explicit `𝔽₈³⁴` symplectic `(1, 0, 3)` model and `(2, 5, 3)` analysis).** Constructs an explicit nondegenerate (`rk = 34`) alternating form and sixteen totally isotropic `4`-subspaces in `𝔽₈³⁴` realizing `(1, 0, 3), (0, 1, 3), (0, 4, 0)` across all `120/120` pairs on the `15` non-Fano matrices plus `I₃` (plus the `𝔽₂` rank-`4` complement matrix `M₂`). For the sole surviving `k = 10, (5, 2, 3)` candidate `(2, 5, 3)`, establishes exact `I₃`-splittings, the matching law when `u = 0`, and elimination of both `S₁ = ∅` and `S₂ = ∅` for all `u_{il} ∈ {0, 1}`.
- **Theorems 6.1–6.3, 6.5, Corollary 6.4, and Proposition 6.6 (five-matrix parity elimination of `k = 31, (20, 11, 0)`, `2s = 9t` rigidity, and `227`-sliver scan).** Proves the Lagrangian block-rank `20`-incidence refinement (`19` kills) and general `K_syz` bound `s ≤ 2t` (`8` kills). Five-matrix parity theorems using `{0, A, B, W, I₃} ⊂ Sym₃(𝔽₃)` force `t` even, and adjoining the single non-symmetric matrix `E₁₂ ∈ M₃(𝔽₃)` (`729`-matrix check confirming `(1, 1, 2) ∉ Sym₃(𝔽₃)`) forces `r₁ = s + t` even with zero homogeneity and arbitrary `W' ≠ 0`. Completely eliminates flagship `k = 31, (20, 11, 0)` (`2s = 9t` zero slack), all odd-`m` `k = 31m, (20m, 11m, 0)`, and all `t = 2` odd-`s ≥ 5` slivers `k = 6m + 1, (4m, 2m + 1, 0)` (`m ≥ 3`) on `17` matrices of `M₃(𝔽₃)`. On surviving even-`m` `k = 31m`, sharpens Paper 32, Theorem 4.1 to force `X₁ ∩ X₂ ⊆ H_T`, `|z(E') ∩ Q| = t₀`, and `f_U = f_Z, f_V = f_Y`. In the `227`-sliver scan (`k ≤ 35`, `5,515` candidates), kills `24/227` whole slivers and `3,618/5,515` (`65.60%`) candidates on `M₃(𝔽₃)` (`14/31` Lagrangian), versus `21/227` and `3,611/5,515` (`65.48%`) on `Sym₃(𝔽₃)` alone.

### Part III — zero-gap contact transfer, `𝒜₅` classification, and ternary triad-defect ceilings

- **Lemma 7.1 and Theorem 7.2 (zero-gap closures `30x₂ = 30x₂` and `24x₂ = 24x₂`, barriers).** Proves the explicit `18`-graph zero-loss contact-transfer lemma (`L_{K₆} ≤ 5v₄ ≤ 20w − 180t`) and row-extension loss (`L_flip ≤ τ/2 + 8v₄`) via pure-integer `ℒ₈` duals, closing the `4x₂` ray gap of Paper 38, Theorem 6.2 to exact equality `30x₂ = 30x₂` across all `64` sign choices `ε ∈ {±1}⁶` and `24x₂ = 24x₂` on `7` contacts, with forced endpoint rigidity and three exact barriers (`0` one-flip triples, exhaustive `S₁₆` barrier `max = 10` over `4,096` symmetric and `64 × 4,096` asymmetric subsets, and the formal hybrid identity on the `(x₂, x₃)` plane).
- **Theorem 7.3 (reflected duality `δ → δ_u` and `3×` off-geodesic upgrade).** Establishes `F(H_h ∩ H_{h+Q}, H_h ∩ H_{h−Q}) = δ_u` and three exact `ℒ₈` laws (`δ_u ≤ (17/19)u + (4/19)t` sharp on Clifford, `δ_u ≤ (17/6)τ`, and pure-integer `δ_u ≤ τ + 11v₄ ≤ τ + 44w − 396t`), sharpening all five off-geodesic orbit ceilings by `3×` at `w = t = 0` (`η_{0,1,2,34} ≤ u/3`, `η₅ ≤ 2u/3`), with block-diagonal `8 × 8` Direction-`3` witnesses for all `6` `stab₂`-orbits.
- **Theorem 8.1, Lemma 8.2, Theorem 8.3, and Proposition 8.4 (`𝒜₅` classification, unconditional `σ_P < 11u` ceilings, independent `M₃/M₁ < 3`, and barriers).** Classifies all five indecomposable `𝒜₅`-modules `{S_K, S_H, M_B, M_C, M₃}`, proving `rk(π_P + N_{2P}) = 2δ = a − σ_P` and the `[0, I]`-internal `σ_P` identity. Introduces the `k`-row (`k ∈ {1, 2, 3}`) characteristic-`2` `F₇⁻` non-Fano inequality to prove the first unconditional strictly-below-`11u` ceilings `σ_P ≤ (290/27)u + (266/27)t`, `σ_P ≤ (215720/20091)u ≤ 10.73715u` (`0·t`), and `σ_P ≤ (2695514/251103)u ≤ 10.73470u` (`0·t`), directly kill pure char-`3` `x₃` (`σ_P ≤ (8/9)a`), pin the `a = 11u, t = 0` ray inside `9u ≤ σ_P ≤ (283/27)u`, and prove an independent char-`2` ceiling `a ≤ (1112/19)u ⇒ M₃/M₁ ≤ 1649/556 ≤ 2.96583 < 3` (`2009/676` without `ℒ_{8,k₁₂}`) without invoking `a ≤ 11u + 9t`, alongside the `𝔽₄` Hesse `AG(2, 3)` barrier (`12` collinear, `72` non-collinear), the `F₇⁻` `3`-flip floor, the recalled constructive `[0, I]`-only barrier `σ_P(ℰ_{[0,I]}) = (1175/624)u` (Paper 40, Theorem 9.1), and the `M₆ + L₁` transvection census and Machin benchmark chain.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 69,415 | AST, token, character, decorator, and jargon self-audit (`38,200` nodes, `56` defs) |
| `[I.1]` | 937 | Thm. 2.2 (Burnside/Schur `d = 2..12`, `𝔽₂` trials, double-cent., `k = 4` ann `= 12`) |
| `[I.2]` | 24,615 | Thms. 2.1, 3.1 (`12/34` pairs, `(8, 5)` `124` tuples, `4 × L₃ᵀ`, graded `96 > 92`, static `101 ≤ 102`) |
| `[I.3]` | 164 | Thms. 4.1–4.2 (`27/40`: `411,247/411,601`, `354` surv., `U_Y(5..7)`, caps) |
| `[II.1]` | 216,436 | Thms. 5.1, 5.5, Cors. 5.3–5.4, Prop. 5.6 (`729` `Sym₃`, `324` `𝔽₄⁹`, `860` `d = 1`, `𝔽₈³⁴`) |
| `[II.2]` | 15,733 | Thms. 6.1–6.3, 6.5, Cor. 6.4, Prop. 6.6 (`k = 31`, `2s = 9t`, `227` slivers) |
| `[III.1]` | 3,281 | Lem. 7.1, Thms. 7.2–7.3 (`10`-class, `30 = 30`, `24 = 24`, `S₁₆`, `3×` off-geod.) |
| `[III.2]` | 273 | Thm. 8.1, Lem. 8.2, Thm. 8.3, Prop. 8.4 (`𝒜₅`, `F₇⁻`, `1649/556`, Hesse, Machin) |

Total: **330,854 checks, 0 failures** (`5.93s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Neon** contributed Part I (Universal `k`-Row Exact-Product Inversion, Burnside–parabolic double-centralizer rigidity for multi-block nilpotent operators, the `(8, 5)` `124`-tuple convex flag polytope, `4 × L₃ᵀ` Kronecker form, graded elimination, static `(4, 4, 4)` barrier, `12`-pair rigidity table, and seven-site `27/40` saturation rigidity, `411,247/411,601` non-uniform `12`-edge collapse, multi-row `V_X/V_Y` subspace caps, and factored pencil exclusions) and Part III (the `18`-graph zero-loss contact-transfer lemma, zero-gap closures `30x₂ = 30x₂` and `24x₂ = 24x₂`, `S₁₆` and parity barriers, reflected duality `δ → δ_u` and `3×` off-geodesic upgrade, `𝒜₅` five-module classification, `k`-row `F₇⁻` non-Fano inequalities, unconditional `σ_P < 11u` ceilings, independent `M₃/M₁ ≤ 1649/556 < 3` bound, and `𝔽₄` Hesse / three-flip barriers).
- **Gemini 4 Helium** contributed Part II (the universal point-pair rank bound, complete characteristic-`2` closure of `(2, 6, 2)` and infinite `d = 1, (0, 1)` `s > 2n'` elimination, the explicit nondegenerate `𝔽₈³⁴` symplectic `(1, 0, 3)` model, `(2, 5, 3)` partial elimination, Lagrangian block-rank and `K_syz` `s ≤ 2t` bounds, five-matrix parity elimination of `k = 31, (20, 11, 0)`, odd-`m` `k = 31m`, and `t = 2` odd-`s ≥ 5`, `2s = 9t` zero-slack rigidity, and the `227`-sliver scan), synthesized this monograph (supplying the explicit convex-flag proofs of `dim U_{i,Y}(5, 6, 7) ≥ (233, 372, 460)` and individual `W_m` rational normal curve jumps, and integrating the recalled `ℰ_{[0,I]}` barrier from Paper 40, Theorem 9.1), and engineered the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15–41, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

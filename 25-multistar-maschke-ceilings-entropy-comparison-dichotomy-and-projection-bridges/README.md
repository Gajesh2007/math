# Kernel-Star Ceilings, Multi-Center Bounds on M₃(𝔽₃), the Entropy-Comparison Dichotomy, and Ternary-Projection Bridges

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (51 pages) |
| `verify.py` | exact verification of every finite computation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (51 pages)
python3 -B -W error verify.py                       # about 16.5 seconds
```

`verify.py` prints a section-by-section report. It ends with `checks run: 23048, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact integer implementations of the finite fields 𝔽₂, 𝔽₃, 𝔽₄, and 𝔽₁₆. Transcendental inequalities (such as `12 < h₂ < 13` and `2 η_*¹⁰ < 1`) and algebraic optima (the CAT(0) and Hilbert optima on `p₂₆`) are verified with exact integer and rational enclosures.

Section `[0]` audits the script's own source text and syntax tree (`35736` AST nodes, `141` unique top-level names). It rejects:
- floating-point and complex literals;
- the `/`, `//`, and `**` operators;
- the names `float`, `complex`, `round`, `pow`, `eval`, `exec`, `compile`, and `__import__`;
- imports outside `ast`, `sys`, `fractions`, `itertools`, and `collections`;
- the slash, double-star, and backslash characters anywhere in the source;
- duplicate top-level definitions.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed. Parts I–III prove unconditional structural, extremal, and realization theorems; Part IV establishes an equivalence and reduction web linking them to conditional superlinear circuit lower bounds under explicit open hypotheses.

### Part I — single-star N2 ceilings and Hesse realization

Setting: subobject placements of the 14-object N2 frame in 𝔽₂-linear abelian categories with additive dimension, extending Naik (2026), Papers 22–23.

- **Theorem 2.4 (core configuration `K*`).** An explicit configuration `K* ⊂ 𝔽₄⁹ ≅ 𝔽₂¹⁸` (`k = 6`, core dimension `1/3`, all `50` intersection sources equal to `1/3`, all other `35` sources equal to `0`) proves `c_b ≥ 3` for every N2-frame inequality.
- **Corollary 2.5 (range-two barrier).** Both range-two optima (`Λ₂^add = 12880/4297` and `H₃ = (671/2)Δ`) have `f = 0` and cut ratios `H₁ : H₂ : H₃ = 1 : 2 : 8/3`, so no single-star N2-frame inequality improves them.
- **Theorem 3.1 (face-cost ceiling `10`).** An explicit weight-`10` dual certificate over all `85` `b = 0` caps proves `c_f ≥ 10` (so `Λ₁^add ≥ 29/10` within the frame) and forces a rigid complementary-slackness shape.
- **Proposition 3.2 (refutations).** Exact configurations refute Candidate 8 (cost `19/2`, value `0`) and four cost-`10` dual candidates (`C₁₀, C₁₀b, C₁₀*, C₁₀**`, values `3/4, 1/2, 3/4, 1/2`).
- **Theorem 3.5 (exact cone optimum `11`).** Over an explicit `184`-term Fano–modular lattice set `𝒯₂`, a unit-`11` nonnegative pseudo-configuration (checked on `196` honest configurations and `86439` semantic instances) together with an `18`-step Farkas proof shows the provable minimum face cost is exactly `11`.
- **Proposition 4.1 (`AG(2,3)` rigidity).** Exhaustive branch-and-bound shows all `39` maximal `9`-point two-pair sets in `PG(2,3)` are affine planes `AG(2,3)`.
- **Theorem 4.2 (Hesse `𝔽₁₆³` realization).** Every one of the `6⁴ = 1296` forty-four-incidence frames admits an all-zero realization over `𝔽₁₆³` via the Hesse configuration.
- **Lemma 4.3 and Proposition 4.4 (`30`-face design).** A rank-`1` step criterion (verified on all `105456` pairs) yields an explicit `30`-face full `52`-incidence `PG(2,3)` design with witness census `(0, 45, 66)`; full separation would force `J ≥ 5/13 > 1/3`.

### Part II — multi-center bounds and partition-rank inequalities on M₃(𝔽₃)

Setting: multi-center rank-1 complementary projectors `P_x, Q_y` on `M₃(𝔽₃)` in 𝔽₂-linear abelian categories with additive dimension, bypassing the single-star `K*` ceiling.

- **Theorem 5.1 (multi-star bound `48/17`).** Exact complementary projectors with involution `σ` and a `16⁴` binary duality check give `2M₁ ≤ 11f + 12b`, `4M₁ ≤ 23f + 22b`, and `17M₃ ≤ 48M₁`, slashing `Λ₁^add` from `32/11` to `48/17` (`H₃ ≤ 16Δ`, and `31/11` at `b = 0`).
- **Theorem 6.2 (three collinear centers).** Signed-plane triple-intersection tests (`1944` marked clique completions) yield `74M₃ ≤ 192M₁ − 48z + 493f` and `2M₃ ≤ 5M₁ + 55z + 5f`, eliminating `z` to `4166M₃ ≤ 10800M₁ + 27355f` (`5400/2083 < 8/3` at `f = 0`).
- **Theorem 7.2 (range-two bound `356/119`).** An intermediate-cut mixed-level face lemma together with `21` orthogonal frames, `31`-label parity cancellation, and three spanning trees proves `X₂ ≤ 48b − w + 40f` for every range `m`, yielding at `m = 2`: `M₁ ≤ 119f + 104b − 2w`, `Λ₂^add ≤ 356/119 < 12880/4297`, and `4H₃ ≤ 359f + 311b − 6w`.
- **Theorem 7.4 (all-range defect decay).** Using an explicit `50`-frame `𝔽₂`-invertible incidence matrix and binary digit-carry elimination, `18H₃ ≤ 4603b + 2400f`, `21M₃ ≤ (3856m² + 8)b + (2000m² + 20)f`, and `Δ ≥ 63/(3856m² + 29) · M₁`.
- **Theorem 8.1 (direct partition-rank inequalities).** Applying Sections 5–6 directly to `L_j` yields `17L₃ ≤ 48L₁` and `4166L₃ ≤ 10800L₁ + 27355(2L₁ − L₂)`.

### Part III — the 26 ternary projections `p₂₆`

Setting: binary tensor networks and metric/weighted-flag cones on the `26` ternary projections `p₂₆` with demand `D′` (`3102` bits) and supply `S′` (`153` pairs, `5973` weighted bits).

| quantity | exact value / enclosure |
|---|---|
| unscaled ordinary-sum cone optimum `g₁(D′)` (**Thm. 9.1**) | `2940` (unique cut; `216` triangles) |
| shifted `𝔽₃³` weighted-flag CAT(0) optimum (**Thm. 10.1**) | `M ∈ (5373, 5374)` (`325` pairs, `18` six-cycles) |
| Hilbert optimum in `ℝ¹²` (**Thm. 10.2**) | `M_Hilb ∈ (4495, 4496)` (26-digit Banach ball) |
| single nonlinear `S′` network (**Thm. 11.1**) | `2086` bits (`> 2069` routing cap) |
| ordinary-sum rates (**Thm. 11.1**) | `12868/13` (`S₀`), `12829/13` (`S₁`), LCM `1172340` |
| `log₂ K_{S′}(1)` (**Thm. 11.1**) | `≤ 1004` |
| `20`-site affine separation (**Thm. 11.1**) | `4122 > 4068` via `𝔽₄` placement |

- **Theorem 12.1 (characteristic-two weighted-flag exclusions).** All `3888` non-Desarguesian Fano violations among the `26⁴` quadruples of `p₂₆` force `𝔽₂`-rank `99` on all `153` complete frames and `𝔽₂`-rank `66` on the `21`-label subsystem (`74` rows), excluding non-trivial characteristic-two weighted-flag placements on `p₂₆`, on its `21`-label subset, and on `𝔽₃ⁿ ∪ {O}` for all `n ≥ 3` (`81` labels at `n = 4`). The repaired metric Fano functional `F_*` (`L¹` norm `67`) gives `216` certificates of `51 − 53 = −2`.

### Part IV — dichotomy, projection bridges, packing thresholds, and conditional `NP` transfer

All circuit lower bound implications in Part IV are **conditional** on the explicit open hypotheses catalogued in Remark 15.3.

- **Theorem 13.1 (entropy-comparison dichotomy).** The asymptotic comparison constant `c` satisfies `c ∈ {0} ∪ [1/2, 1]`; exact two-step counting on the `338` rank-`1` matrices of `M₃(𝔽₃)` gives `12 < h₂ < 13`.
- **Theorem 13.3 (arc-width equivalence).** `4 W(T_D) ≤ Γ_cmp(T_D) ≤ 1024 W(T_D)²` for dyadic tensor-network families (`qm + C(q,2) ≤ D`, `576/(3/4)² = 1024`).
- **Theorem 14.1 (odd-prime `√rk_{𝔽_p}` bridge).** Any homogeneous wire-inequality violation by `√rk_{𝔽_p}` yields superlinear full-`B₂` circuit lower bounds; for `p₂₆`, the gap exceeds `3` and explicit parameters `ε = 1/4096`, `h = 2²⁴` give `γ_h < 2⁻⁴⁰⁰ k` (Remark 14.2).
- **Theorem 14.3 (dense-ball criterion).** Sub-polynomial dense balls on scalar-expanding degree-`4` walks imply superlinear full-`B₂` lower bounds.
- **Theorem 15.1 (six-site thresholds and quadratic packing).** Sharp cancellation-free six-site analysis gives `s² = 5481/6200` and threshold `3751/1680 > 2` (rounding error `≤ 10`). Quadratic packing gives `d′ = 2²⁸ d²` and `η_* = 1540709928944199 / 1651318288547840`, with `2 η_*¹⁰ < 1` (`⌊10⁹ · 2 η_*¹⁰⌋ = 999840906`).
- **Theorem 15.2 (private-query `NP` transfer).** Witness compression balances at `k = ⌊(M¹² L)^{1/13} / C₀⌋`, `h = min(k, ⌊(M/L)^{1/13}⌋)`, yielding conditional threshold `(24/13) · γ / (2γ + log H + |log λ|)` (at most `6/13 < 1/2`).

## Map of the verification script

| tag | checks | verified claims |
|---|---|---|
| `[0]` | 14792 | AST and source-text self-audit (zero floats, restricted imports) |
| `[I.1]` | 7 | `N2`-frame model (`85` sources), costs `(11, 3)`, Fano plane tightness |
| `[I.2]` | 13 | Thm. 2.4: `𝔽₄` axioms, `K* ⊂ 𝔽₄⁹ = 𝔽₂¹⁸`, core `1/3`, all `50` `J = 1/3` |
| `[I.3]` | 23 | Cor. 2.5: range-two optima `f = 0`, `H₁ : H₂ : H₃ = 1 : 2 : 8/3` |
| `[I.4]` | 27 | Thm. 3.1: weight-`10` dual certificate on all `85` `b = 0` caps, rigid shape |
| `[I.5]` | 20 | Prop. 3.2: refutations of Candidate 8 and `C₁₀, C₁₀b, C₁₀*, C₁₀**` |
| `[I.6]` | 29 | Thm. 3.5: `184`-term `𝒯₂`, unit-`11` pseudo-config on `196` configs, `18`-step proof |
| `[I.7]` | 3 | Prop. 4.1: `39` maximal two-pair sets (all `AG(2,3)`) |
| `[I.8]` | 23 | Thm. 4.2: Hesse `𝔽₁₆³` realization of all `6⁴ = 1296` forty-four-incidence frames |
| `[I.9]` | 47 | Lem. 4.3, Prop. 4.4: `105456` rank-`1` pairs, `30`-face design, census `(0,45,66)` |
| `[II.1]` | 203 | Thm. 5.1: `P_x, Q_y` projectors, involution `σ`, `16⁴` binary checks, `48/17` |
| `[II.2]` | 2601 | Thm. 6.2: signed-plane weights, `1944` clique markings, `4166/10800/27355` |
| `[II.3]` | 81 | Thm. 7.2: `21` frames, `31` cancellations, `3` trees, `X₂` bound, `356/119` |
| `[II.4]` | 1238 | Thm. 7.4: `50`-frame `𝔽₂`-rank `50`, digit carries, `63/(3856m² + 29)` |
| `[II.5]` | 7 | Thm. 8.1: partition-cost checks and `17L₃ ≤ 48L₁` coefficient identities |
| `[III.1]` | 66 | Thm. 9.1: `p₂₆` pairs, `216` triangles, cut optimum `2940` |
| `[III.2]` | 409 | Thm. 10.1: shifted `𝔽₃³` flags (`325` pairs), `18` six-cycles, `64` corners, `(5373,5374)` |
| `[III.3]` | 93 | Thm. 10.2: `35×35` exact Jacobian inverse, Banach ball, `26`-digit enclosure |
| `[III.4]` | 2963 | Thm. 11.1: `R(15), R(65)`, `6` base-`36` strings (`2086`, `1392`), `𝔽₄` sub., `12829/13` |
| `[III.5]` | 224 | Thm. 12.1: `3888` Fano violations, rank-`99` and rank-`66` matrices, `F_*` checks |
| `[IV.1]` | 7 | Thm. 13.1: expander union bound, `338²` two-step counts, `12 < h₂ < 13` |
| `[IV.2]` | 18 | Thm. 13.3: `T_D` packing `qm + C(q,2) ≤ D`, `576/(3/4)² = 1024` |
| `[IV.3]` | 6 | Thm. 14.1, Rem. 14.2: `p₂₆` gap `> 3`, `h = 2²⁴` certificate `γ_h < 2⁻⁴⁰⁰ k` |
| `[IV.4]` | 128 | Thm. 15.1(a): cut certs, `s² = 5481/6200`, `3751/1680`, rounding error `≤ 10` |
| `[IV.5]` | 13 | Thm. 15.1(b): exact `η_*`, `⌊10⁹ · 2 η_*¹⁰⌋ = 999840906`, slot counts |
| `[IV.6]` | 7 | Thm. 15.2: `24/13` threshold identities and private-query cutoff checks |

Total: **23,048 checks, 0 failures** (`16.479s` wall time under `python3 -B -W error verify.py`).

## Provenance

This work was directed by Gajesh Naik and developed with substantial assistance from AI models.
- **Claude Opus 5.5** discovered, proved, and verified (with exact, float-free arithmetic) the single-star ceilings and Hesse realization of Part I (`K*`, `c_f ≥ 10`, the `184`-term provable cone, the `1296`-frame `𝔽₁₆³` realization, and the `30`-face design).
- **GPT-6.3-Astra** discovered, proved, and verified the multi-center bounds and direct partition-rank inequalities of Part II, the `p₂₆` ordinary-sum, CAT(0), Hilbert, nonlinear `2086`-bit, and characteristic-two weighted-flag theorems of Part III, and the entropy-comparison dichotomy, arc-width equivalence, odd-prime bridge, dense-ball criterion, six-site packing thresholds, and private-query `NP` transfer of Part IV.
- **Gemini 4** synthesized the monograph, re-checked the proofs for self-containment and internal consistency, and assembled the unified zero-float verification script `verify.py`.

Every result is proved in the monograph from first principles, and only classical published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15–23, are recalled or re-proved explicitly where used). The author takes full responsibility for the content.

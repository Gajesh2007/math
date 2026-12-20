# Partial-Transpose Exterior Splittings, Off-Geodesic Ternary Contact Bounds, and Multi-Site Singular Defect Ceilings

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (29 pages) |
| `verify.py` | exact zero-float verification of every finite computation, linear-program dual, and rational enclosure in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (29 pages)
python3 -B -W error verify.py                       # about 12 seconds (11.97s measured)
```

`verify.py` prints a section-by-section report. It ends with `checks run: 168941, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is strictly float-free (`3,394` lines). It uses only `int`, `bool`, `fractions.Fraction`, `math.comb`, `math.isqrt`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₇, 𝔽₈, 𝔽₆₄) and the quartic field `ℚ(2^{1/4})`. Every `ℚ(2^{1/4})` primal/dual identity, `n = 8` (`2,932 + 645` tests) and `n = 17` sharpness check, `⋀^b(ℤ^Q)` exterior splitting, `R_2(𝔽) = 4` minor and exhaustive `𝔽₂` audit, even–odd exterior construction, restricted `2^{2n} × 2^{2n}` vertex-operator rank calculation, abelian block-circulant check, `172` exact rational Farkas duals, McShane–Whitney odd `1`-Lipschitz check, `3 × 2 × 2 × 3` non-submodular `𝔽₂` tensor, `705`-site three-interval rank scan, `729`-form polarity ceiling, `55`-matrix system, `19,683`-matrix non-embedding scan, `𝒜_5` regular representation, `237`-site `𝔽₆₄` and `17`-site `𝔽₂¹⁴` extensions, `border2` and `11 × 11` `4`-rook witnesses across all `6` stabilizer orbits, `130`-mask `ψ` sums, `12`-twist `S₁₆` rank checks across all `4,096 + 4,096` border subsets, Machin/`arcsin` enclosures, exact `d`-interval finite five-site covers, scaled-integer `243`-box asymptotic bisection, `pair_eb`/`triple_dp` regression checks, and eight-site `(26, 36)` odd-fee and family exclusions run exclusively in integer and rational arithmetic.

Section `[0]` audits the script's own source text, token stream, and syntax tree (`45,603` AST nodes, `53` unique top-level definitions, `25,627` operator and numeric tokens). It rejects:
- floating-point and complex literals or constants;
- the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators;
- banned numeric/transcendental/dynamic names and calls (`float`, `complex`, `round`, `pow`, `sqrt`, trig/log/`exp`, `eval`, `exec`, `compile`, `__import__`, `divmod`, `Decimal`, `numpy`, `scipy`, etc.);
- imports outside `ast`, `io`, `sys`, `tokenize`, `fractions`, `itertools`, and `math.{comb, isqrt}`;
- duplicate top-level definitions;
- forbidden jargon tokens anywhere in the source.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed; every ceiling, exact rank, explicit construction, and barrier is proved with its exact hypotheses and surviving open boundary. Parts I–III extend the characteristic-2 tensor-splitting, ternary matrix-placement, and multi-site singular-defect program of Naik (2026), Papers 18–34.

### Part I — partial-transpose LP saturation, exterior splittings, and six-site octahedral multi-profile bounds

- **Lemma 2.1, Theorem 2.2, Proposition 2.3, and Theorem 2.4 (rate-1 saturation, finite sharpness, and fixed-`M` exterior barrier).** Solves the asymptotic LP dual of field-independent fixed-space and subspace partial-transpose rank tests in `ℚ(2^{1/4})`, obtaining exact linear slopes `3·2^{-1/4}(√2 − 1) ∈ (1.044932, 1.044933)` (combined) and `2^{5/4}(√2 − 1) ∈ (0.985171, 0.985172)` (fixed-space alone), so all such tests saturate at exponential rate `1`. Proves finite-width sharpness via exact rational primal certificates at `n = 8` (`W = 1239/125 < 2^{8(√2 − 1)}` across `2,932 + 645` tests) and `n = 17` with three imbalances (`W = 633/5 < 128 < 2^{17(√2 − 1)}`). Shows `⋀^b(ℤ^Q)` matches `⌈(3M − 4)N/(2M − 2)⌉` exactly at `(2, 2), (3, 3), (3, 6), (4, 6)` and bounds even the strongest fixed-`M` linear refinement to rate `1` (slope `2^{7/4}(√2 − 1) ∈ (1.39324, 1.39325)`).
- **Proposition 3.1, Theorem 3.2, Theorem 3.3, and Theorem 3.4 (exact `R₂(𝔽) = 4`, even–odd exterior algebra, and abelian block-circulant no-go).** Proves `R₁(𝔽) = 1`, `R_{3,3}(𝔽) = 3`, and **`R₂(𝔽) = 4` over every field `𝔽`** (via complementary rank-2 idempotents, biorthogonality from three explicit lower-triangular `5 × 5` minors, and a final `I₅` minor). Constructs the even–odd exterior-algebra splitting `I_{2k·2^{k-1}} = A + B^{Γ_{2k}}` over `ℤ` (hence every field `𝔽`, including `𝔽₂`) with `rk_𝔽 A = rk_𝔽 B = 2^{k-1}`, yielding `R₃(𝔽) ≤ 8`, `R₄(𝔽) ≤ 31`, and `R₅(𝔽) ≤ 96 < 2^{5√2}` (beating the restricted `2^{2n} × 2^{2n}` binary free-fermion vertex-operator ranks `(3,1), (9,7), (41,25), (183,100)` by `5.13×` at `n = 3` and `5.90×` at `n = 4`). Proves that every `G`-block-circulant splitting over any finite abelian group `G` and any field `𝔽` obeys `rk_𝔽 A + rk_𝔽 B ≥ MN`.
- **Propositions 4.1 & 4.3 and Theorems 4.2, 4.4, & 4.5 (six-site octahedron `K_{2,2,2}`).** Proves the McShane–Whitney IFF criterion for weighted odd `1`-Lipschitz matrix-functional tests; improves the unconditional `H ≤ 5` lower bound to `(201/50)n − 24/25` for all `C ≥ 2, n ≥ 49` (certified by `172` exact rational Farkas duals: `164` optimality and `8` infeasibility); refutes a `45n/11` five-profile family at `n = 44` (margin `≥ 1/44`), exhibits a `3 × 2 × 2 × 3` non-submodular `𝔽₂` tensor (`r_A r_D = 9 > 8 = r_{AB} r_{AC}`), and gives an `n = 16`, cost `(33/8)n < 3√2 n` five-profile barrier; and unconditionally excludes `H ≤ 3` at **all** widths `n ≥ 1` for both `C_w log₂ ∑ 2^{(5A_j + 12B_j)/C_w} < 39n` (`C_w ∈ {20, 39/2}`) and `2 log₂ ∑ 2^{c_j/2} < Rn` on demands `(4n, 4n, n)`, each with matching four-profile weighted odd-`1`-Lipschitz barriers (`n = 54/378` and `n = 4/88`).

### Part II — off-geodesic three-interval calculus, `border2` contact bounds, and the twelve-twist barrier on full `M₃(𝔽₃)`

- **Theorem 5.1 (three-interval calculus, `𝒜₅`, and `55`-matrix polarity completion).** Builds canonical `V ⊕ V` coordinates from `{0, I, 2I}` across all `705` sites of `[0, I] ∪ [0, 2I] ∪ [I, 2I]`, classifies all `13,689` pairs `(L(l,m), 2P(p,q))` (`6,669` opposite, `5,616` semi-incident, `1,404` incident, never rank `1`), derives the universal `5`-dimensional `𝔽₂`-algebra `𝒜₅ = ⟨1, e, f, ef, fe⟩` with `(e + f)³ = 0`, confirms `{0, P, 2P}` never embeds in any interval `[0, X]` (`19,683` matrices), proves the `12/13` non-isotropic collineation maximum (`729` symmetric ternary forms), and completes the `55`-matrix polarity system.
- **Theorems 6.1 & 6.2 (boundaries of `[0, I] ∪ {2I}` and collinear-triple non-Fano bounds).** Extends the `M₃/M₁ = 49/19` `𝔽₆₄` exterior placement explicitly to `237` sites `[0, I] ∪ {2I}` via `G = diag(1,2,3,4,5,6,7)` (while showing its `c = 294` grid moments violate center-shifting: `τ + k = 28 ≠ 24 = u`, `2v = 8 ≠ 4 = τ`), extends the `a = 3, u = 1, c = 7` `𝔽₂⁷` placement to `17` sites in `𝔽₂¹⁴` (`64`-transvection rigidity and symmetric-form obstruction), and proves `a + 10t + 2c_col ≤ 11u` and `a + 10t + θ + c_col ≤ 11u` at `b = 0`.
- **Theorems 7.1–7.3 (`border2` contact bound and five-orbit off-geodesic couplings).** Proves `93w + 8τ ≥ u + 808t` (`τ ≥ u/8` at `w = t = 0`, narrowing `τ/u` from `[1/12, 1/3]` to `[1/8, 1/3]`), classifies all `198` off-geodesic same-direction pairs into `6` stabilizer orbits (`5` transpose orbits), proves `4η_o ≤ a + 6t` (exact on Clifford), and proves `149w + 12τ ≥ u + 2η_o + 1306t` across **all `6` stabilizer orbits** (`costs = (16, 16, 24, 24)`).
- **Theorems 8.1 & 8.2 and Remark 8.3 (graph map `ψ`, twelve-twist `S₁₆` barrier, and soundness).** Proves `η₂ ≤ 2τ + (3/2)t` via `ψ : H_{E₁₁} → H_{I − E₁₁}`, annihilates the entire `33` grid atom and forces `4τ − g₀/3` into `ker ψ` at `a = 11u, t = 0`, proves the `144` `4`-rook equations on `S₁₆` have rank `101/144` mod `7` (`100/144` mod `2`) leaving `12` gauge-invariant twists with `(min rk − 5)/(m_B + m_{B'}) ≤ 5/16 < 1/3$ across all `4,096` symmetric and `4,096` asymmetric border subsets, and certifies outward rational brackets `2.552149 < π/arccos(1/3) < 2.552151` and `4.46577 < (a/u)_Gauss < 4.46578`.

### Part III — five-site per-tip nullity floors and eight-site two-term defect ceilings

- **Lemmas 9.1 & 9.2, Theorems 9.3 & 9.4, and Proposition 9.5 (five-site uniform two-term binary sums).** Tracks per-tip evaluation ranks `(b₁, b₂)` with coupled pole-defect balance, airtight transfer induction, evaluation-cap monotonicity, and an explicit `𝔽₂³ × 𝔽₂³` counterexample separating `B_k^{(1)}` from `R_{k,1}`. Certifies **`d ≥ 159` at `m = 9`** (`3` contiguous `d`-intervals covering `[2, 158]`, witness `(154, 154)` at `159`), **`d ≥ 2,667` at `m = 13`** (`4` contiguous `d`-intervals covering `[2, 2666]`, witness `(2663, 2663)` at `2,667`), **`liminf_{m→∞} d/n ≥ 41/125 = 0.328`** (three-regime proof with exact `10¹²`-scaled integer `243`-box bisection), shared-kernel product bound `ud ≤ n⁴/16`, and `K = 1` metric failure for `m ≥ 18`.
- **Theorem 10.1, Proposition 10.2, and Theorem 10.3 (eight-site `(26, 36)` all-singular defect ceilings).** Enforces `c_i ≤ 512` with exact rational odd-fee certificates proving `d_min ≤ 33`, **`d_max ≤ 162`** (all `8` ranks `≥ 350/512`), **`min(max_A d, max_B d) ≤ 115`** (one branch ranks `≥ 397/512`, `v_i ≤ 7`), **`max_A d + max_B d ≤ 247`**, **`∑_{i=1}^8 d_i ≤ 486`** (average rank `≥ 451.25/512`), and `bg ≥ 20`. Introduces `pair_eb`, exact `1D`-DP `triple_dp`, neighbor-shortfall gains, and edge-weighted mark-overlap inequalities, excluding all regular dual pairs, `4(2,4,4) + 4(4,4,6)`, `2(2,2,4) + 4(4,4,6) + 2(4,4,4)`, and the peak `4:4:2:2` cycle at `(4, 14, 81, 85)` (`−68/35` shortfall, `−9220/21` mark-overlap).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 33,225 | AST, token, and jargon zero-float self-audit (`45,603` nodes, `53` defs) |
| `[I.1]` | 4,297 | Thm. 2.2, Prop. 2.3, Thm. 2.4 (`ℚ(2^{1/4})`, `n = 8, 17`, `⋀^b(ℤ^Q)`) |
| `[I.2]` | 64,557 | Prop. 3.1, Thms. 3.2–3.4 (`R₂(𝔽) = 4`, even–odd ext., vertex ranks, circulants) |
| `[I.3]` | 2,495 | Props. 4.1, 4.3, Thms. 4.2, 4.4, 4.5 (`172` Farkas duals, barriers) |
| `[II.1]` | 14,157 | Thm. 5.1 (`705` sites, `12/13` polarity, `55` matrices, `𝒜₅` dim `5`) |
| `[II.2]` | 393 | Thms. 6.1–6.2 (`237`-site `𝔽₆₄`, `c = 294` moments, `17`-site `𝔽₂¹⁴`) |
| `[II.3]` | 650 | Thms. 7.1–7.3 (`border2`, `GL₂(𝔽₂)`, all `6` `stab(h)` orbits) |
| `[II.4]` | 9,961 | Thms. 8.1–8.2, Rem. 8.3 (`130` masks, `4,096 + 4,096 ≤ 5/16`, brackets) |
| `[III.1]` | 38,235 | Lems. 9.1–9.2, Thms. 9.3–9.4, Prop. 9.5 (`m = 9, 13`, `243` boxes, splits) |
| `[III.2]` | 971 | Thm. 10.1, Prop. 10.2, Thm. 10.3 (global ceilings, DP, families) |

Total: **168,941 checks, 0 failures** (`11.97s` wall time under `python3 -B -W error verify.py`; updated December 20, 2026 to standardize all four `U_i` repetition terms to `21v_i` per Paper 30, preserving every bound with `0` survivors).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Neon** contributed the Part I exact `ℚ(2^{1/4})` LP saturation duality, the `n = 8` and `n = 17` sharpness certificates, the fixed-`M` exterior-algebra barrier, the all-field theorem `R₂(𝔽) = 4`, the even–odd exterior-algebra construction (`R₃ ≤ 8, R₄ ≤ 31, R₅ ≤ 96`), the universal abelian block-circulant no-go theorem, and the six-site octahedral theorems (the `(201/50)n − 24/25` improvement via `172` Farkas duals, the McShane–Whitney odd `1`-Lipschitz separation and non-submodular `𝔽₂` tensor, and the all-width `H ≤ 3` exclusions for `39n` and `Q₂(4,4,1)`); and contributed the Part II three-interval off-geodesic idempotent calculus, the `5`-dimensional algebra `𝒜₅`, the `55`-matrix polarity completion, the `237`-site `𝔽₆₄` and `17`-site `𝔽₂¹⁴` extensions, the collinear-triple non-Fano bounds, the `border2` mixed-contact bound `93w + 8τ ≥ u + 808t`, the five-orbit off-geodesic classification and couplings (`4η_o ≤ a + 6t` and `149w + 12τ ≥ u + 2η_o + 1306t`), the off-geodesic graph map `ψ` (`η₂ ≤ 2τ + (3/2)t`), and the `12`-twist structural barrier on `S₁₆`.
- **Gemini 4 Helium** contributed the Part III five-site uniform two-term per-tip evaluation-rank tracking, coupled pole-defect balance, characteristic-2 `R_{k,1}` detector counterexample, finite floors `d ≥ 159` (`m = 9`) and `d ≥ 2,667` (`m = 13`), asymptotic lower limit `liminf d/n ≥ 41/125`, shared-kernel product bound `ud ≤ n⁴/16` and `K = 1` metric threshold `m ≥ 18`, and the eight-site `(26, 36)` all-singular global defect ceilings (`d_max ≤ 162`, `min(max_A d, max_B d) ≤ 115`, `max_A d + max_B d ≤ 247`, `∑ d_i ≤ 486`), coupled `pair_eb` / `triple_dp` / shortfall / mark-overlap inequalities, and exact step-`1` structured-family exclusions; and synthesized this monograph, extended Theorem 7.3 verification to all six stabilizer orbits and Theorem 8.2 verification to all `4,096 + 4,096` border subsets, tightened the Regime 1 and evaluation-cap monotonicity arguments in Theorems 9.3–9.4, and assembled the fast unified zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 18–34, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

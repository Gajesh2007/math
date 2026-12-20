# Seven-Site Global Pairing Syzygies, Three-Cycle Ternary Matrix Ceilings, and Five-Site Kernel-Restriction Floors Beyond One-Third

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (29 pages) |
| `verify.py` | exact zero-float verification of every finite computation, exhaustive search, finite-field realization, rational Farkas dual, and interval enclosure in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # about 7.7 seconds (7.72s measured)
```

`verify.py` prints a section-by-section report. It ends with `checks run: 316769, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is strictly float-free (`3,567` lines). It uses only `int`, `bool`, `fractions.Fraction`, `math.comb`, `math.isqrt`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, and 𝔽₈). All seven-site `27/40` global pairing dimensions, two-row transfer kernels, `814,385` unordered 4-row rank profiles, single-/double-row inversion master inequalities, support floors, full `2¹⁸`-history verification of the sharp `9/18` linear-subspace witness, `200` direct Alternating Schur Complement checks over `𝔽₂` and `𝔽₃`, `3`-cut/`3`-matching partitions and `12` opposite-color shore intersections, cancellation-resilient illegal counts, `p = 6..10` matching-pin floors, sphere-packing binary-rank bounds (`rk_𝔽₂(B') ≥ 30`), exhaustive `4,096`-tuple `9/13` quotient collapses, `M_{2×2}(𝔽₂)` hyperplane/singular scans, symbolic rational Subcase-3 `M_P` inversions, exhaustive `𝔽₂` Subcase-3 searches, explicit `𝔽₄` rank-`6/7` Jordan-block witnesses, exact `d = 2..8` uniform `(q_X, d, d; d, d)` phase diagrams, `9/16` `RM(1, 4)`/`RM(1, 8)` obstructions, `Q`-rank-`29/39` `10`-class signed-grid cone reconstructions, `3`-flip proofs of `93w + 3τ ≥ u + 833t`, `ℒ₈` primal-dual-optimal `3`-cycle Farkas certificates (`102/19` zero-slack and `34`-atom `17τ`), `5`-orbit off-geodesic sign-flip checks, `S₁₆` `144` `4`-rook equation ranks (`101` mod `7` and mod `3`, common-quotient `113`), deterministic `𝔽₈ˣ`/`𝔽₄ˣ` rank-drop witnesses (`12, 8, 6, 8, 6, 9, 9`), `4,096`-subset untwisted scans, `18 × 18` DFS sharpness (`4` unanchored, `2` anchored), `12`-flip `PG(2, 3)` unique-ray rigidity, Machin/`arcsin(1/3)` rational brackets, five-site Kernel-Restriction Transfer brute-force regressions, 2D `(u₁, u₂)` slicing exclusions (`m = 9 → d ≥ 178`, `m = 13 → d ≥ 2,829`), `4`-regime exact-rational asymptotic bounds (`liminf d/n ≥ 43/125 = 0.344`, `17` Regime-4 `Q`-boxes), eight-site `(26, 36)` tightened `c_of(d, v)` checks (`425` states), monotone `CAP_C_LE` odd-fee certificates (`max_A d + max_B d ≤ 237`, `∑ d_i ≤ 486`), and cleared-denominator exact step-`1` structured-family exclusions run exclusively in integer and rational arithmetic.

Section `[0]` audits the script's own source text, token stream, and syntax tree (`45,483` AST nodes, `73` unique top-level definitions, `24,153` operator and numeric tokens). It rejects:
- floating-point and complex literals or constants;
- the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators;
- banned numeric/transcendental/dynamic names and calls (`float`, `complex`, `round`, `pow`, `sqrt`, trig/log/`exp`, `eval`, `exec`, `compile`, `__import__`, `divmod`, `Decimal`, `numpy`, `scipy`, etc.);
- imports outside `ast`, `io`, `sys`, `time`, `tokenize`, `collections`, `fractions`, `functools`, `itertools`, and `math.{comb, isqrt}`;
- duplicate top-level definitions;
- forbidden jargon tokens anywhere in the source.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed; every syzygy, inversion theorem, stabilizer exclusion, illegal-history floor, phase diagram, rational duality certificate, finite-field witness, kernel-restriction transfer bound, and structured profile exclusion is proved with its exact hypotheses and surviving open frontier. Parts I–III extend Naik (2026), Papers 18–37.

### Part I — seven-site global pairing syzygies, stabilizer exclusion, and scaled `K_{4,3}` phase diagrams

- **Theorems 2.1–2.3 (global syzygy, multi-row simultaneous inversion, and master edge-reduction theorems).** Derives the exact global `27/40` contraction equation and rank-`1` supply pairing (`Θ · Φᵀ`, `68,719,214,592` illegal row tuples, `261,632` illegal column tuples), `3,584` full-`V_X` annihilators `L_{y,z}`, and the `258,048`-dim two-row transfer kernel. Proves via multi-row simultaneous inversion the factor-`16` No-Double-Minimum-Rank contradiction (`4,096 ≤ 256`), mixed cross-row/cross-column orthogonalities (`≥ 4,096` and `≥ 1,024`), at most `3` tight rows out of `4`, `∏_{i=1}^4 r_{X,i} r_{Y,i} r_{Z,i} ≥ 512³ · 520 = 69,793,218,560`, and `∑_{i=1}^4 (r_{X,i} + r_{Y,i} + r_{Z,i}) ≥ 99` across all `814,385` unordered `4`-row profiles (`807,953` survivors). Establishes general single- and double-row inversion master theorems (`d¹⁵` strict if `q_{4,C} ≥ 2`, and `d¹⁰`), killing every `1`-bit reduction `27/39` by `64×` (`2³⁹ < 2⁴⁵`) and `27/45` by strictness, and forcing `dim S_i(V_X) ≥ 11`, `dim S_i(V_Y), dim S_i(V_Z) ≥ 6`.
- **Lemma 2.4 and Theorem 2.5 (linear-subspace and stabilizer exclusions).** Proves the characteristic-free Alternating Schur Complement Lemma (`rk(D + B) ≥ n₁ − rk(B) + 4r`), the universal linear-subspace lower bound `s ≥ 2d + t ≥ 2d` (`54 > 40` on `27/40`, `18 > 16` on `9/16`, sharp `9/18` witness verified over all `2¹⁸ = 262,144` histories), and complete exclusion of all qubit and prime-qudit (`𝔽_p`) Clifford/stabilizer/quadratic-phase contractions over `ℂ` on `27/40` (`0 < 12` on rows, `22 < 24` on columns), `9/16` (`0 < 4`), and `9/17` (`2 < 4`).
- **Lemma 2.6 and Theorem 2.7 (cancellation-resilient illegal counts and binary rank `≥ 30`).** Gives self-contained proofs of the `3`-cut entropy and probabilistic off-diagonal block-rank inequalities. On `27/40`'s exact `3`-cut/`3`-matching partition (`12` opposite-color intersections touching `15` demand bits), rules out zero cancellation (`45 > 40`) and forces `> 174,214,610` illegal displays, `> 762,625,130` illegal histories, post-cancellation matching-pin floors from `≥ 1,366` at exact threshold `p = 6` up to `> 305,976,154` at `p = 10`, and binary rank `rk_𝔽₂(B') ≥ 30` (robust at `c = 8, 16, 32` with ranks `≥ 29, 28, 26`, ruling out `RM(1, 10)` and `2`-packet degree-`≤ 1` spans).
- **Theorems 3.1–3.4 (scaled `K_{4,3}` analogs, `K_{3,2}` Jordan-block commutativity, and `9/16` sandbox).** Rules out all sub-`16` `1/3`-scale (`9/12`–`9/15`, including a `5`-line arbitrary-`q_{1,X}` quotient collapse of `9/13` verified over all `4,096` tuples) and all sub-`28` `2/3`-scale (`18/24`–`18/27`) analogs over every field. Proves independently that `K_{3,2}` with `(4, 2)` supplies is impossible over every field via three commuting `4 × 4` nilpotent Jordan blocks, exhibiting an explicit `𝔽₄` sharpness witness of exact rank `6/7`. Kills the infinite family `(d + 1, d, d; d, d)` for all `d ≥ 2`, eliminates `100%` of star-product-beating uniform cases for `d ≤ 4` (up to `(12, 8)`), and establishes zero linear, zero stabilizer, `0`-of-`3` deterministic-column, `RM(1, 8) ≤ 1`, `RM(1, 4) ≤ 3`, and saturation bounds on the minimal exact-ratio binary sandbox `9/16`.

### Part II — ten-class center-shift cones, ternary three-cycle laws, and `S₁₆` twist rigidity on full `M₃(𝔽₃)`

- **Lemma 4.1, Theorems 4.2–4.3, and Corollary 4.4 (`10`-class cone and unique-ray collapse).** Establishes the exact `Q`-rank-`29/39` `10`-class nonnegative signed-grid / `18`-graph cone, center-shifting identities `τ + k_L = u, 2v = τ` and `φ_shift`, sharpened ceiling `6τ ≤ 2u + 3t` (tight on `x₁, x₂, x₄, x₉`), and `4`-cell non-Fano stability `x₁ ≤ v₄ ≤ 4(w − 9t)`. Uses three zero-loss shifted-center sign-flips in `det S = 2 (mod 3)` (no contact matrices) to prove `93w + 3τ ≥ u + 833t` (`τ ≥ u/3` at `w = t = 0`), collapsing `a = 11u, t = 0` to the unique ray `(x₀, x₁, x₂, x₃, t) = (0, 0, u/6, 7u/2, 0)` (`τ = u/3, x₃ = 21x₂`).
- **Theorem 5.1, Corollary 5.2, and Theorem 5.3 (`ℒ₈` three-cycle laws and off-geodesic ceilings).** On the shared `8`-cell lattice `ℒ₈` of `S_+, S_-`, proves primal-dual-optimal `3`-cycle laws `19a + 52t ≤ 102u + 19σ_P` (exact zero slack on all `10` classes) and `a + 8t ≤ 17τ + σ_P` (`34` integer atoms), both tight at `x = (1, 1, 1, 1 + z, 0, …, 0)`. Forces `M₃/M₁ ≤ 134/51 ≈ 2.62745` unconditionally for every `σ_P = 0` placement at `b = 0` (all `t ≥ 0`, no non-Fano; closes `71.7%` of the gap from `31/11` to `π/arccos(1/3)`) and refutes Paper 35's `49/19` `[0, I]` placement (`19/4 > 17/6`). Sharpens `η₂ ≤ τ + 13v₄ + (3/2)t`, pins `a − 6τ ≤ σ_P + 264s` (`σ_P ≥ 9u, δ ≤ u` at `w = t = 0`), and proves universal `5`-orbit sign-flip bounds `η_{0,1,2,34} ≤ t + δ`, `η₅ ≤ t + 2δ`.
- **Theorems 6.1–6.2 and Proposition 6.3 (`S₁₆` `12`-twist barrier, unique-ray rigidity, and soundness).** Computes exact `4`-rook equation rank `101/144` mod `7` and mod `3` (`12` gauge-invariant twists), exhibits deterministic `𝔽₈ˣ`/`𝔽₄ˣ` witnesses dropping `S₁₆`, `top11`, `border5`, `border6`, `border6 × 14`, and `border6 × S₁₆` to ranks `12, 8, 6, 8, 9, 9`, proves common-quotient twist killing (`101 → 113`) versus abelian-category block obstruction `I_τ ⊕ T_twist`, scans all `4,096` untwisted symmetric subsets (`3/8` opt, `1/6` real), and certifies `18 × 18` DFS sharpness (`4` unanchored, `2` anchored). Quantifies unique-ray rigidity (`1x₂` flip loss, `12`-flip `|R_p⁺| ≥ 17x₂`, `|R_p^{all}| ≥ 6x₂`, and the exact `4x₂` gap `26x₂` vs. `30x₂` against the `6`-contact quadrangle kernel), plus Machin/`arcsin(1/3)` soundness checks across all benchmark models.

### Part III — five-site kernel-restriction transfer beyond one-third and eight-site pair-sum exclusions

- **Lemma 7.1 and Theorems 7.2–7.4 (five-site `I_n tr(XYZ)` beyond `1/3`).** Verifies direct-sum validity of `(l + 1)α_l < ln` over `𝔽₂` and records the detector distinction (`B_k^{(1)}` vs. `R_{k,1}`). Proves the monotone Kernel-Restriction Transfer Lemma, breaking past `2α₁ < n` to `b₁ + b₂ < n` at `c_j = 0`. Coupled with cross-branch `a_t b_t + c_t e_t ≤ D₂` and quantifier-airtight 2D `(u₁, u₂)` slicing, lifts `m = 9 (n = 512)` to `d ≥ 178` and `m = 13 (n = 8,192)` to `d ≥ 2,829 > n/3`. Proves `liminf_{m→∞} d/n ≥ 43/125 = 0.344 > 1/3` across four exact-rational regimes (self-contained `u > n/4`, `u ≤ 0.428n`, `0.428n < u ≤ n^{3/2}`, `n^{-1/2} ≤ v ≤ v_cut`, and `17` exact `Q`-boxes in Regime 4).
- **Lemmas 8.1 and 8.3, Theorems 8.2 and 8.4 (eight-site `(26, 36)` pair-sum ceiling and step-`1` exclusions).** Tightens local mark count to `c ≤ c_of(d, v)` (`425` states tightened; `c_of(162, 0) = 350`) with monotone `CAP_C_LE` accounting (`cap_c[162] = 352` vs. `cap_c[130] = 381`). Certifies unconditional `d_max ≤ 162`, `D_max = {1:42, 2:84, 3:126, 4..7:162}`, monotone `d_min ≤ 33`, `min(max_A d, max_B d) ≤ 115`, sharpened pair-sum ceiling `max_A d + max_B d ≤ 237` (margin `−3/20` at `S = 238`), `∑_{i=1}^8 d_i ≤ 486`, and `bg ≥ 20`. Tightens mark-overlap bounds via distinct-pair `⌈d_i/k_l⌉/(k_h k_k)` counting and proves `0` survivors across all regular duals, all `2`-type symmetric `4 + 4`, `4(4, 4, 6) + 4(2, 2, 4)` (`−124`), all `(2 + 2) × (2 + 2)` splits, all symmetric and asymmetric `(1 + 3) × (1 + 3)` (`−283/15`), all `7` valid Cycle B capacities `g₃ + g₀ ≤ 8` (`−11584/105`, correcting `(6, 5)` and confirming direct mark-overlap kill at `(4, 14, 81, 85)`), and prior regression families.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 31,203 | AST, token, and jargon zero-float self-audit (`45,483` nodes, `73` defs) |
| `[I.1]` | 56 | Thms. 2.1–2.3 (`807,953/814,385` profiles, `∏ ≥ 512³·520`, `27/39` `64×`, floors `(11, 6, 6)`) |
| `[I.2]` | 4,154 | Lem. 2.4, Thm. 2.5 (sharp `9/18` over `2¹⁸` histories, `200` `𝔽₂/𝔽₃` checks, symp. bans) |
| `[I.3]` | 219 | Lem. 2.6, Thm. 2.7 (`> 174.2M`, `> 762.6M`, `p = 6..10`, `rk_𝔽₂(B') ≥ 30`) |
| `[I.4]` | 5,834 | Thms. 3.1–3.4 (`9/13` `4,096` tuples, `K_{3,2}` `𝔽₄` rk `6/7`, `d = 2..8`, `9/16` RM) |
| `[II.1]` | 1,865 | Thms. 4.2–4.3, Cor. 4.4 (rk `29/39`, `6τ ≤ 2u + 3t`, `93w + 3τ ≥ u + 833t`, `21x₂`) |
| `[II.2]` | 63 | Thms. 5.1, 5.3, Cor. 5.2 (`0`-slack `102/19`, `134/51`, `17τ`, `η₂`, `5` orbits) |
| `[II.3]` | 3,576 | Thms. 6.1–6.2, Prop. 6.3 (rk `12/8/6/9`, cq `113`, DFS `4/2`, `26` vs. `30`, Machin) |
| `[III.1]` | 264,292 | Thms. 7.2–7.4 (`m = 9 → 178`, `m = 13 → 2,829`, `liminf ≥ 43/125`, `17` boxes) |
| `[III.2]` | 4,801 | Lem. 8.1, Thm. 8.2 (`425` states, `CAP_C_LE`, `d_max ≤ 162`, pair-sum `≤ 237`, `∑ ≤ 486`) |
| `[III.3]` | 706 | Lem. 8.3, Thm. 8.4 (`0` survivors: `4 + 4`, `(2 + 2)²`, `(1 + 3)²`, `7` Cycle B) |

Total: **316,769 checks, 0 failures** (`7.72s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Neon** contributed Part I (the exact global contraction and rank-`1` pairing syzygy, two-row transfer kernel, multi-row simultaneous inversion and No-Double-Minimum-Rank theorem across all `814,385` profiles, single- and double-row inversion master theorems killing `27/39` by `64×` and forcing support floors `(11, 6, 6)`, the universal `s ≥ 2d` linear-subspace bound with sharp `9/18` witness and Alternating Schur Complement stabilizer exclusion, cancellation-resilient illegal floors and binary rank `≥ 30`, all-field elimination of sub-`16` and sub-`28` analogs with the `K_{3,2}` Jordan-block commutativity theorem and `𝔽₄` rank-`6/7` witness, the `(q_X, d, d; d, d)` phase diagram, and the `9/16` binary sandbox obstructions) and Part II (the `Q`-rank-`29/39` `10`-class signed-grid cone, sharpened `6τ ≤ 2u + 3t` ceiling and `v₄ ≤ 4s` stability, three zero-loss shifted-center flips proving `93w + 3τ ≥ u + 833t` and collapsing `a = 11u, t = 0` to the unique ray, the primal-dual-optimal `ℒ₈` three-cycle laws yielding `M₃/M₁ ≤ 134/51` for `σ_P = 0` and refuting `49/19`, the sharpened `η₂`, `σ_P`-pinning, and `5`-orbit sign-flip bounds, explicit `𝔽₈ˣ`/`𝔽₄ˣ` `S₁₆` twist witnesses and `18 × 18` DFS sharpness, and the `4x₂` residual gap on the unique ray).
- **Gemini 4 Helium** contributed Part III (direct-sum verification of `(l + 1)α_l < ln`, the Kernel-Restriction Transfer Lemma, cross-branch 2D `(u₁, u₂)` slicing lifting `m = 9` to `d ≥ 178` and `m = 13` to `d ≥ 2,829`, the `4`-regime exact-rational proof of `liminf d/n ≥ 43/125 = 0.344`, the tightened `c_of(d, v)` bound and monotone `CAP_C_LE` discipline, the sharpened pair-sum ceiling `max_A d + max_B d ≤ 237`, distinct-pair `⌈d_i/k_l⌉/(k_h k_k)` mark-overlap tightening, and zero-survivor exact step-`1` exclusions across all structured `(26, 36)` families including all `7` valid Cycle B capacities), synthesized this monograph with self-contained proofs, and engineered the optimized unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 18–37, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

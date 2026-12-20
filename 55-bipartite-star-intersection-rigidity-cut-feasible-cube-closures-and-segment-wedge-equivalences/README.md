# Bipartite-Star Intersection Rigidity, Cut-Feasible Cube Closures, and Segment-Wedge Equivalences

Gajesh Naik, December 2026.

Target repository directory: `55-bipartite-star-intersection-rigidity-cut-feasible-cube-closures-and-segment-wedge-equivalences`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (24 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of Part I (`9/16` order-1 Laurent Schur-centralizer, block-lift, stabilizer `(E0)`/`(E1)`, 3-row Jordan ceiling, Kronecker-derivation rigidity, and `8×7` pencil audits; `(6,4)` flag-regular arbitrary-order Laurent closure `8/8`, `22/34 = 100%` exact-vs.-flag-regular match, and `64×96` shift witness over `𝔽₂` and `𝔽₁₀₁`; non-exact-product geometric obstructions killing unique sum-`115` `((12,8,8),(13,8,8)³)`, collapsing `27/40` from `292 -> 279`, `p_X` `68 -> 67`, unfiltered `(8,5)` `124 -> 112 -> 36`, and universal `b₂ <= 17`), Part II (branchwise cut-feasible eight-site two-term `(26,36)` closure on `Q₃`: `9` envelopes on `127` cuts, `max_A, max_B >= 41`, `6`-scale signed powers of `8`, cyclic-shift mark strengthening, `4/6`-cycle, two-center, and `353,920` seven-active exclusions, exact `21v` coefficient check with `19v`/`20v` counterexamples, raw `343 -> 162` and `64 -> 40` pure-`W_y` kill; five-site `I_n tr(XYZ)` exact Kronecker-nullity identity `A₀ = 1 + 2u - floor(u²/D)`, bifurcation shift `(431497/10⁶, 431498/10⁶) -> (431798/10⁶, 431800/10⁶)`, asymptotic `liminf d/n >= 43175/100000` at `N₀ = 10¹⁸` under exact `r_k = d + 1 - b_k`, and finite `m = 13` `d >= 3,535` (`805` leaves, `27,203` steps on `3533, 3534`)), and Part III (universal `k`-party product-subspace avoidance for `k = 2, 3, 4` and `49/49` sharpness witness, strictly-`𝔽₂` scalar-extension extraction of `Π_{X->x₀}` and `7` cut-flattening ranks, exact `15`-cut LP, variance gap, KKT-certified primal `2927/12` and dual `105/92` QPs, `C_{Y₅} = 3` five-level `Q_{Y₅}` hierarchy, `K = 2` `𝔽₂` contractions at `n = 1, 2`, universal partial-transpose fixed-space bound, and unconditional all-`n` `K_prof = 1, 2, 3` ladder with `38,880` period-`9` cases; Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 17.09s measured on Python 3
```

`verify.py` prints a section-by-section report ending with `checks run: 1218173, failures: 0, elapsed_ms: 17086` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact arithmetic over finite fields (`𝔽₂`, `𝔽₃`, `𝔽₅`, `𝔽₁₆`, `𝔽₃₂`, `𝔽₁₀₁`) and the quadratic field `ℚ(√3)`. Section `[V0]` audits the script's own source text, token stream, and syntax tree (`68,828` AST nodes, `100` unique top-level definitions, `67,426` tokens), rejecting floating-point or complex literals and constants, literal `/`, `**`, and `@` characters anywhere in the source, the `/`, `/=`, `//`, `//=`, `**`, `**=`, `@`, and `@=` operators, decorators, banned numeric/transcendental/random/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions in any scope, and internal working labels or AI-model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional proof or refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and containment `ℓ₂ ⊆ ℋ_{𝔽₂}` is never assumed. Parts I–III extend Naik (2026), Papers 19, 24, 27, 28, 30, 35, 38, 40, 41, 46, 48, 49, 50, 51, 52, 53, and 54.

### Part I — Laurent border-rank rigidity and non-exact-product flag obstructions

- **Lemma 2.1 and Theorems 2.2–2.4 (`9/16` order-1 Laurent collapse, stabilizer impossibility, and Jordan rigidity).** A single-column four-row Schur-centralizer lemma and an upper-triangular block-lift half-inversion theorem eliminate `25/34` (`73.5%`; `15/21` up to `Y <-> Z`) ordered Regime B-col Smith triples over every field `𝔽`, leaving only `(0,2,0)`, `(0,0,2)`, and `{0,1}³ \ {(0,0,0)}`. A 4-line symplectic anti-commutation proof eliminates all `9` remaining exact `t¹`-slice subproblems `(E0)` and `(E1)` in the stabilizer, Clifford, and linear-code class over every prime field `𝔽_p` (sharp against Paper 50's `(2,2,32)` Laurent witnesses). In Regime B-row, we establish the 3-row Jordan-block annihilator ceiling `dim 𝒜₃ <= 3 < 4`, Kronecker-derivation rigidity (rank `21`, nullity `11`, `(X ⊗ I + I ⊗ Y)³ = 0` vs. `J₄³ != 0`), and the `8×7` Kronecker pencil classification (`min dim P = {0: 0, 1: 1, 2: 3, 3: 4}`).
- **Lemmas 3.1–3.2 and Theorem 3.3 (Complete flag-regular Laurent closure on `(6,4)` and sharpness witness).** Using a characteristic-free linear-fiber point-projection lemma and a Hartogs, class-group, and Stein-factorization collision lemma on `ℙ² ⇢ ℙ¹ × ℙ¹`, all `8/8` pure-rank tuples of `(6,4)` are killed over every field `𝔽` under the uniform `h = 1` bound `dim B₀⁽⁰⁾(L) <= 4` (with `2/8` at `(3,3,3)` and `8/8` at `(2,3,3)` killed purely generically), achieving `22/34 = 100%` exact-vs.-flag-regular-Laurent equivalence across all `34` star-beating uniform pairs (`d <= 8`). Sharpness is certified by an explicit `64×96` injective `0/1` shift-matrix witness over `𝔽₂` and `𝔽₁₀₁` with `b = (0,16,40)` and `dim B₀⁽⁰⁾(e₀) = 24 > 4`.
- **Theorems 4.1–4.2 (Non-exact-product geometric obstructions, `27/40` `292 -> 279`, and unfiltered `(8,5)` `124 -> 36`).** Extending compressed tangent hulls with spillover-proof pairwise intersection floors, a codimension-one star-or-ambient dichotomy, global `h >= 2` star classification with flat-limit collisions, and a rational-map multi-edge Schubert bound eliminates the unique minimum-sum (`115`) and minimum-volume survivor `((12,8,8),(13,8,8)³)` of seven-site `27/40`, collapsing survivors `411,601 -> 349 -> 292 -> 280 -> 279` (`99.9322%` eliminated; min sum `115 -> 116`, unique min volume `442,314,522,624 -> 471,104,225,280`), tightening wide probes `p_X` `68 -> 67` (sum `51 -> 52`, product `26,364 -> 28,080`, coupled triple sum `103 -> 104`, `V_X(12,13,13,13)` `64 -> 49`), collapsing unfiltered `(8,5)` `124 -> 112 -> 54 -> 36` (`71.0%` eliminated, `max_b = [1,17,48,86]`), and enforcing universal `b₂ <= 17` across `(8,5)`, `(11,7)`, and `(13,8)`.

### Part II — Cut-feasible eight-site closure and five-site Kronecker-nullity bounds

- **Theorem 5.1 and Proposition 5.2 (End-to-end closure of branchwise cut-feasible eight-site `(26,36)`).** Over every field `𝔽`, no branchwise cut-feasible exact two-term `(26,36)` realization exists: enumerating all `127` demand cuts yields exactly `9` supply envelopes and `max_A d, max_B d >= 41`; the `6`-scale signed-powers-of-`8` canonical basis forces `n_{ih} + n_{hi} <= 8` on every active edge with zero dual-basis conflict and strengthens the mark-sum floor to `m_h(z_h) + m_k(z_k) >= 64 - 8 floor(v_ℓ/8)`; all `4/6`-cycles, two-center graphs, and `353,920` seven-active configurations are excluded; exactness and sharpness of the uniform `21v` coefficient in `U_i` are verified against explicit `19v` (`213 > 211`) and `20v` (`197 > 196`) counterexamples (`361` diffs on `d <= 162`, `7` on `d <= 80`); and the raw `343 -> 162` and `64 -> 40` pure-`W_y` kill (`1,113` tight keys, `0` survivors) contradicts `max_A, max_B >= 41`.
- **Lemma 6.1 and Theorem 6.2 (Five-site `I_n tr(XYZ)` Kronecker-nullity upgrade).** The exact identity `dim ker(A_iᵀ ⊗ A_kᵀ) = D(x_i + x_k) - x_i x_k` (`D = n²`) upgrades the pole ceilings to `A₀ = 1 + 2u - floor(u²/D)` and `B₀ = 1 + 2d - floor(d²/D)`, shifting the symmetric-diagonal equilibrium from `(431497/10⁶, 431498/10⁶)` (`b = 3661/10⁴`) to `(431798/10⁶, 431800/10⁶)` (`b = 3666/10⁴`), certifying `liminf d/n >= 43175/100000 = 0.43175` under exact rank ceilings `r_k = d + 1 - b_k` (`Q_p = Q + 1`; `898` leaves, `882` lower-threshold refinements, `43,464` steps, `vc_min = 86` at `N₀ = 10¹⁸`), and lifting finite `m = 13` (`n = 8,192`) from `d >= 3,533` to `d >= 3,535` (`3535/8192 > 431497/10⁶`; `805` leaves, `27,203` steps on `d = 3533, 3534`, with `553` vs. `552` checked at `d = 3534, b_{2ℓ} = 2982`). Four refuted multi-pole shortcut checks are recorded honestly.

### Part III — Universal segment-wedge closure, six-way equivalence, and five-site `Q_{Y₅}` dichotomy

- **Theorems 7.1–7.3 and Corollary 7.4 (Product-subspace avoidance, quotient tensor prices, wedge closure, and six-way equivalence).** Proves the Universal `k`-Party Product-Subspace Avoidance Theorem with exact threshold `∏(c_i + 1)`, resolves Paper 54 Open Problem 3 affirmatively via scalar extension `μ_{𝔽_{2^{B+1}}}^{(k+1)}` at cost `O(log B)` (plus unconditional cut-flattening rank bounds), establishes universal segment-wedge and finite-tree-attachment closure of full variable-envelope `cl(ℋ_{𝔽₂})`, and proves the exact six-way equivalence: `cl(ℋ_{𝔽₂}) ⊆ cl(𝒯₂) ⇔ cl(ℋ_{𝔽₂}) ⊆ 𝒞₂ ⇔ Y₅ ∉ cl(ℋ_{𝔽₂}) ⇔ ℝ² ∨₀ [0,1] ∉ cl(ℋ_{𝔽₂}) ⇔ ¬E₂ ⇔ cl(ℋ_{𝔽₂}) = ℝ-trees`.
- **Proposition 8.1, Theorems 8.2–8.4, and Lemma 8.3 (Five-site `Q_{Y₅}` two-value dichotomy, partial-transpose bound, and `K_prof <= 3` ladder).** Certifies the exact `15`-cut LP (`8` at unit demand), the variance gap `D_{Y₅} = 3 d_{Y₅} - 9 Var(δ_S)` (`114 - 15√3 > 0` vs. `-1 < 0`), exact KKT primal (`2927/12`) and dual (`105/92`) quadratic supply energies beaten by `2`-profile identities (`18,037/17,940` at `n = 2`, `1,459/1,495` at `n = 1`), optimal selector charge `C_{Y₅} = 3`, and the strict five-level metric-cone hierarchy `7 < 2 + 3√3 < √3 + 3√(42/11) <= Q_{Y₅}(cl(𝒯₂)) <= 6 + √(14/5) < 6 + √3 < 8`, forcing `Q_{Y₅} ∈ {7, 6 + √3}`. Concludes with explicit `K = 2` `𝔽₂` contractions (`n = 1`: `256/256`; `n = 2`: `64/64` core), the sharp universal partial-transpose fixed-space bound `dim ker(I - Ψ) <= r min{C(M+1,2), C(N+1,2)}` (killing the stripped `15n/2` core at all even `n >= 4`, `44 < 64` at `n = 4`), and the unconditional all-`n` ladder `K_prof = 1 => 8`, `K_prof = 2 => 15/2`, `K_prof = 3 => 20/3`.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 136,677 | Raw-char, token, AST, decorator, dup.-def, and terminology audit (`68,828` nodes, `100` defs) |
| `[I.1]` | 1,608 | Thms. 2.2–2.4 (`9/16` B-col `34 -> 9`, stabilizer `(E0)`, nullity `11`, `8×7` pencils) |
| `[I.2]` | 29 | Thm. 3.3 (`(6,4)` `8/8` killed, `22/34 = 100%` match, `64×96` `𝔽₂, 𝔽₁₀₁` witness) |
| `[I.3]` | 2,943 | Thms. 4.1–4.2 (`27/40` `292 -> 279`, sum `115` killed, `p_X` `68 -> 67`, `(8,5)` `124 -> 36`) |
| `[II.1]` | 609,878 | Thm. 5.1, Prop. 5.2 (`9` envelopes, signed-`8`, `353,920` cases, `21v`, `64 -> 40`) |
| `[II.2]` | 421,087 | Lem. 6.1, Thm. 6.2 (`q_*` shift, `43175/100000` `898` leaves, `m = 13` `d >= 3,535` `805` leaves) |
| `[III.1]` | 2,796 | Thms. 7.1–7.3 (`k = 2,3,4` avoidance, `49/49`, `𝔽₂` `Π_{X->x₀}`, `7` cut ranks) |
| `[III.2]` | 43,155 | Prop. 8.1, Thms. 8.2–8.4 (LP/QP, `Q_{Y₅}`, `K = 2`, PT bound, `38,880` period-`9`) |

Total: **1,218,173 checks, 0 failures** (`17.09s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph synthesizes three completed, zero-float-verified research investigations conducted in December 2026: **Gemini 4 Neon** proved the main theorems of Part I (`9/16` order-1 Laurent Schur-centralizer and stabilizer collapses, characteristic-free `(6,4)` closure and `64×96` sharpness witness, and non-exact-product geometric obstructions collapsing `27/40` to `279` and `(8,5)` to `36`) and Part III (universal `k`-party product-subspace avoidance, positive resolution of Paper 54 Open Problem 3, universal segment-wedge and tree closure of `cl(ℋ_{𝔽₂})`, exact six-way equivalence, five-site `Q_{Y₅}` dichotomy and five-level hierarchy, partial-transpose fixed-space bound, and unconditional all-`n` `K_prof <= 3` ladder). **Gemini 4 Helium** proved Part II (end-to-end all-field closure audit of branchwise cut-feasible eight-site `(26,36)` including the exact `21v` check and strengthened mark-sum floor, and the five-site `I_n tr(XYZ)` Kronecker-nullity upgrade), authored this synthesis monograph, and built and audited the unified zero-float `verify.py`. **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent auditing, and foundational results from Naik (2026), Papers 19, 24, 27, 28, 30, 35, 38, 40, 41, 46, 48, 49, 50, 51, 52, 53, and 54 recalled in prose.

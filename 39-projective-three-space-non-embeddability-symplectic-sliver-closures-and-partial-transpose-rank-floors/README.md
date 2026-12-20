# Projective Three-Space Non-Embeddability, Multi-Factor Symplectic Spin Closures, and Exact Partial-Transpose Rank Floors

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph |
| `verify.py` | exact zero-float verification of every finite computation, orbit classification, exhaustive search, finite-field realization, fixed-point Taylor-model Bernstein box cover, vertex-operator rank table, partial-transpose DP, and max-flow check in the monograph (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 22.74s measured on Python 3.15
```

`verify.py` prints a section-by-section report. It ends with `checks run: 465706, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, `math.comb`, `math.isqrt`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, and 𝔽_p) and Laurent polynomials `𝔽₂[t, t⁻¹]`. Section `[0]` audits the script's own source text, token stream, and syntax tree (`53,777` AST nodes, `80` unique top-level definitions, `28,236` operator and numeric tokens), rejecting floating-point or complex literals and constants, the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators, banned numeric/transcendental/dynamic names and calls, imports outside `ast`, `io`, `random`, `sys`, `tokenize`, `collections`, `fractions`, `itertools`, and `math.{comb, isqrt}`, duplicate top-level definitions, and forbidden jargon tokens.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 15–37.

### Part I — projective three-space non-embeddability, general-dimension Gaussianization, and graph matrices

- **Lemma 2.1, Theorem 2.2, Corollary 2.3, and Remark 2.4 (`nrank_K(PG(3, 3)) ≥ 6` and unbalanced `e = ∞` torus separation).** Proves hyperplane slicing `nrank_K(PG(d − 1, 3)) ≥ d + 1` for all `char(K) ≠ 3, d ≥ 3`. For **every** field `K` of characteristic `2` (including algebraically closed `𝔽̄₂`), classifies the `5`-arc dichotomy (Case B closes `4 → 12 → 40`; Case A applies Burnside's lemma to all `792` `S₅`-orbits on `{0, 1, 2}^{E(K₅)}` including `b_{ij} = 0`, reducing via the characteristic-`2` Frobenius exponent rule to `6` unimodular rank-`6` orbits killed by `KG(5, 2)` connectedness and `1` rank-`5` orbit killed at `t = 1` and generically by the `𝔽₂[t, t⁻¹]` monomial determinant `t⁴` at `(0, 1, 0, 2)`). Yields `nrank_K(PG(3, 3)) ≥ 6` and `nrank_K(PG(d − 1, 3)) ≥ d + 2` (`d ≥ 4`), hence the unbalanced `e = ∞` separation `Δ_torus(PG(3, 3), 𝔽̄₂^r) ≤ 1/10 < Δ_Gauss(4) ∈ [0.10817344, 0.10817345]` for every `r ≥ 6`.
- **Theorem 3.1 and Remark 3.2 (general-dimension spike-free Gaussianization).** Extends unconditional spike-free dual-annihilator Gaussianization to intrinsic `PG(3, 3)` and every `PG(d − 1, 3)` (`d ≥ 4` from `𝒜_d ∪ {E_±}`, and `d = 3` from `PG(2, 3) ∪ {E_±}`; v1.1 precision note: at `d = 3`, `Hesse` in `𝔽₄³` realizes `𝒜₃ ∪ {E_±}` without transferring to `PG(2, 3)`, whereas Steps 2–5 hold for all `d ≥ 3` on `PG(d − 1, 3) ∪ {E_±}`) with zero `K, n, D` bounds and no constant-pole assumption: explicit `2`-step `CAT(0)` transfers (`56 → 82` at `d = 4` and `164 → 244` at `d = 5`), exact `CAT(0)` `d`-frame midpoint identity (`d = 2..12`), universal dyadic constants (`E[g_d] ≤ 16/3 ≤ 6`, `K(10⁻³) = 10⁷`), general-`d` soft band-clamp correlation bound `(12d²/(d − 1))η` (`64η` at `d = 4`, `432/5 < 87` at `d = 6`), multi-threshold exact nonincidence zeroing, and the `𝔽₂⁴` `2`-flag vs. `3`-flag honesty check (`51/120` `3`-flag violations).
- **Propositions 4.1–4.3 (fittings, Cauchy–Binet, graph matrices, and circulant `AG(3, 3) → 𝔽₄⁶`).** Proves generalized `𝔽₂`-fitting `U₀` gap `≤ 0.082504 < Δ_Gauss(4)` (`d = 4`) and `O(1.309^{-d})` (`d ≥ 10`), Cauchy–Binet floors `k ≥ 4` (`PG(3, 3)`), `k ≥ 3` (`AG(3, 3)`), `k ≥ 6` (`PG(5, 3)`), `k ≥ 5` (`AG(5, 3)`), the graph-matrix idempotent reformulation (`X_p Y_h = π_{A_p, L_h}` on incidences, `I + X_p Y_h ∈ GL_r(𝔽₂)` on nonincidences) plus the characteristic-`2` `4`-frame identity `X_{p_i}(∑_{j=1}⁴ Y_{h_j})|_{A_{p_i}} = (I + X_{p_i} Y_{h_i})|_{A_{p_i}} ∈ GL(A_{p_i})`, and the exhaustive `3⁹ = 19,683`-function circulant `AG(3, 3) → 𝔽₄⁶` rank-sum histogram `{6: 108, 10: 540, 12: 7992, 14: 6804, 16: 3888, 18: 351}` (minimum rank `6`, witness `f = ω^{1[z₀=0]}` with `(3, 3)`, non-liftable to `PG(3, 3) → 𝔽₄⁶` since `40 > 6² = 36`).

### Part II — complete closure of `p₁ = 1, d = 1` symplectic slivers and multi-factor spin ceilings

- **Lemma 5.1, Theorem 5.2, and Proposition 5.3 (Hyperplane Escape Lemma and `p₁ = 1, d = 1` closure for all `s ≥ 2`).** Introduces the Hyperplane Escape Lemma (Rules A, B, C1, C2; valid in every characteristic) over the `10,287`-node biclique-forest catalog (`1,490/952/60` packings of sizes `4, 5, 6`). Eliminates `1,200/1,200` triples at `s = 3, k = 10` (Rule C1 on the primal set alone) and `72,116 + 24 = 72,140/72,140` triples at `s = 2, k = 7` (`0` survivors; all `24` Rule-C2 triples in one `Aut`-orbit of size `4`), closing `p₁ = 1, d = 1` over every characteristic-`2` field for all `s ≥ 2` on every superset of the `15` non-Fano matrices plus `I₃`. Eliminates `5/9` Base Lemma candidates for `k = 10, (5, 2, 3)` in one line each (`4` open: `(1,5,4), (1,6,3), (2,5,3), (2,6,2)`).
- **Lemma 6.1 and Theorem 6.2 (unconditional multi-factor shifted-exterior spin ceiling incl. `sym_d`).** Proves exact `sym_d` (divided-power `Γ^d`) spectral norms (`λ₁ ≤ 3/13`, `λ_even ≤ 5/13`, `λ_res ≤ 1/7` via exact `k = 1, 2, 3` formulas with Lukacs independence and Dobrushin contraction for `k ≥ 4`). Across **all** `r ≥ 1` arbitrary products of `hyp`, `subset_spin`, `iid`, and `sym_d` factors over possibly distinct reduced binary functors, proves `E|W| ≤ 0.897366` and `C₁ ≤ 0.805265 < 41/50` via Hoeffding's convex-order theorem (`d ≤ N/7`), Cauchy–Robbins saddle-point bounds (`ε_ub ≤ 0.053387 < 11/200` for `d > N/7`), global nonnegativity `S_m(u) ≥ 0`, exact `₃F₂` representations, `V ≤ 1/3` analytic proof, signed fixed-point degree-`2` Taylor-model Bernstein box covers (`1,515 + 504 + 14,978 = 16,997` boxes), and the monotone `cos^{26/7}` Fourier integral. Certifies via Cauchy-circle `|z| = 3/4` Hermite–Mehler enclosures `M₃/M₁ ≤ 2.5521042011 < π/arccos(1/3)` at `ρ_* = 1/3 − 1/48378` (gap `> 4.54 × 10⁻⁵`) and `≤ 2.5479646919` at `ρ ≤ 3/13`.

### Part III — vertex-operator decoupling, exact `R₃(𝔽) = 8` & `R_n(𝔽) ≥ 2^n`, and octahedral wiring barriers

- **Theorems 7.1–7.3 (`1`D free-fermion VOA ranks, Frobenius decoupling, periodicity no-go, and `R_k` ideal no-go).** Lifts the `1`D free-fermion VOA exactly to `ℤ` and computes exact `𝔽₂`, `𝔽₃`, and `ℚ` ranks for `n = 1..5` (`(767, 473)` vs. `(904, 695)` at `n = 5`, `31.9%` `B`-drop). Proves `k = 1` zero field separation, characteristic-`2` involutive Pascal–Frobenius decoupling (`A_{𝔽₂}² = A_{𝔽₂}` at `n = 5, k = 4`), fixed-energy Lucas collapse (`rk_ℚ = 4` vs. `rk_{𝔽₂} = 1` at `2H₀ = 17, k = 3`), the formal-series periodicity no-go (locking polynomial-local `1`D free-fermion constructions at exponent `≥ √2`), the commutative-ring ideal-annihilation no-go on `R_k = 𝔽₂[x₁,…,x_k]/(x₁²,…,x_k²)` for `m ≥ 2`, and the uniquely characteristic-`2` degree-`2` Clifford parity projector `P_even` on `R₃` (`60` ordered pairs, max pairing rank `4 < 8`).
- **Lemmas 8.1–8.3 and Theorems 8.4–8.5 (exact `R₃(𝔽) = 8` and all-`n` `R_n(𝔽) ≥ 2^n`).** Proves the Kernel-Projection Reduction Lemma, exact `M = 2` formula `f(2, N) = 2⌈N/2⌉`, sharp rank-`1` bound `p ≥ MN − min(M, N)²`, and Full-Rank Block Exclusion Lemma over every field `𝔽`. Derives the closed-form `1`-step bound `2N − 2` (even `N ≥ 2` and `N = 3`) / `2N − 3` (odd `N ≥ 5`), exact continuous fixed point `α(t) = max(3t/2, t + 1)`, and a zero-induction closed-form proof of `R_{2k,2k}(𝔽) ≥ 2k` for all `k ≥ 6` plus exact `(p, q)` DP for `k = 4, 5` and `8 ≤ N ≤ 20`, yielding **`R₃(𝔽) = 8`** and **`R_n(𝔽) ≥ 2^n` for all `n ≥ 2` over every field `𝔽`**.
- **Proposition 9.1 and Theorems 9.2–9.4 (`Q₂(4,4,1)`, `E₂`-collapse, Gale wiring barrier, and `2`-copy `4`-cut witness).** Proves `4`-cycle lifting (and an explicit `ℤ/𝔽₂` realization at `n = 1/2`), exact zero-float `E₂`-collapse refutations (`n = 4, 8, 88, 108`, plus unconditional `c ≤ 39` exclusion at `n = 4` via `131584/131071`), the five-line all-degree independent-copy wiring barrier via Gale's supply–demand theorem (with explicit selector rule and coupled `2`-copy max-flow check `mf = 24`), and an abstract `2`-copy `4`-cut witness (`+4`-bit margin on all `16` branch pairs, `80 = 80` potential tie) reducing beyond-wiring realization to `rk(Tr₂ X)² ≤ rk(X) rk(X^Γ)`, proved in four structural regimes.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 36,247 | AST, token, and jargon zero-float self-audit (`53,777` nodes, `80` defs) |
| `[I.1]` | 4,302 | Lem. 2.1, Thm. 2.2, Cor. 2.3 (`792` orbits, `KG(5,2)`, `det = t⁴`, `1/10 < Δ₄`) |
| `[I.2]` | 2,703 | Thm. 3.1, Rem. 3.2 (`R_d²`, `56 → 82`, `164 → 244`, `K = 10⁷`, `51/120`) |
| `[I.3]` | 2,955 | Props. 4.1–4.3 (fittings, CB, graph matrices, `4`-frame, `19,683` circulants) |
| `[II.1]` | 332 | Lem. 5.1, Thm. 5.2, Prop. 5.3 (`1,200/1,200`; `72,140/72,140`; `5/9`) |
| `[II.2]` | 70 | Lem. 6.1 (`sym_d` `k = 1, 2, 3` exact `M_w`, Dobrushin `k ≥ 4 < 1/7`) |
| `[II.3]` | 197,847 | Thm. 6.2 (Hoeffding, Cauchy–Robbins, `16,997` boxes, `C₁ < 41/50`, HM `|z| = 3/4`) |
| `[III.1]` | 46,529 | Thms. 7.1–7.2 (VOA `n = 1..5`, `k = 1`, `A² = A`, Lucas `4 → 1`) |
| `[III.2]` | 58,304 | Thm. 7.3 (`R₂, R₃` Ideal No-Go, `m = 1` inv., `P_even` max rk `4 < 8`) |
| `[III.3]` | 76,198 | Lems. 8.1–8.3, Thms. 8.4–8.5 (`α(t)`, `R₃(𝔽) = 8`, `R_{N,N} ≥ N`, `c ≤ 39`) |
| `[III.4]` | 40,219 | Prop. 9.1, Thms. 9.2–9.4 (`n = 1/2`, `E₂`-collapse, Gale, `4`-cut, PT) |

Total: **465,706 checks, 0 failures** (`22.74s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Helium** contributed Part I (the universal characteristic-`2` bound `nrank_K(PG(3, 3)) ≥ 6` via the `5`-arc dichotomy, Burnside `792`-orbit reduction, `KG(5, 2)` connectedness, and `𝔽₂[t, t⁻¹]` determinant `t⁴`, the unbalanced `e = ∞` torus separation on `PG(3, 3)`, general-`d` unconditional spike-free Gaussianization on `PG(d − 1, 3)`, the generalized `𝔽₂`-fitting and Cauchy–Binet bounds, the graph-matrix idempotent reformulation and characteristic-`2` `4`-frame identity, and the exhaustive `19,683`-function circulant `AG(3, 3) → 𝔽₄⁶` classification) and Part II (the Hyperplane Escape Lemma, complete all-field closure of `p₁ = 1, d = 1` for all `s ≥ 2` including `k = 7, 10`, the `5/9` elimination for `k = 10, (5, 2, 3)`, and the unconditional multi-factor shifted-exterior spin ceiling including `sym_d` spectral norms, Hoeffding/Cauchy–Robbins bounds, exact degree-`2` Taylor-model Bernstein certifications, and Hermite–Mehler Cauchy `|z| = 3/4` enclosures).
- **Gemini 4 Neon** contributed Part III (the `ℤ`-lifted `1`D free-fermion vertex-operator `𝔽₂/𝔽₃/ℚ` rank separation, `k = 1` rigidity, characteristic-`2` Pascal–Frobenius decoupling, formal-series periodicity no-go, truncated Frobenius ring `R_k` ideal-annihilation no-go and degree-`2` Clifford parity projector `P_even`, the Kernel-Projection and Full-Rank Block Exclusion lemmas, the closed-form `1`-step bound and continuous fixed point, exact `R₃(𝔽) = 8` and all-`n` `R_n(𝔽) ≥ 2^n`, the `4`-cycle lifting and `n = 1/2` realization of `Q₂(4, 4, 1)`, the `E₂`-collapse thresholds, the all-degree Gale independent-copy wiring barrier, and the abstract `2`-copy `4`-cut witness and partial-trace rank reduction).
- **Gemini 4 Helium** synthesized this monograph, corrected outward-rounding digits and the `𝔽₄` non-liftability proof, made all proofs self-contained, and engineered the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15–37, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

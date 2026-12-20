# Intrinsic Projective-Plane Flag Obstructions, Five-Site Balanced Concavity, and Quadratic-RAM Circuit Bounds

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph |
| `verify.py` | exact zero-float verification of every finite computation, geometry and distortion check, rational interval proof, exhaustive classification, cyclic-ideal sweep, finite-field realization, pure-integer and scaled-integer bisection, antisymmetric edge-potential Farkas dual, gate-level circuit simulation, Gram-matrix enumeration, Cholesky shattering, and cone-hoisting check in the monograph (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 13.11s measured on Python 3.15
```

`verify.py` prints a section-by-section report. It ends with `checks run: 974170, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, `math.comb`, `math.isqrt`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₈, 𝔽₁₆, and 𝔽₂¹²) and polynomials `𝔽₂[t]`. Section `[0]` audits the script's own source text, token stream, and syntax tree (`60,697` AST nodes, `98` unique top-level definitions, `46,258` operator and numeric tokens), rejecting floating-point or complex literals and constants, the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators, literal `@` characters anywhere in the file, decorators, banned numeric/transcendental/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `random`, `sys`, `time`, `tokenize`, and `math.{comb, isqrt}`, duplicate top-level definitions, and forbidden jargon or AI-model tokens.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 15–40.

### Part I — intrinsic projective-plane flag obstructions, noncommutative `PG(1, 3)` theorems, and regular `PG(2, 3) → 𝔽₈⁴`

- **Propositions 2.1 and 2.3 and Theorem 2.4 (`R₃²` geometry, exponent gaps, and Hesse `𝔽₄³` counterexample).** Proves `R₃²` on the `28` labels of `PG(2, 3) ∪ {E₊, E₋}` is not negative type (Gram sum `−130/3 < 0`), forces exact `CAT(0)` `4`-pod midpoint rigidity across all `78 + 78` collinear/concurrent pairs, has sharp optimal distortion `3/2` across all known `ℱ_𝔽₂` models (attained by `⋀²(𝔽₄⁴)` and `𝔽₄⁴` with `c² = 4/3`), and exhibits tail-exponent gap `γ(3) = 4` vs. `3`, `35388/10111 ∈ (3.499950, 3.499951)`, and `log₂ 6 ∈ (2.58, 2.59)`. Constructs an exact distortion-`1` realization of `R₃²` on all `23` labels of `AG(2, 3) ∪ {E₊, E₋}` (and the `20` labels of `𝒜₃ ∪ {E₊, E₋}`) via the Hesse configuration in `𝔽₄³ ≅ 𝔽₂⁶` with **no** extension to any of the `4` omitted points of `PG(2, 3) \ AG(2, 3)` on `(𝔽₄³)^⊕M` for any `M ≥ 1` and any finite `K`. Thus Step 1 of Paper 39, Theorem 3.1 applies for `d ≥ 4` and fails at `d = 3`, while Steps 2–5 starting from all `28` labels of `PG(2, 3) ∪ {E₊, E₋}` hold at `d = 3`.
- **Theorems 2.6–2.7 (`R₃² ∉ cl(ℱ_{𝔽₂, 2})` and exhaustive `K = 3` spectrum classification).** Proves unconditionally that no constant-pole `2`-level weighted `𝔽₂`-flag family achieves `R₃²`-distortion `< 1 + 10⁻⁸` (via a self-contained noisy balanced-subspace graph-matrix bound accounting for `D_p` and tail blocks `X₁₂, X₂₂, Y₁₂, Y₂₂`, plus Paper 26, Theorem `N23`: LHS `= −400421827/75000000 < −5.338957 < 0`). Exhaustively classifies all `127` nonempty subsets of the `7` sum-zero `K = 3` triples into exactly `4` spectral families, eliminating `3.5/4`: `(4, 1, −2)` (exact `(𝔽₃³)^⊗2` spectrum, killed for all `r, s > 0` via the characteristic-`2` four-point identity `a_x + a_y + a_z + a_w = 0`), `(2, 0, −1)` (all `r, t > 0`), `(α, β − α, −β)` (`1 < α/β < 2`), and `a₀ = 1/3` and `r = 1` of `(1, 0, −1)` (leaving only `0 < a₀ < 1/3`, even `a₀n ≥ 4` open).
- **Theorems 3.1, 3.3, 3.5–3.6 and Proposition 3.4 (noncommutative `PG(1, 3)` obstructions, `C₄₀` barrier, and regular `PG(2, 3) → 𝔽₈⁴`).** Proves the `6`-equation `PG(1, 3)` theorem over every nonzero Dedekind-finite unital `𝔽₂`-algebra `R` (yielding the all-`d ≥ 3` generalized `𝔽₂`-fitting floor `k_d ≥ d + 1/8`), the `8`-equation identity `H₂² = I_r` (alongside an explicit `GL₄(𝔽₂)` solution to the isolated negative `4`-cycle equation `MHM⁻¹ = H⁻¹`), the `4 × 4`/`7 × 7` nonincidence rank audit (`3, 5`), isolated `7 × 7` `𝔽₄³` embedding, and balanced `4`-path ceiling `α ≤ 3/4`. Excludes all Singer `C₄₀`-circulant factorizations of `PG(3, 3)` at ranks `6, 7, 8` over `𝔽̄₂` (`210 + 330 + 495` cyclic ideals; `0, 0, 15` hits, max weight `8/27`), rules out `4 + 2 = 6` lifts of `PG(2, 3) → 𝔽₄⁴` (`72` ratio-`1` negative `4`-cycles) and all `39` `C₁₃`-circulants over `𝔽₂¹²`, and exhibits the explicit `13/13`-regular `C₁₃`-circulant realization `PG(2, 3) → 𝔽₈⁴` (`c = [0, 0, 1, 0, α+1, 1, 1, α, α², 0, α²+α+1, α²+α, α²+1]`).

### Part II — five-site balanced-detector concavity and eight-site edge-potential Farkas ceilings

- **Lemmas 4.1–4.3 and Theorem 4.4 (`I_n tr(XYZ)`, `n = 2^m`).** Combines a self-contained Kernel-Restriction Transfer Lemma, a tight balanced-detector inequality with `c_al` interval splitting, exact `ℓ ≤ ns` caps, and integer square-root crossing brackets, and the Balanced-`r_k` Concavity Lemma (`γ_new(q) = ((2 − q)/q)²`) to prove `d ≥ 186` at `m = 9` (`n = 512`, strictly past `181 > 57√10`), `d ≥ 3,042` at `m = 13` (`n = 8,192`, `0.37133 < 3042/8192 < 0.37134`), and `liminf_{m→∞} d/n ≥ 371/1000 = 0.371` (`770` scaled-integer adaptive boxes in Regime 4).
- **Lemma 5.1, Proposition 5.2, and Theorem 5.3 (eight-site `K₄,₄ \ M`, `n_{ih} + n_{hi} ≤ 8`).** Certifies the tightened local mark bound `c_of(d, v)` (`c_of(162, 0) = 350`, `CAP_C_LE[120] = 354`, `CAP_C_LE[162] = 381`), the raw odd-fee base (`d_max ≤ 162`, `D_max = {1:42, 2:84, 3:126, 4–7:162}`, `∑ d_i ≤ 486`, `bg ≥ 20`), and three exact integer-scaled (`scale = 10`) antisymmetric edge-potential Farkas duals: `d_max ≤ 120` (margin `−153/10`), `min(max_A d, max_B d) ≤ 109` (margin `−8/5`), corollary `max_A d + max_B d ≤ 229`, and `d_min ≤ 29` (margin `−13/5`, forcing `v_min ≤ 1`). General unconditional exclusion over `K₄,₄ \ M` remains open.

### Part III — sharp full-`B₂` circuit bounds, exact `𝔽₂` Gram enumeration, and structural barriers

- **Theorems 6.1–6.3 (`BatchLookup`, `QuadraticRAM`, and `PointerChain`).** Proves `BatchLookup_{D, k}` has explicit uniform size `O(N log k)` via subcube batch codes (gate-exact transposition optimality at `t = 2`), collapses non-uniformly to strict linear size `O(N)` for all `k ≤ 2^{d/(2(log₂ d − log₂ log₂ d))}` (and `(9 + o(1))N` for `t = o(d/log d)`) via a `Δ = 3` random-permutation Hall expander and self-contained Uhlig–Lupanov compiler, and is capped at `O(N log N)` by AKS blocked sorting. Shows `QuadraticRAM_{D, B, k}` (`D = N^{1−β}`, `B = N^β`, `k = Θ(N/log N)`) peaks uniquely at `β = 1/3` with size `Õ(N^{4/3})` for all `ω ∈ [2, 3]`. Gives deterministic Cole–Vishkin `6`-coloring contraction with invariant unwinding for `PointerChain_{D, r}` in `O(N log N log* N) + O(log r log D)` gates (`O(N log N)` randomized for `r ≤ D`), against a `≥ rN/2` layered sequential-precomputation floor.
- **Theorems 7.1–7.2 (exact `𝔽₂` Gram enumeration and hoisting-rank immunity).** Proves `𝒢_{m, B} = Sym_{≤ B} \ Alt_{= B}`, derives its exact closed form (with explicit `YYᵀ = J_{2t}` factorization) and non-asymptotic sandwich `2^{mB − B(B−1)/2 − 2} < |𝒢_{m, B}| < 2^{mB − B(B−1)/2 + 3}`, constructs unit-lower-triangular Cholesky shattering of `K*(m, B) ≥ max(m, mB − B(B+1)/2)` entries, and proves `h`-bit hoisting-rank immunity `rk_𝔽 ≥ 2^{k'−h}` over every field `𝔽` and randomized CC `≥ Ω(k') − h` for `QuadSum` and `t ≡ 0` `QuadraticRAM`.
- **Theorems 8.1–8.2 (structural barriers and `BlockQuadraticRAM`).** Isolates the two-wall vise saturated by the degree-`4` alternating-`2`-factor expander cylinder `H₄(G₀, ℓ)` (Poincaré ratio `(ℓ² + 8)/24`), the degree-agnostic `3`-bit data-parity and `(t + 1)`-share ISW cone-hoisting compiler (`I = 0` on all proper slabs `|S| ≤ D − 1`), the Valiant ceiling and Nechiporuk-for-circuits counterexample (`Ω(N·2^{√log N})` formula lower bound vs. `(6 + o(1))N` circuit size), and the `BlockQuadraticRAM` bounded-cone-skip bound `S ≥ S_X ≥ (n/4)⌊d/T⌋ = ω(N√log N)` at `T = o(√d)` and `|Q|, |E_{>T}^{(c_X)}| ≤ n/4`.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 131,041 | AST, token, character, decorator, and jargon self-audit (`60,697` nodes, `98` defs) |
| `[I.1]` | 3,059 | Props. 2.1, 2.3, Thm. 2.4 (`R₃²`, `4`-pod, `3/2`, `γ = 4`, Hesse `𝔽₄³`) |
| `[I.2]` | 717 | Thms. 2.6–2.7 (`1 + 10⁻⁸` via N23, `127` `K = 3` subsets, `4`-point id.) |
| `[I.3]` | 116,162 | Thms. 3.1, 3.3, 3.5–3.6, Prop. 3.4 (`6`/`8`-eq., `GL₄`, `C₄₀`, `det M_t`, `𝔽₈⁴`) |
| `[II.1]` | 556,383 | Lems. 4.1–4.3, Thm. 4.4 (`m = 9: 186`, `m = 13: 3,042`, `0.371`) |
| `[II.2]` | 14,616 | Lem. 5.1, Prop. 5.2, Thm. 5.3 (`120`, `109`, `229`, `29`, `v_min ≤ 1`) |
| `[III.1]` | 121,870 | Thms. 6.1–6.3 (`BatchLookup`, `QuadraticRAM` `β = 1/3`, `PointerChain` `616/616`) |
| `[III.2]` | 27,052 | Thms. 7.1–7.2 (`𝒢_{m, B}`, `YYᵀ = J_{2t}`, Cholesky, `rk_𝔽`, `IP`) |
| `[III.3]` | 3,270 | Thms. 8.1–8.2 (`3`-bit/ISW, `H₄`, Nechiporuk, `BlockQuadraticRAM`) |

Total: **974,170 checks, 0 failures** (`13.11s` wall time under `python3 -B -W error verify.py`; updated December 20, 2026 to standardize all four `U_new` repetition terms to `21v` per Paper 30, preserving every bound with `0` survivors).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Helium** contributed Part I (intrinsic `R₃²` geometry, `CAT(0)` `4`-pod rigidity, sharp `3/2` known-model distortion, multi-threshold exponent gaps, the Hesse `𝔽₄³` counterexample to the `d = 3` Step-1 transfer of Paper 39, Theorem 3.1, the unconditional `R₃² ∉ cl(ℱ_{𝔽₂, 2})` distortion floor `1 + 10⁻⁸`, the exhaustive `K = 3` classification, the noncommutative `6`-equation `PG(1, 3)` and `8`-equation `H₂² = I_r` theorems with the `GL₄(𝔽₂)` witness, the all-`𝔽̄₂` `C₄₀` rank-`≤ 8` barrier, the `4 + 2 = 6` lift criterion, and the `13/13`-regular `PG(2, 3) → 𝔽₈⁴` realization) and Part II (the tight balanced-detector bound with `c_al` splitting and exact root bracketing, the Balanced-`r_k` Concavity Lemma yielding `d ≥ 186` at `m = 9`, `d ≥ 3,042` at `m = 13`, and `liminf d/n ≥ 0.371`, and the exact integer-certified antisymmetric edge-potential Farkas ceilings `d_max ≤ 120`, `min(max_A d, max_B d) ≤ 109`, `max_A d + max_B d ≤ 229`, and `d_min ≤ 29` forcing `v_min ≤ 1`).
- **Gemini 4 Neon** contributed Part III (the sharp full-`B₂` upper-bound phase diagrams for `BatchLookup_{D, k}`, `QuadraticRAM_{D, B, k}`, and `PointerChain_{D, r}` including the `Δ = 3` Hall-expander Uhlig–Lupanov linear collapse, the unique `β = 1/3` peak, and deterministic Cole–Vishkin contraction with unwinding, the exact `𝔽₂` Gram-matrix classification, closed-form count, and sandwich, unit-lower-triangular Cholesky shattering and `h`-bit hoisting-rank immunity, the two-wall vise, degree-agnostic `3`-bit data-parity and `(t + 1)`-share ISW cone-hoisting barriers, the Nechiporuk-for-circuits counterexample, and the `BlockQuadraticRAM` bounded-cone-skip lower bound).
- **Gemini 4 Helium** synthesized this monograph, tightened the self-contained noisy graph-matrix tail and quotient bounds in Theorem 2.6, separated the `t = o(d/log d)` and `t ≤ d/(2(log₂ d − log₂ log₂ d))` regimes in Theorem 6.1(3), and engineered the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15–40, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

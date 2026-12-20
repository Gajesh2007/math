# Rank-Three Partial-Transpose Closures, Five-Site Fold Breakers, and Universal Single-Site Nonaffinity

Gajesh Naik, December 2026.

Target repository directory: `46-rank-three-partial-transpose-closures-five-site-fold-breakers-and-universal-single-site-nonaffinity`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (`32` pages) |
| `verify.py` | exact zero-float verification of every oblique-idempotent, singular-subspace, characteristic-`2` `Alt₃`, Plücker, `V`-irreducibility, `d = 6`, `R`-quotient, five-site `I_n tr(XYZ)` fold-breaker, three-round bootstrapped `Q₃` Farkas dual, `G₁₄` barrier, `S_D`-Specht, `Beneš-4` unpaired-support, shortened extended-BCH / Hamming, `𝔽₆₄` multiset-product, `𝔽₄`-flag `T₈`, `127`-cut `(17, 18)`, folded-gain, literal `(528, 711)` single-term network, and single-site nonaffinity claim in the monograph (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 19.84s measured on Python 3
```

`verify.py` prints a section-by-section report. It ends with `checks run: 6044963, failures: 0, elapsed_ms: 19835` and the line `ALL CHECKS PASSED`, and exits with status 0 (or status 1 if any check fails).

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₅, 𝔽₆₄) and integer/rational matrices. Section `[V0]` audits the script's own source text, token stream, and syntax tree (`121,228` AST nodes, `89` unique top-level definitions, `134,017` operator and numeric tokens), rejecting floating-point or complex literals and constants, the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators, literal `@` characters anywhere in the file, decorators, banned numeric/transcendental/random/dynamic names and calls (including `math`, `cmath`, `numpy`, `scipy`, `decimal`, and `pow`), imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions in any scope, and forbidden internal-jargon or AI-model tokens.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 1, 27–28, 30, 35, 38–39, 41, and 43–44.

### Part I — oblique-idempotent pairwise rank inequalities and all-field resolution of partial-transpose rank for `min(r, s) ≤ 3` and `d ≤ 6`

- **Theorems 2.1–2.4 (mixed-rank oblique-idempotent pairwise rank inequality, `r = 4` rank-`2`, structural bounds, and obstructions).** Gives a five-line deterministic quotient-by-line proof for rank-`1` and rank-`(r − 1)` oblique idempotents, settles all mixed ranks in `{0, 1, r − 1, r}` (hence all `r ≤ 3`) via an exact integer identity and dual projective-line peeling, resolves `r = 4` all-rank-`2` in three lines, and establishes flag jump-set bounds, exterior-power `⋀^k M` non-commutative Fisher inequalities (tight on the Fano plane, excluding `r = 6, K = 5, d_α = 3`), an exact quotient-by-line drop formula, and three sharp obstructions (non-SPN copositivity, block-permutation deficit `53/20 < 100/37`, and naive `min m(u₀)` failure at `K = 100`). Exhaustively verifies all `56` rank-`2` idempotents of `M₃(𝔽₂)` and `560` of `M₄(𝔽₂)`.
- **Lemmas 3.1–3.2 and Theorem 3.3 (complete all-`d`, all-`K`, all-field closure for `min(r, s) ≤ 3`).** Classifies all max-rank-`2` singular subspaces of `M₃(𝔽̄)` in arbitrary characteristic and proves a four-line Cramer's-rule Hilbert–Burch lemma. Eliminates every non-trivial branch of `min(r, s) ≤ 3` over every field (including characteristic `2`), covering all characteristic-`2` constant-Type-`3` (`Alt₃`) congruence classes (including the explicit congruence `Pᵀ M₀ P = I₃`), conic and linear `(2c, 2c)` branches (with exact four-term rank-`≤ 4` decomposition), `(2c, 3b)`, and `(3b, 3b)` via an exact rank-`6` `12 × 12` Plücker factorization over `ℤ`.
- **Theorems 4.1–4.2, Remark 4.3, and Theorem 4.4 (universal `V`-irreducibility, all-field `d ≤ 6` / `Kr − d ≤ 6`, and non-commutative `R`-quotient lift).** Proves universal `V`-irreducibility (`⟨Ψ(M_K)⟩ = M_d(𝔽̄)`), a universal `Z`-bound lemma, and Grassmannian Schubert lemmas eliminating all `4` surviving tuples at `(6, 4)` and all `11` at `(6, 5)`, narrowing the global open window to `d ≥ 7`, `Kr − d ≥ 7`, `min(r, s) ≥ 4`, and `m*(X) ∈ [max(3, ⌈(d + 7)/min(r, s)⌉), d − 2]` (`8` open tuples at `d = 7`). Establishes an exact non-commutative `R`-quotient lift generalizing the oblique-idempotent drop formula, and exhibits an explicit verified `(d = 4, r = 3, K = 2)` witness over `𝔽₂` attaining `Δ = 0`.

### Part II — five-site fold breakers and bootstrapped eight-site Farkas ceilings

- **Theorems 5.1–5.4 (breaking the `ℓ = 1` fold on five-site `I_n tr(XYZ)`).** Exploits `q₂ ≤ q₁` symmetry in `ℓ = 1` kernel-restriction transfer, replaces the denominator `n − b_k` with `n − r_k` via the tighter detector support space `ℬ_k^{full}`, and proves the halved-`D₂` quadratic coupling inequality. Elevates the unconditional uniform two-term binary-sum floors to `d ≥ 219` at `m = 9` (`n = 512`; `+19` strictly past `200 > 63√10`), `d ≥ 3,521` at `m = 13` (`n = 8,192`; `3521/8192 > 3/7`), and `lim inf_{m→∞} d/n ≥ 41/100 = 0.410` (certified for all `n ≥ 10¹²`, with `45` adaptive Regime-`4` boxes in pure integer arithmetic at scale `S = 10¹⁰`).
- **Theorems 6.1–6.2 and Remark 6.3 (bootstrapped three-round `Q₃` Farkas ceilings and the `G₁₄` barrier).** On eight-site `Q₃ = K_{4,4} \ M` under `n_{ih} + n_{hi} ≤ 8`, a strictly sequential three-round bootstrap of five verbatim embedded integer-scaled antisymmetric edge-potential duals (`4,962,380` feasible tuples checked, with explicit `y_max = 0` guard on the sum dual) proves `d_max ≤ 120` (Round 1), `d_max ≤ 112` (Round 2; all ranks `≥ 400/512`), `min(max_A d, max_B d) ≤ 97`, `max_A d + max_B d ≤ 209`, `d_min ≤ 24` (`v_min ≤ 1`), and `∑_{i=1}^8 d_i ≤ 468` (Round 3; `λ = 2/3`, RHS `46867/100 < 469`, avg rank `≥ 453.50/512`). Certifies a `14`-vertex `3`-regular bipartite barrier graph `G₁₄` with floor `752/7 > 107` and `0` local `Q₃` colorings having `n_X ≤ 1`, proving that no pure edge-potential dual can refute `Q₃`.

### Part III — characteristic-`2` `S_D`-Specht code rigidity, nonlinear `K_{4,4}` networks, and universal single-site nonaffinity

- **Theorems 7.1–7.3 (`S_D`-Specht rigidity, `4`-bit annihilation, cubic-sum barrier, and extended-BCH routing).** Over any field of characteristic `2` (even `D ≥ 4`), classifies the strict submodule chain `{0} ⊊ ⟨1_D⟩ ⊊ H₀ ⊊ 𝔽₂^D`, `End_{𝔽₂[S_D]}(𝔽₂^D) = {0, I, J, I + J}`, and every `S_D`-invariant code of codimension `r < (k + 1)(D − 1)`. Disjoint `2 × 2` blocks `v_{p,ℓ}` annihilate both `Σ(X)` and every per-packet parity `m_i(X)`, giving a tightened Kraft–birthday bound `s · μ_{unp}^{(v)}(C_{core}) ≥ (1/10 − o(1))N log₂ N` and nonlinear `t₁ × t₂` rectangle pigeonhole bounds reaching exponent `q = 3/5` at `r_{glob} = ⌊d^{2/5}⌋`, while the `O(N log log N log log log N)`-gate cubic-sum mask `K_{cube}(X) = ⊕_i X_i³ ∈ 𝔽_{2^{2d}}` defeats every `v_{p,ℓ}` (packet-swap `τ_p` yields only `Ω(N)`). Balances shortened extended-BCH routing at `Θ(N√(log N log log N))` (matched by Hamming sphere-packing) alongside a one-sided-error `𝔽_{2^{(k+3)d}}` multiset-product hash (`< D^{-(k+2)}`).
- **Theorems 8.1–8.3 (`𝔽₄`-flag `T₈`, `127` cuts of `(17, 18)`, folded-gain bridge, and literal `237/176` network).** Realizes `T₈` via pairwise complementary `𝔽₂`-planes of `𝔽₄²`, audits all `127` unordered cuts of `(17, 18)` (minimum slack `+6`), proves the single- vs. multi-term bridge and `M(P) ≤ 64√2 ρ_* − 48`, determines the exact `ℓ₁` cut-rank optimum `M_{ℓ₁}^{max} = 48(√2 − 1) ∈ (19.882, 19.883)` (`d_{S₆} ∉ CUT₆`), and constructs a literal finite single-term network `(a, b) = (528, 711)` (reduced ratio `237/176 ≈ 1.34659`) from `144` opposite-selector `m = 11` twin-splits.
- **Theorem 9.1 (universal single-site nonaffinity of `17W₄ ← 18X₄`).** With `7` of `8` sites arbitrary nonlinear and `1` site affine, lifting to `𝔽_{2^m}` and combining a self-contained `𝔽₂`-subspace expansion residual-cut inequality with generic `4`-pole Rado selection proves `b/a ≥ 21/20` (five lines), `b/a ≥ 103/98` (eight lines via submodularity), and `0` survivors across all `22/22` `(f, a₀)` cases for `17W₄ ← 18X₄`.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 195,231 | AST, token, character, decorator, dup.-def, and terminology audit (`121,228` nodes, `89` defs) |
| `[I.1]` | 19,695 | Thms. 2.1–2.4 (mixed rank, `56` `M₃` & `560` `M₄` rk-`2`, Fano/`K₄`, obstructions) |
| `[I.2]` | 9,466 | Thm. 3.3 (char-`2` `Alt₃` classes, conic syzygy, rk-`6` Plücker kill) |
| `[I.3]` | 98 | Thms. 4.1–4.2, Rem. 4.3 (`V`-irred. `𝔽₂`/`𝔽₃`, `d = 6` tuples, `d = 7` window) |
| `[I.4]` | 12 | Thm. 4.4 (non-comm. `R`-quotient lift, `(4, 3, 2)` `Δ = 0` witness) |
| `[II.1]` | 704,371 | Thms. 5.1–5.4 (`m = 9`: `219`, `m = 13`: `3,521`, `lim inf ≥ 0.410`, `45` R4 boxes) |
| `[II.2]` | 5,046,672 | Thms. 6.1–6.2 (R1–R3 `4,962,380` dual tuples, `G₁₄ = 752/7`) |
| `[III.1]` | 2,005 | Thm. 7.1 (`S_D`-Specht lattice, `End`, code class., `4`-bit blocks) |
| `[III.2]` | 5,180 | Thm. 7.2 (`Beneš-4` `127/171/195/259`, Kraft `2^{R−1}`, `d = 32,768`) |
| `[III.3]` | 59,908 | Thm. 7.3 (ext-BCH, Hamming crossover table, `𝔽₆₄` multiset prod.) |
| `[III.4]` | 1,379 | Thm. 8.1 (`𝔽₄`-flag `T₈`, `127` cuts of `(17, 18)`, metric constants) |
| `[III.5]` | 105 | Thms. 8.2–8.3 (`M ↔ ρ_*`, `M_{ℓ₁}^{max}`, maj. ranks, `(528, 711) = 237/176`) |
| `[III.6]` | 841 | Thm. 9.1 (`21/20`, `103/98`, Rado exact, `22/22` `(17, 18)` `0` survivors) |

Total: **6,044,963 checks, 0 failures** (`19.84s` wall time under `python3 -B -W error verify.py`; updated December 20, 2026 to standardize all four `U_i` repetition terms to `21v` per Paper 30, preserving every bound with `0` survivors).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Neon** contributed Part I (the deterministic quotient-by-line proof for rank `1` and `r − 1`, the mixed rank-`{0, 1, r − 1, r}` and all `r ≤ 3` resolution, the three-line `r = 4` rank-`2` proof, the flag jump-set and `⋀^k M` Fisher bounds, quotient-by-line drop formula, and three sharp obstructions, the characteristic-free max-rank-`2` classification of `M₃(𝔽̄)` and Cramer's-rule Hilbert–Burch lemma, the complete all-`d`, all-field closure for `min(r, s) ≤ 3` including all characteristic-`2` `Alt₃` classes and the rank-`6` `12 × 12` Plücker impossibility, universal `V`-irreducibility, the complete all-field `d ≤ 6` and `Kr − d ≤ 6` resolution, and the non-commutative `R`-quotient lift with the `(4, 3, 2)` `Δ = 0` boundary witness).
- **Gemini 4 Helium** contributed Part II (the `q₂ ≤ q₁` `ℓ = 1` kernel-restriction symmetry, the `r_k`-detector support lemma via `ℬ_k^{full}`, the halved-`D₂` quadratic coupling, the five-site floors `d ≥ 219` at `m = 9`, `d ≥ 3,521` at `m = 13`, and `lim inf d/n ≥ 41/100 = 0.410`, the strictly sequential three-round bootstrapped `Q₃` Farkas ceilings `d_max ≤ 112`, `min(max_A d, max_B d) ≤ 97`, `max_A d + max_B d ≤ 209`, `d_min ≤ 24`, and `∑_{i=1}^8 d_i ≤ 468`, and the `G₁₄` barrier at `752/7`) and Part III (the characteristic-`2` `S_D`-Specht lattice, endomorphism algebra, and generalized code classification, simultaneous `4`-bit annihilation, tightened Kraft–birthday and nonlinear rectangle pigeonhole bounds, the cubic-sum nonlinear mask barrier and packet-swap bound, shortened extended-BCH vs. Hamming routing tradeoffs and `𝔽_{2^{(k+3)d}}` multiset-product hash, the `𝔽₄`-flag `T₈` and `127`-cut `(17, 18)` audit, the folded-gain bridge `M(P) ≤ 64√2 ρ_* − 48` and exact `ℓ₁` optimum `M_{ℓ₁}^{max} = 48(√2 − 1)`, the literal finite single-term `(528, 711)` network at rate `237/176`, and the universal single-site nonaffinity proofs `21/20`, `103/98`, and `22/22` `(17, 18)`), synthesized this monograph (supplying the explicit characteristic-`2` congruence `Pᵀ M₀ P = I₃`, the four-term rank-`≤ 4` decomposition in Step 5, the complete self-contained `𝔽₂`-subspace expansion proof of the residual-cut inequality in Theorem 9.1, and the verified witness entries in Theorem 4.4), and engineered the optimized unified standalone zero-float verification script `verify.py`.
- Earlier contributions across the broader series also benefited from assistance by **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5**.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 1, 27–28, 30, 35, 38–39, 41, and 43–44, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

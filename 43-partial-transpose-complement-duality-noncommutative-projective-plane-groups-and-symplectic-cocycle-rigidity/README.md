# Partial-Transpose Complement Duality, Noncommutative Projective-Plane Groups, and Symplectic Cocycle Rigidity

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph |
| `verify.py` | exact zero-float verification of every algebraic, finite-field, rational, involution, singularity, subspace-classification, matrix-product-state, linear-programming minimax, exhaustive multi-copy witness, group-theoretic, Todd–Coxeter, Gaussian interval-enclosure, symplectic Gram-matrix, matching-elimination, parity, decomposition, cocycle, and 227-sliver claim in the monograph (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 7.68s measured on Python 3
```

`verify.py` prints a section-by-section report. It ends with `checks run: 337111, failures: 0` and the line `ALL CHECKS PASSED (7683 ms)`, and exits with status 0. It exits with status 1 if any check fails.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₅, 𝔽₈, 𝔽₁₆, and 𝔽₁₀₁). Section `[0]` audits the script's own source text, token stream, and syntax tree (`46,203` AST nodes, `66` unique top-level definitions, `24,824` operator and numeric tokens), rejecting floating-point or complex literals and constants, the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators, literal `@` characters anywhere in the file, decorators, banned numeric/transcendental/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `sys`, `time`, and `tokenize`, duplicate top-level definitions, and forbidden jargon or AI-model tokens.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 15–42.

### Part I — partial-transpose complement duality, singular subspaces, and all-degree submodular barriers

- **Theorem 2.1 and Corollaries 2.2–2.4 (complement duality, `K ≤ 2`, `m*`, and `X^Γ = X` for `K ≤ 4`).** Proves the exact defect-invariance identity `rk(X^Γ) − d²/r = rk(M^Γ) − (Kr − d)²/r` over every field `𝔽` (including characteristic `2`) via a `6`-line involution `Ω² = I_{K²r}`. Resolves `rk(Tr₂ X)² ≤ rk(X) rk(X^Γ)` unconditionally for `K ≤ 2` (sharp at `(4, 3, 2)` over `𝔽₂`), derives the minimal compression threshold `m*(X) ≥ ⌈2d / min(r, s)⌉`, and extends `X^Γ = X` (`rk(Tr₂ X) ≤ rk(X)`) from `K = 2` to `K ≤ 4` over every field `𝔽`.
- **Theorem 2.5 and Remark 2.6 (`4 × 4` block-lower-triangular decomposition, generic locus, and `min(r, s) ≤ 2`).** Decomposes `X^Γ` into strict `4 × 4` block-lower-triangular form, proves the Max-Rank Tangent Lemma resolving the Zariski-open dense locus `det([vᵀ B_i A_j u]) ≢ 0`, proves the inequality unconditionally for `min(r, s) ≤ 2` over every field `𝔽`, and gives explicit `𝔽₁₀₁` boundary witnesses (`nilp_W(7, 3, 3)`, `2blk_nilp(8, 4, 3)`) showing why the `1`-step bound fails when `c̃ < c`.
- **Theorems 3.1 and 3.3 and Remark 3.2 (universal `d ≤ 4`, diagonal harmonic bound, finite groups, and non-submodular separation).** Proves characteristic-free determinant-preserver rigidity (`m*(X) = d`) and classifies `8`-dimensional singular subspaces in `M₄(𝔽̄)` containing a rank-`3` matrix, resolving `rk(Tr₂ X)² ≤ rk(X) rk(X^Γ)` unconditionally for all `d ≤ 4` over every field `𝔽` (open window: `d ≥ 5, min(r, s) ≥ 3, K ∈ [⌈2d/min(r, s)⌉, d − 1]`, minimal cases `(5, 3, 4, s ≤ 8)` and `(5, 4, {3, 4}, s ≤ 6)`). Proves `∑ 1/d_i^{out} ≤ rk_𝔽(M)` (implying `rk·nnz ≥ d²` and Meshulam's support-rank bound for every finite group, plus abelian `𝔽̄[G]` with `char 𝔽 ∤ |G|`), and exhibits a `3 × 3 × 2 × 2` non-submodular separation (`8 < 9` while `4 ≤ 8`) over every field `𝔽`.
- **Theorems 4.1–4.3 (`3`-shore hierarchy, all-degree submodular barrier, and exact multi-copy octahedral gaps).** Gives the exact `3`-site MPS form, unconditional `r₄ = 1` proof, conditional `2`-step bounds `r₁ r₂² r₄ K₁, r₁² r₂ r₄ K₂ ≥ d⁴`, and an `h`-step telescoping submodular proof of `(4.1_h)` for all `h ≥ 1`. Eliminates all submodular cut-rank functionals of every degree `h ≥ 1` on every `1`-copy-covered family via Lovász extension and LP minimax (checked on non-wiring `𝔽₂` linear codes). Establishes exact `2`-copy global maximum gaps `+8` bits (`g = 9` UNSAT) on `(16, 16, 4)` (Paper 35, Thm. 4.5) and `+34` bits (`g = 35` UNSAT) on `(54, 54, 54)` (Paper 35, Thm. 4.4), two optimal `3`-cut `+8`-bit witnesses (Witness II reducing even for arbitrary non-factored `14`-leg tensors to violating the `2`-shore inequality alone), and an `h`-copy hierarchy saturating at `+24` bits for all `h ≥ 7`.

### Part II — noncommutative projective-plane groups, non-constant-pole exclusion, and multi-threshold barriers

- **Theorems 5.1–5.4 (`K = 3` Family `(iv)` reduction to `Γ` and unconditional kills).** Identifies canonical `𝔽₃` realizations `End(𝔽₃³)`, `𝔰𝔩₃(𝔽₃)`, and `𝔭𝔤𝔩₃(𝔽₃)` (`a₀ = 2/9, 1/4, 2/7`), and eliminates `a₀ ∈ (220/679, 1/3]` (`220/679 ∈ (0.32400, 0.32401)`) via Paper 26, Thm. 2.4. Eliminates all `P`- and `s`-parameters without commutativity to reduce every `M_r(𝔽₂)` realization to the `3`-generator group `Γ = ⟨a, b, m | mam⁻¹ = ba⁻¹b⁻¹, m² = b⁻¹aba⁻¹, abmbam = 1⟩` with `I + m, I + abm, I + m⁻¹b⁻¹ ∈ GL_r(𝔽₂)` plus linear system `(L1)–(L2)`. Kills all commutative-field-homomorphic unital `𝔽₂`-algebras, scalar `A_d = A_e = A_f = I`, all of `GL₂(𝔽₂)` (`3` conjugacy classes, `29` `Γ`-hits, `0` good), `GL₃(𝔽₂)` (`6` classes, `551` `Γ`-hits, `0` good), `𝔽₈ ⋊ C₃`, and all `M_d²`-central realizations (forcing `z³ = I` and refuting `(L1)–(L2)` for every semisimple `A_f`, incl. `H₃(ℤ/pℤ) ⋊ C₂` and explicit `M₃(𝔽₄) ≤ M₆(𝔽₂)` rank `24/36` incompatibility). Todd–Coxeter proves `Γ/⟨m^k = 1⟩ ≅ C₂²` for `k ∈ {1, 3, 5, 7}`.
- **Theorems 6.1–6.3 (non-constant-pole `K = 2` exclusion and two `(⋆₃)` realizability barriers).** Proves unconditionally that no `K = 2` flag family in `ℱ_{𝔽₂, 2}` with arbitrary non-constant poles realizes exact `R₃²` on `PG(2, 3) ∪ {E_±}`. Rigorous zero-float rational Gaussian enclosures confirm that Paper 26, Thm. 2.4, Paper 32, Lem. 2.1(b), Paper 31, Thm. 7.1, `F_basic`/`F_*` (`L₁ = 67`), `3J_{+1/2}(s, −s) ≤ 1`, and `Q_x` all fail to refute `(⋆₃)`. Constructs exact `𝔽₂`-realizability barriers `⋀²(𝔽₈⁴) ≅ 𝔽₂¹⁸` (`100%`-regular `S = {0}`, `325` pairs, `78 + 78` four-pod inclusions, `234` zero triples) and `4`-edge-colored `(𝔽₈⁴ ⊗ 𝔽₈^{4t}) ⊕ ((𝔽₈⁴)* ⊗ 𝔽₈^{4t}) ⊕ 𝔽₈^K` (`S = {−s, +s}` for all `s ≥ 2`, verified on `𝔽₈³²` and `𝔽₈⁶⁵`).

### Part III — seventeen-matrix symplectic extension, `(2, 5, 3)` elimination, and even-`m` `k = 31m` cocycle rigidity

- **Theorems 7.1–7.2 (`17`-matrix `𝔽₈³⁸` `(1, 0, 3)` model and `(2, 5, 3)` `u = 0` matching elimination).** Extends Paper 42, Thm. 5.5 untouched to an explicit nondegenerate (`rk G₃₀ = 30`, `rk B₃₈ = 38`) totally isotropic `4`-subspace model of `(1, 0, 3), (0, 1, 3), (0, 4, 0)` across all `136/136` pairs of `ℳ₁₇ = {0, 7 pts, 7 lines, I₃, E₁₂} ⊂ M₃(𝔽₃)` (and proves `det([u_V, u_W, u_X, u_Y]) ≠ 0` forces `w_A = 0 ∨ w_B = 0`). Four universal all-char-`2` lemmas (Lemmas T, Z, A, D) eliminate `20/20` edges at `|S₁| = 1, S₂ = ∅`, `0/320` survivors for `(|S₁| = 1, |S₂| ≤ 1)`, and `16/20` edges (`O₁, O₂, O₄, O₅`) for all matchings `S₂` among all `2,767` non-Fano matchings (leaving `704` pairs in `O₃` with the opposite `h`-edge in `S₂`; `28/152` killed at `|S₁| = 2, S₂ = ∅`).
- **Theorems 8.1–8.3 and Proposition 8.4 (five-matrix parity, `V_X ⊕ V_Z`, cocycle law, and `227`-sliver scan).** Proves `2⌈r₁/2⌉ ≤ a₂ + 3r₁ − k` on `{0, A, B, E₁₂, I₃}` for all `p₁ = 0`, arbitrary `p₂ ≥ 0`, arbitrary `W' ≠ 0`, and zero homogeneity (`300` odd-`r₁` cases and `6` new `k ≤ 35` Lagrangian kills; `k = 13, (8, 5, 0)` slashed to `[(4, 8, 1)]`). Establishes exact `V_X ⊕ V_Z` decomposition across all `19,683` matrices of `M₃(𝔽₃)` (`117 + 117` idempotents, `S₅₇` with `24` orthogonal frames, `2`-line parity recovery), tightens zero-slack even-`m` `k = 31m` to `E' = A ⊕ B ⊕ C` (`m` each), `H_T ⊕ H_h = U`, and cocycle law `f_U = f_Z, f_V = f_Y, f_W = f_X, f_W ∘ f_U = f_V` (with symmetric and asymmetric `GL₃(𝔽₃)²`-translates), and upgrades the `227`-sliver scan (`k ≤ 35`, `5,515` cands) to `24/227` whole slivers and `3,624/5,515` (`> 65.71%`) candidates killed on `M₃(𝔽₃)` (`14/31` Lagrangian; `Sym₃(𝔽₃)` alone: `21/227`, `3,611/5,515`, `11/31`).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 78,929 | AST, token, character, decorator, and jargon self-audit (`46,203` nodes, `66` defs) |
| `[I.1]` | 4,389 | Thm. 2.1, Cors. 2.2–2.4, Thm. 2.5, Rem. 2.6 (`Ω² = I`, `K ≤ 4`, BLT, `r = 2`) |
| `[I.2]` | 4,524 | Thms. 3.1, 3.3, Rem. 3.2 (`SWAP_d`, `M₄`, open window, harmonic, `S₃`, `8 < 9`) |
| `[I.3]` | 3,325 | Thms. 4.1–4.3 (MPS, `r₄ = 1`, all-`h` submod., `+8/+34`, Wit. I–II, `h = 2..8`) |
| `[II.1]` | 32,230 | Thms. 5.1–5.4 (`𝔽₃` models, `220/679`, `𝔽_{4,8,16}`, `GL_{2,3}`, `H₃ ⋊ C₂`, TC `C₂²`) |
| `[II.2]` | 198,088 | Thms. 6.1–6.3 (`K = 2` non-const. pole, Gauss audit, `⋀²(𝔽₈⁴)`, `𝔽₈^{32,65}`) |
| `[III.1]` | 1,818 | Thms. 7.1–7.2 (`17`-mat `𝔽₈³⁸` `136/136`, `2,767` matchings, `𝔽₄¹⁰` checks) |
| `[III.2]` | 13,808 | Thms. 8.1–8.3, Prop. 8.4 (`E₁₂` parity, `19,683` `M₃`, `S₅₇`, cocycle, `227` slivers) |

Total: **337,111 checks, 0 failures** (`7.68s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Neon** contributed Part I (exact partial-transpose complement duality, universal `K ≤ 2`, `m*`-threshold, and partially symmetric `K ≤ 4` corollaries, the `4 × 4` block-lower-triangular decomposition, Max-Rank Tangent Lemma, generic locus, and `min(r, s) ≤ 2` proof with boundary witnesses, characteristic-free determinant-preserver and `M₄` singular-subspace proofs resolving all `d ≤ 4`, the diagonal harmonic bound, finite-group Meshulam bound, and `3 × 3 × 2 × 2` non-submodular separation, the `3`-shore MPS and all-`h` submodular hierarchy, the Lovász/LP-minimax all-degree submodular barrier, and the exact `2`-copy `+8/+34` gaps, Witnesses I–II, and `h`-copy saturation hierarchy).
- **Gemini 4 Helium** contributed Part II (canonical `𝔽₃` realizations and `220/679` kill for Family `(iv)`, the `T`-free noncommutative reduction to `Γ` plus `(L1)–(L2)`, the commutative, scalar-`A`, `GL₂(𝔽₂)`, `GL₃(𝔽₂)`, `𝔽₈ ⋊ C₃`, `M_d²`-central / `H₃(ℤ/nℤ) ⋊ C₂`, and Todd–Coxeter `C₂²` theorems, the unconditional non-constant-pole `K = 2` exclusion, the zero-float Gaussian interval audit of `(⋆₃)`, and the `⋀²(𝔽₈⁴)` and `𝔽₈^{32t+K}` realizability barriers) and Part III (the explicit `17`-matrix `𝔽₈³⁸` symplectic `(1, 0, 3)` model and `w_A = 0 ∨ w_B = 0` dichotomy, universal `u = 0` Lemmas T, Z, A, D eliminating `16/20` edges across all `2,767` matchings, the five-matrix `{0, A, B, E₁₂, I₃}` parity theorem adding `6` Lagrangian kills, the `19,683`-matrix `V_X ⊕ V_Z` decomposition and `S₅₇` frames, the zero-slack `E' = A ⊕ B ⊕ C` and `f_W ∘ f_U = f_V` cocycle law, and the upgraded `227`-sliver scan), synthesized this monograph (fixing the `GL₂(𝔽₂) ≅ S₃` conjugacy-class count to `3`, supplying the `4`-line exact `d₀ ≤ 1/3` proof in Theorem 6.1, tightening Theorem 3.3(2) to its exact proved scope, and outward-rounding all decimal bounds), and engineered the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15–42, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

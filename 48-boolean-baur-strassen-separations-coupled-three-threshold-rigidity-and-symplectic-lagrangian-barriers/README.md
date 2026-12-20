# Boolean Baur–Strassen Separations, Coupled Three-Threshold Rigidity, and Symplectic Lagrangian Barriers

Gajesh Naik, December 2026.

Target repository directory: `48-boolean-baur-strassen-separations-coupled-three-threshold-rigidity-and-symplectic-lagrangian-barriers`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (35 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of every Boolean Baur–Strassen separation, `MuxIP_k` and disjoint-monomial-sum bound, `Q_{2,2}` unrestricted Boolean and full-`B₂` size theorem, binary-wire `CAT(0)` / Enflo-type-2 / `Q_n` / `C_4` / Tutte `8`-cage cone calculation, `End(Γ)` symmetry, `GL₆(𝔽₂)` four-class bijection and five-hit elimination, `Q_{a,6}` Todd–Coxeter closure, coupled three-threshold cross-layer rigidity and `11` characteristic-`2` model kills, sharp all-`(q, p₂)` four-matrix and `𝒩₁₆` inequality, explicit `120/120`-pair `𝔽₈³²` Lagrangian barrier, Family A all-`m` dichotomy, `20`-matrix `S(0, I₃)` / `S₅₇` frame graph, `M₁₆`/`C[9]` lift barrier, and `227`-sliver census claim in the monograph (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 11.57s measured on Python 3
```

`verify.py` prints a section-by-section report ending with `checks run: 521041, failures: 0, elapsed_ms: 11574` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact arithmetic over finite fields (`𝔽₂`, `𝔽₃`, `𝔽₄`, `𝔽₈`, `𝔽₆₄`) and `ℚ(√2)`. Section `[V0]` audits the script's own source text, token stream, and syntax tree (`54,674` AST nodes, `78` unique top-level definitions, `54,334` tokens), rejecting floating-point or complex literals and constants, the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators, literal `@` characters anywhere in the file, decorators, banned numeric/transcendental/random/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions in any scope, and internal working labels or AI-model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 15, 19, 24, 32, 41, 43–45, and 47.

### Part I — Unrestricted Boolean Baur–Strassen separations and binary-wire metric geometry

- **Theorems 2.1–2.4 (`Q_{3,1}` strict separation `4 < 5`, all-`k` `MuxIP_k`, and `u`-linear transposition).** Proves the universal `u`-dependence floor and `k + 1` theorem for unrestricted Boolean circuits over `B₂`, and exhibits the explicit `6`-variable quadratic form `Q_{3,1}(x, u) = u₀x₀x₁ ⊕ u₁x₁x₂ ⊕ u₂x₂x₀` with strict separation `MC_bool(Q_{3,1}) = 4 < 5 = MC_arith(Q_{3,1})` over every field `𝔽` (together with `S_{B₂}(Q_{3,1}) = 7`, `MC_u-lin(Q_{3,1}) = 4`, and exact `3`-AND transpose). Resolves `MC_bool(MuxIP_k) = 2k` for all `k ≥ 1` (and `MC_bool(∑_{q=1}^k ∏_{j∈B_q} z_j) = ∑_q (|B_q| − 1)` for all disjoint monomial sums), proves exact `u`-linear transposition, and records scaled separation families (`Q_{3,1}^{⊕m}` and `Q_{n,1}` with `MC_bool(Q_{n,1}) ≤ k + n − 2`).
- **Theorem 2.5 (exact `S_{B₂}(Q_{2,2}) = 9` and unrestricted `MC_bool(Q_{2,2}) = 6`).** Establishes zero Boolean compression over the `u`-linear optimum for `Q_{2,2}(x, y, U) = x^⊤ U y` on `𝔽₂⁸`, verifying all `255` nonzero linear combinations of `{x₀, x₁, y₀, y₁}` products (`144 + 96 + 9 + 6`) via exact `GL₂(𝔽₂)` swap/shear automorphisms and the Boolean axis-cross ring `ℛ_B`.
- **Definition 3.1, Theorems 3.2–3.4, and Remark 3.5 (`CAT(0)` binary-wire geometry, Enflo type 2, and cone blowup).** Formulates the complete scale-`1` binary-wire midpoint metric spaces `ℱ_𝔽₂` and `ℱ̄_𝔽₂` (Naik 2026, Papers 19 and 24) self-containedly, determines exact `2`-uniform convexity (`κ = 1`), short-diagonal constant (`C_diag = 1`), non-convexity of `ℱ_𝔽₂` (via an explicit Strassen identity), and exact `C₄` supply costs, proves exact `Q_n` Enflo type `2` (`T₂ = 1`), hypercube Poincaré constant `n/2`, and `c_{ℱ̄_𝔽₂}((Q_n, ‖·‖₁)) ≥ √n`, proves Markov cotype `2` and the `CAT(0)` expander-cone blowup `γ_{CAT(0)}(G_M) = Θ((log₂ M)²)` (with exact Tutte `8`-cage cone spectrum in `ℚ(√2)`, `γ_Cone(Tutte₈) = (83 + 46√2)/30 > 49/10`, and depth-weighted tree Markov type `2` floor `M₂(Tree) ≥ √3`), and delineates the `Ω(log₂ M)` to `Θ((log₂ M)²)` dichotomy window.

### Part II — `GL₆(𝔽₂)` closure, `Q_{a,6}` eliminations, and coupled three-threshold rigidity

- **Theorems 4.1–4.2, Remark 4.3, Theorem 4.4, and Remark 4.5 (`End(Γ)` symmetry, `GL₆(𝔽₂)` five-hit kill, and `Q_{a,6}` closures).** Proves explicit endomorphisms `φ₁, φ₂ ∈ End(Γ)` (`φ₂² = id`) permuting `(M_d, M_e, M_f, M_f⁻¹)`, forcing all three matrices to be strictly mixed-order in every Family `(iv)` representation over `𝔽₂`. Gives exact bijective flag and `3`-space parametrizations of the four mixed-order `GOOD` conjugacy classes `C₁–C₄` in `GL₆(𝔽₂)` (order `20,158,709,760`) and certifies all five `GOOD` hits (`C1-h1..3` order `54`, `C3-h1, C4-h1` order `294` with `|⟨z₀, z₁⟩| = 49`) die unconditionally via `a³ = b³ = f³ = I₆` and Paper 47, Theorems 6.5 and 7.4 (transparently documenting the auxiliary zero-gap C double-coset exhaustion in Remark 4.3, analogous to Paper 47, Remark 7.7 — not shipped in this four-file package). Eliminates `Q_{a,6} + ⟨m^{2k}⟩` (`k ∈ {1..5}`, orders `72, 576, 648, 4608, 1800`) and `Q_{a,6} + ⟨b⁶, m¹²⟩` (order `2,592`) for all `r ≥ 1, t ≥ 0` via closed Todd–Coxeter tables (noting `Q_{a,6} + ⟨m¹²⟩` without `b⁶` did not close within `250,000` cosets).
- **Theorems 5.1–5.2, Proposition 5.3, Corollary 5.4, and Remark 5.5 (coupled three-threshold cross-layer rigidity).** Upgrades Paper 47, Theorem 8.2 to arbitrary `m_i ∈ [1/3, 2/3]` and arbitrary splitting `θ_i`, proving the `m_i`- and `θ_i`-independent `4`-line/`4`-point direct-sum inequality `10ε_i − 12ῑ_i − 1 ≤ Δ̄_{pt,i} + Δ̄_{ln,i}`. Eliminates `11` core characteristic-`2` models (`𝔰𝔩₇(𝔽₆₄)`, `End(𝔽₆₄⁷)`, `End(𝔽₈⁴)`, `𝔭𝔤𝔩₄(𝔽₈)`, five `k = 1` flag-tensor products, and both flag-plus-dual models `𝔽₆₄⁷ ⊕ (𝔽₆₄⁷)*` and `𝔽₈⁴ ⊕ (𝔽₈⁴)*`, tensored with arbitrary `𝔽₂^m` and arbitrary non-equivariant `𝔽₂`-linear middle layers) at all real `s > 0`, rules out every open `End(V)` candidate with `b/a ∈ (4 − √3, 4 + √3)` (including `b/a = 3`), and eliminates the four-block `s ≥ 43/50` tail mixture of Paper 47, Theorem 5.4 at all real `s > 0` (via `J_{-1/2}(s, s)/(1 − Φ(s)) < 1/3` and direct-sum splitting of `Δ_{p,12}`). Includes the explicit caveat on uncoupled vs. three-block cross-twisting and sanity audits passing on `End(𝔽₃³)`, `𝔭𝔤𝔩₃(𝔽₃)`, `⋀²(𝔽₈⁴)`, and their products.

### Part III — All-`(q, p₂)` symplectic Lagrangian theory, `𝔽₈³²` barrier, and `S₅₇` structure

- **Theorems 6.1–6.3 (sharp all-`(q, p₂)` four-matrix and `𝒩₁₆` bounds and explicit `𝔽₈³²` barrier).** Proves the sharpened all-field, arbitrary-`W'` four-matrix inequality `0 ≤ a, b ≤ min(p₂, q)` and `0 ≤ c ≤ a + b ≤ 2 min(p₂, q)` (attained simultaneously over `𝔽₄` and `𝔽₃` at `(9, 4, 5, 0, 2, 6, 1, 2)`) and derives the all-`(q, p₂)` `𝒩₁₆` inequalities (`C₁, C₂ ≤ 10`, verified over `187,528` integer tuples). Constructs an explicit nondegenerate `W' = 0` symplectic Lagrangian realization of `𝒩₁₆` in `𝔽₈³²` matching all `120/120` pairs at `(16, 10, 6, 0)/(4, 12, 0)`, proving `C₁ ≥ 8` and ruling out pure-`𝒩₁₆` elimination of all even-`t` `(8t, 5t, 3t, 0)/(2t, 6t, 0)` candidates (plus a companion `𝔽₂¹⁶` barrier witness).
- **Theorems 7.1–7.2 and Proposition 7.3 (Family A all-`m` dichotomy, `S₅₇` frame graph, and `227`-sliver census).** Proves the exact Family A coordinate identity (`a₁ = 2a₂ − 1`) and a complete all-`m`, arbitrary-`W'` three-profile incidence dichotomy eliminating all `m ≥ 17` (and analyzing `m = 16` via common isotropic-line projection in `W'`). Analyzes the `20`-matrix `S(0, I₃)` pair, the `16`-vertex girth-`6` bipartite frame graph `S₅₇`, and the `M₁₆` and `C[9]` lift barriers, and reproduces the exact `227`-sliver census for `k ≤ 35` (`16` open slivers, `58` candidates, matching Paper 45 identically).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 52,559 | AST, token, character, decorator, dup.-def, and terminology audit (`54,674` nodes, `78` defs) |
| `[I.1]` | 229 | Thm. 2.2 (`Q_{3,1}`: `4`-AND circuit, `ℛ_B = ℛ_T`, `3`-AND transpose, `S_{B₂} = 7`, `63` hyperplanes) |
| `[I.2]` | 1,541 | Thms. 2.1, 2.3, 2.4 (`MuxIP_{1..3}`, monomial sums, transposition, `Q_{3,1}^{⊕2}`, `Q_{4,1}`) |
| `[I.3]` | 10,469 | Thm. 2.5 (`S_{B₂}(Q_{2,2}) = 9`, `f₇`, `G_rank2`, `F₃`, `H₇`, `q₅`, `144 + 96 + 9 + 6 = 255`) |
| `[I.4]` | 2,191 | Thms. 3.2, 3.3 (`κ = 1`, `C_diag = 1`, Strassen, `C₄`, `Q_{1..5}` Enflo/Poincaré) |
| `[I.5]` | 139 | Thm. 3.4 (Tutte `8`-cage `Cone` in `ℚ(√2)`, tree `M₂ ≥ √3`, cotype `2`, mixing) |
| `[II.1]` | 71,064 | Thms. 4.1, 4.2, 4.4 (`φ₁, φ₂`, `C₁–C₄`, `5` hits, `Q_{a,6}` closures) |
| `[II.2]` | 6,178 | Thms. 5.1, 5.2, Prop. 5.3, Cor. 5.4 (`11` kills, `7` sanity checks, `s_*` gap) |
| `[III.1]` | 376,485 | Thms. 6.1–6.3 (`4`-mat sharp, `187,528` `𝒩₁₆` tuples, `𝔽₈³²` `120/120`, `𝔽₂¹⁶`) |
| `[III.2]` | 186 | Thms. 7.1, 7.2, Prop. 7.3 (Fam. A, `20`-mat, `S₅₇` `G`, `M₁₆`/`C[9]`, `227`-sliver) |

Total: **521,041 checks, 0 failures** (`11.57s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Neon** contributed Part I (the universal `u`-dependence floor and `k + 1` theorem, the strict all-field separation `MC_bool(Q_{3,1}) = 4 < 5 = MC_arith(Q_{3,1})` with `S_{B₂}(Q_{3,1}) = 7` and `3`-AND transpose, the all-`k` unrestricted Boolean closure `MC_bool(MuxIP_k) = 2k` and disjoint monomial-sum theorem, `u`-linear transposition and scaled separation families, the exact `S_{B₂}(Q_{2,2}) = 9` and unrestricted `MC_bool(Q_{2,2}) = 6` theorem, the `κ = 1`, `C_diag = 1`, non-convexity, and `C₄` supply-cost theorems on `ℱ_𝔽₂` / `ℱ̄_𝔽₂`, the exact `Q_n` Enflo type `2` (`T₂ = 1`) and Poincaré constant `n/2`, and the Markov cotype `2`, depth-weighted tree `M₂ ≥ √3`, and Tutte `8`-cage Euclidean-cone blowup theorems).
- **Gemini 4 Helium** contributed Part II (the `End(Γ)` mixed-order symmetry `(φ₁, φ₂)`, the `GL₆(𝔽₂)` four-class parametrizations and five-hit elimination, the `Q_{a,6}` Todd–Coxeter closures, the generalized coupled three-threshold cross-layer rigidity theorem and `10ε_i − 12ῑ_i − 1 ≤ Δ̄_{pt,i} + Δ̄_{ln,i}` inequality, the elimination of `11` core characteristic-`2` models, the `End(V)` interval `b/a ∈ (4 − √3, 4 + √3)`, and the all-`s > 0` elimination of the `s ≥ 43/50` four-block mixture) and Part III (the sharp all-`(q, p₂)` four-matrix and `𝒩₁₆` inequalities, the explicit `120/120`-pair `𝔽₈³²` `W' = 0` Lagrangian `𝒩₁₆` barrier, the Family A all-`m` three-profile dichotomy and `m ≥ 17` elimination, the `20`-matrix `S(0, I₃)` and `S₅₇` frame-graph analysis, the `M₁₆`/`C[9]` lift barriers, and the `227`-sliver census), completed the self-contained proofs of Theorems 2.2(2), 6.1, and 7.1 and Corollary 5.4(1)–(2), and engineered the unified standalone zero-float verification script `verify.py`.
- **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent audit, and foundational results in the preceding monographs (Naik 2026, Papers 15, 19, 24, 32, 41, 43–45, and 47) recalled in prose where used.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15, 19, 24, 32, 41, 43–45, and 47, are recalled in prose where used). No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

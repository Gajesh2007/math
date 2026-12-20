# Noncommutative Projective-Plane Group Anatomy, Master Kernel-Cancellation Ceilings, and Geodesic Non-Fano Sliver Closures

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (28 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of every group-theoretic, Todd–Coxeter, Fox-derivative, finite-field, rational Gaussian interval-enclosure, tensor-power, block-circulant, cone/Farkas-dual, branch-and-bound, projective-geometry, matrix-enumeration, symplectic, and 227-sliver claim in the monograph (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 4.59s measured on Python 3
```

`verify.py` prints a section-by-section report ending with `checks run: 349764, failures: 0` and `ALL CHECKS PASSED (4585 ms)`, and exits with status `0`.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact arithmetic over finite fields (`𝔽₂`, `𝔽₃`, `𝔽₄`, `𝔽₇`, `𝔽₈`, `𝔽₁₆`). Section `[0]` audits the script's own source text, token stream, and syntax tree (`50,023` AST nodes, `102` unique top-level definitions, `28,676` operator and numeric tokens), rejecting floating-point or complex literals and constants, slash, power, and matrix-multiplication operators, literal at-sign characters anywhere in the file, decorators, banned numeric/transcendental/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions, and internal working labels or AI-model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 15–43 (see also Paper 44).

### Part I — noncommutative projective-plane group anatomy and three-threshold bulk structure

- **Theorem 2.1 and Proposition 2.2 (anatomy of `Γ` and `G₅` witness).** Computes `Γ^{ab} ≅ C₂³`, index-`2` normal subgroup `Γ₀ = ⟨a, b⟩` with Reidemeister–Schreier relators of lengths `14, 22, 16`, `Γ₀^{ab} ≅ ℤ²` (`m` acting as `-I`), shifted Fox–Alexander ideal `(s − t, s³ − 1) ⊂ ℤ[s^{±1}, t^{±1}]`, index-`3` subgroup `K` with `K^{ab} ≅ ℤ⁴`, infinite metabelian-by-finite quotient `G_∞ = ℤ² ⋊ ((ℤ/3ℤ)² ⋊ C₂)` (associativity verified on all `18³ = 5,832` coset triples), finite quotients `G_k` of order `18k²` (`k = 1..5` via Todd–Coxeter), order-`576` central `C₂`-extension `Γ/⟨a³ = b³ = m⁸ = 1⟩`, `S₄` (`396` homomorphisms with `a ≠ 1`, `24` generating with `ord(a, b, m, z) = (3, 3, 4, 2)`), and `2O ≤ SL₂(𝔽₇)` (order `48`). Constructs an induced representation `G₅ → GL₆(𝔽₁₆) ≤ GL₂₄(𝔽₂)` (`ord(m) = 10`, non-central `z`, full-rank `GOOD` `6/6`) failing `(L1)–(L2)` at rank `60/61`, disproving any empirical `ord(m) = 2^k` pattern.
- **Lemma 2.3 and Theorems 2.4–2.5 (Riccati/linear laws, zero-exception all-`r` `z`-central and `G_∞` kills).** Derives `(R1)–(R4)` and `(L5)–(L6)` from the eight auxiliary line equations in characteristic `2` without commutativity. Exhibits `H₃(ℤ/3ℤ) × D₅ → GL₆(𝔽₁₆)` satisfying `Γ`, `GOOD` (`6/6`), `z = ζI₆`, `rk(A_f³ + I₆) = 6`, and consistent `(L1)–(L2)` (`72/72`), proving `A_f³ = I` in Paper 43, Theorem 5.4(2) is sharp for `(L1)–(L2)` alone; adjoining `(L5)` yields a `6`-line `P`-free factorization `D = z²A_e⁻¹(A_e + zI)A_f⁻¹W = 0` eliminating every `z`-central realization for all `r ≥ 1`, all `t ≥ 0`, all eigenvalues, and all Jordan block sizes (failing on `H₃(ℤ/3ℤ) × D₅` at `72/73` and `H₃(ℤ/3ℤ) × C₂` at `18/19`). An exact `6`-term identity in `𝔽₂[G_∞]` kills all representations of `G_∞` (hence every `G_k`, `k ≥ 1`) unconditionally for all `r ≥ 1`.
- **Lemma 3.1, Theorem 3.2, and Propositions 3.3–3.4 (`(⋆₃)` identity, continuous `s ≥ 6/5` barrier, tight facet, and `(2, 5)` exclusion).** Proves `J_{-1/2}(s, 0) = (1/2)J_{+1/2}(s, s)` for all `s ∈ ℝ` and the `6`-block `3`-frame decomposition. Verifies `End(𝔽₈⁴)`, `𝔭𝔤𝔩₄(𝔽₈)`, `𝔽₈⁴ ⊕ (𝔽₈⁴)*`, and `⋀²(𝔽₈⁴)` across all `325` pairs on the `C₁₃`-circulant `PG(2, 3) → 𝔽₈⁴` realization, and combines exact 3-zone composite-trapezoid rational interval enclosures with a continuous single-crossing proof to slash the `S = {−s, +s}` barrier from `s ≥ 2` down to all real `s ≥ 6/5 = 1.20`. Audits the open tight facet `3ι − 3μ ≤ ε` across Filters 1–4 and exact tensor-power DPs, exhaustively excludes `2 × 2` block-circulant `(2, 5)`-representations of `PG(2, 3)` over `𝔽₄⁷` (`42` planes) and `𝔽₁₆⁷` (`1,638` planes), and confirms true-sign `F_*` stays strictly positive.

### Part II — master kernel-cancellation ceilings and independent `M₃/M₁ < 3` bounds on full `M₃(𝔽₃)` at `b = 0`

- **Lemma 4.1 and Theorem 4.2 (Master `7`-subspace inequality and five-tier hierarchy).** Proves a universal characteristic-`2` `7`-subspace inequality with exact `k_{ij}`-cancellation and `N_α + N_l` kernel-sum bound (checked on `500` deterministic `𝔽₂¹²` trials). Combining exact translation identities `e₁₂ = fl₁`, `f₁ ≤ 2 fl₁` with equilateral-triangle duality `r = r̃`, `L₁₂ = L_flip*` (`200` trials) boosts the unique ray LHS from `17` to `r = 29` (`+70.6%`) and yields tiers `(M3-0)` `12δ ≥ r` through zero-`δ` `(M3-4)` `9 fl₁ + 3 L_flip ≥ r`.
- **Theorems 5.1–5.3 (ray corridor, global `σ_P` ceilings, and two independent `M₃/M₁ < 3` pillars).** Tightens the unique `a = 11u, t = 0` ray corridor to `9u ≤ σ_P ≤ (271/27)u` (`(13/27)u ≤ δ ≤ u`, closing `30%` of the gap above `9u`), and proves global all-`t ≥ 0` ceilings `σ_P + (18851/2232)t ≤ (5807/558)u` (zero `ℒ₈`), `σ_P + (2075/283)t ≤ (2924/283)u` (simple linear), and `σ_P + (14675/1762)t ≤ (9068/881)u` (full `ℒ₈`, exact zero slack on all `10` classes). Independently of Paper 32, `(M3-4)` alone proves `589a + 12492t ≤ 19220u` (`a ≤ (620/19)u`, `M₃/M₁ ≤ 911/310 < 3`), and a `26`-object signed `PG(2, 3)` matrix design (`k = 5` minimum flipped points over all `8,192` line-sign choices) plus Paper 15, Theorems A and C gives `126385 σ_P ≤ 60657a + 2891694u` (`a ≤ (4239591/78052)u`, `M₃/M₁ ≤ 12562669/4239591 < 3`, and `σ_P < 0.48a` on pure `x₃`).
- **Theorem 6.1 (barriers, `ℛ_{37/52} ⊂ 𝔽₁₆³`, and zero-flip `AG(3, 3)` frontier).** Proves exact constant-`13/52` zero-sum parity over all `2¹³` sign assignments (`≥ 3` flips on `F₇⁻`), exact branch-and-bound max `37/52` for line-closed `F₇⁻`-free subsets attained by the explicit `𝔽₁₆³` multiplicative `3`-net `ℛ_{37/52}` (`0/234` bad bases; all `81` `𝔽₄³` Hesse-triangle configs have `6/234` bad bases), and an exhaustive zero-flip `AG(3, 3)` cap of `≤ 6/12` collinear lines in `H₂` over all `74,256` ordered pairs in `ℙ²(𝔽₁₆)`.

### Part III — whole-sliver closure of `k = 13, (8, 5, 0)`, geodesic `𝒩₁₆`, and `S₅₇` rigidity

- **Lemma 7.1, Theorems 7.2–7.3, and Corollary 7.4 (all-`p₂ ≥ 0` symplectic laws and geodesic `𝒩₁₆`).** Self-contained `20`-incidence char-`2` bound yields `9a₂ − 4a₁ ≤ 20(a₂ − ⌈(s + a₂)/2⌉)` for all `p₁ = 0, p₂ ≥ 0` (`9` new `k ≤ 35` kills, `903` with `p₂ ≥ 1` in `k ≤ 100`), closing `k = 13, (8, 5, 0)` on `M₃(𝔽₃)`. Over any field of any characteristic, four matrices `{0, P, L, I₃}` with `p₁ = q = 0` force `a = b = c = 0` and `a₁` even (`10` new odd-`a₁` kills in `k ≤ 35`, `7,144` in `k ≤ 100`); pairing with an explicit `16`-matrix asymmetric non-Fano copy `𝒩₁₆ ⊂ ℐ₁ ∪ ℐ₂ ∪ {0, I₃}` (impossible inside `Sym₃(𝔽₃) ∩ S(0, M₃)`) forces `6a₁ ≤ 11a₂` in characteristic `2` (`5` new even-`a₁, p₂ = 2` kills in `k ≤ 35`, `4,243` in `k ≤ 100`).
- **Theorem 8.1 (independent `PG(2, 3)` char-`2` Fano proof).** Rules out `p₁ = 0, p₂ = 1, k = 3a₂ + 1, a₁ = r₂ = 2a₂, r₁ = a₂ + 1` for all `a₂ ≥ 2` (`32` cases in `k ≤ 100`) on `ℐ₁ ∪ ℐ₂ ∪ {0, I₃}` via global line `L₀` and canonical `q`-spaces `R̄(u)`.
- **Theorem 9.1 and Proposition 9.2 (`S₅₇` `(1, 16, 16, 24)` / `C₆` law and `227`-sliver census).** Classifies `S₅₇` via `P = (1 + u'ᵀv')⁻¹(1, u')(1, v')ᵀ`, `24` frames of profile `(2, 2, 2)` and degree type `(1, 3, 3)`, intersections `{0: 228, 1: 48}`, `72/132` orthogonal pairs, regular `(4, 7)` graph on `12` partners of `E₁₁`, alternating `C₆` rank-`1` partner graphs on all `16` degree-`3` vertices, and an explicit `𝔽₂⁴⁰` single-vertex `U_i` witness at `m = 2`. Upgrades the `227`-sliver census (`k ≤ 35`, `5,515` candidates) to `Sym₃(𝔽₃)`: `21/227` whole, `3,630/5,515` (`65.82%`), `11/31` Lagrangian; `M₃(𝔽₃)`: `25/227` whole, `3,648/5,515` (`66.15%`, `+24`), `15/31` Lagrangian (`58` open candidates, down from `82`, with `7` single-survivor pure `p₁ = p₂ = 0` slivers).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 66,172 | AST, token, character, decorator, duplicate-def, and jargon self-audit |
| `[I.1]` | 7,007 | Thm. 2.1, Prop. 2.2 (`Γ`, Alexander, `K^{ab}`, `G_∞`, `G_k`, `576`, `S₄`, `2O`, `G₅`) |
| `[I.2]` | 684 | Lem. 2.3, Thms. 2.4–2.5 (`(R1)–(R4)`, `(L5)–(L6)`, `H₃ × D₅`, `D`, `6`-term `S`) |
| `[I.3]` | 258,064 | Lem. 3.1, Thm. 3.2, Props. 3.3–3.4 (`(⋆₃)`, `s ≥ 6/5`, `325 × 4`, facet, `(2, 5)`) |
| `[II.1]` | 7,734 | Lem. 4.1, Thm. 4.2 (`10`-class cone, `500` `𝔽₂` trials, `e₁₂ = fl₁`, ray `29`) |
| `[II.2]` | 304 | Thms. 5.1–5.3 (ray `271/27`, `5807/558`, `2924/283`, `9068/881`, `911/310`, `26`-obj.) |
| `[II.3]` | 8,413 | Thm. 6.1 (`13/52`, B&B `37/52`, `ℛ_{37/52}`, `𝔽₄³`, zero-flip `6/12`, chains, soundness) |
| `[III.1]` | 255 | Lem. 7.1, Thms. 7.2–7.3, Cor. 7.4 (`903`, `7,144`, `𝒩₁₆`, `4,243` hits) |
| `[III.2]` | 419 | Thm. 8.1 (`117 + 117` idems, `234` frames, `13,689` pairs, Subclaims A–B, `32` hits) |
| `[III.3]` | 712 | Thm. 9.1, Prop. 9.2 (`S₅₇`, `C₆`, `𝔽₂⁴⁰`, `227` slivers, `11,497` union) |

Total: **349,764 checks, 0 failures** (`4.59s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Helium** contributed Part I (exact group anatomy of `Γ`, `Γ₀`, Fox–Alexander ideal `(s − t, s³ − 1)`, `K^{ab} ≅ ℤ⁴`, `G_∞`, `G_k`, order-`576` extension, `S₄`, and `2O ≤ SL₂(𝔽₇)`, the `G₅` non-`2`-power witness, `(R1)–(R4)` and `(L5)–(L6)`, the `H₃(ℤ/3ℤ) × D₅` sharpness witness and zero-exception all-`r` `z`-central kill, the unconditional `6`-term all-`r` `G_∞` kill, the exact `(⋆₃)` identity `J_{-1/2}(s, 0) = (1/2)J_{+1/2}(s, s)`, the four `𝔽₈`-subspace models pushing the `S = {−s, +s}` barrier to `s ≥ 6/5`, the `3ι − 3μ ≤ ε` audit, and the exhaustive `(2, 5)` block-circulant exclusion) and Part III (universal `p₁ = 0`, arbitrary `p₂ ≥ 0` inequality closing `k = 13, (8, 5, 0)`, all-characteristic `4`-matrix `c = 0` theorem, explicit geodesic asymmetric non-Fano copy `𝒩₁₆` giving `6a₁ ≤ 11a₂`, independent `PG(2, 3)` char-`2` Fano proof, `S₅₇` `(1, 16, 16, 24)` and alternating `C₆` classification with `𝔽₂⁴⁰` witness, and upgraded `227`-sliver census), synthesized this monograph (supplying the continuous single-crossing proof of Theorem 3.2(3) for all real `s ≥ 6/5` and exact second-derivative diagonal quadrature bounds), and engineered the unified standalone zero-float verification script `verify.py`.
- **Gemini 4 Neon** contributed Part II (universal characteristic-`2` `7`-subspace inequality with exact `k_{ij}`-cancellation and `N_α + N_l` kernel-sum bound, translation and equilateral-triangle duality identities raising the ray LHS from `17` to `29` and establishing `9 fl₁ + 3 L_flip ≥ r`, sharpened ray corridor `[9u, (271/27)u]` and global all-`t ≥ 0` ceilings `(5807/558)u`, `(2924/283)u`, and zero-slack `(9068/881)u`, two independent `M₃/M₁ < 3` pillars via zero-`δ` `(M3-4)` and the `26`-object signed `PG(2, 3)` design plus Paper 15 transfer, constant-`13/52` parity theorem, exact branch-and-bound `37/52` maximum and `ℛ_{37/52} ⊂ 𝔽₁₆³` realization, `𝔽₄³` `6/234` audit, and exhaustive `74,256`-pair zero-flip `AG(3, 3)` obstruction over `ℙ²(𝔽₁₆)`), as well as earlier `10`-class cone and triad-defect foundations cited in prose.
- **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent audit, and foundational results in the preceding monographs (Naik 2026, Papers 15–43) recalled in prose where used.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15–44, are recalled in prose where used). No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

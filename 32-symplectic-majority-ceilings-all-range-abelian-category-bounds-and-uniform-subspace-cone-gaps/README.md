# Symplectic Spin Majority Ceilings, All-Range Abelian-Category Matrix Bounds, and Uniform Twenty-Three-Label Subspace-Cone Gaps

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (39 pages) |
| `verify.py` | exact verification of every finite computation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (39 pages)
python3 -B -W error verify.py                       # about 2.4 seconds (2.38s measured)
```

`verify.py` prints a section-by-section report. It ends with `checks run: 15679, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is float-free (`2,674` lines). It uses only `int`, `bool`, `fractions.Fraction`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₈, 𝔽₉, 𝔽₁₆, and 𝔽₂₇). All non-commutative symplectic eliminations, Gram nullspaces, odd-majority Walsh–Fourier transforms, Machin/Taylor/artanh rational interval enclosures, `Sym₃(𝔽₃)` matrix exhaustions, `𝔽₂⁶` subspace enumerations, `close_atoms` word closures, rational dual certificates, `𝔽₂` subspace tests, finite-field code lifts, and Garcia–Stichtenoth tower checks use integer and rational arithmetic exclusively.

Section `[0]` audits the script's own source text and syntax tree (`37,430` AST nodes, `79` unique top-level names). It rejects:
- floating-point and complex literals;
- the `/`, `//`, `**`, and `@` operators;
- the names and attributes `float`, `complex`, `round`, `pow`, `eval`, `exec`, `compile`, `__import__`, and `divmod`;
- imports outside `ast`, `sys`, `fractions` (`Fraction`), `itertools` (`combinations`, `permutations`, `product`), and `collections` (`Counter`, `defaultdict`, `deque`);
- the slash, double-star, and backslash characters anywhere in the source;
- duplicate top-level definitions.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed; every circuit-level and homogeneous-admissibility consequence is stated with its exact directional hypotheses, keeping `𝒦_sub(𝔽₂)` strictly separate from `ℓ₁` and the arbitrary-level weighted-flag closure `ℱ_𝔽₂`. Parts I–III extend the binary tensor-wire, CAT(0) metric-geometric, ternary matrix, and characteristic-2 flag program of Naik (2026), Papers 16–31.

### Part I — symplectic spin majority ceilings on `Sym₃(𝔽₃)` and full `M₃(𝔽₃)`

- **Lemma 2.1, Base Lemma 2.2, and Theorems 2.3–2.4 (characteristic-2 symplectic obstructions and uniform gap).** Verifies the 15-matrix non-Fano design in `Sym₃(𝔽₃)` (20 incidences, 29 non-incidences, 19 Hamming-rank 3-cubes, `U + Z + T = V + Y + T = −h`, self-duality) and proves the self-contained abelian-category non-Fano pairing inequality `9n_p − 4n_l ≤ 20F₀ + 5e₀`. On the quotient symplectic space `W₀ = V₀⊥ / V₀`, non-commutative `GL_n(K)` elimination forces the strict bound `3(a₁ − r₁) ≤ k − 1` for every characteristic-2 field `K` and every totally isotropic `k`-space model with `a₃ = 0, r₃ = k` (no equivariance assumed). Dropping `a₃ = 0, r₃ = k` yields the uniform quantitative gap `ρ₁ = (a₁ − r₁)/k ≤ 1/3 − 1/48378 + (10751/16126)(k − r₃)/k` for all defects `e = k − r₃ ≥ 0` (`C_n = 765`, `C_{s,d} = 5375`, `C_{k,d} = 16126`).
- **Lemmas 3.1–3.2, Theorems 3.3–3.4, and Proposition 3.5 (odd-majority ceilings, Borell bound, and `M₁,sym`).** Establishes the closed-form Walsh–Fourier weights `W_{2j+1}(2n+1) = ((2n+1)/(2j+1)) B_{2j} B_{2n} B_{2n−2j}`, `r₁ = 0` monotonicity and pair cancellation, `p₁ ≥ 1` telescoping and Abel partial-sum monotonicity (noting `p₁ = 0` fails at `k = 5, s = 1, r = 2` since `3/8 < 55/128 < 7/16`), and block-rank elimination of Family A Branches 1 and 3 for all `m ≥ 1` and Branch 2 for all `m ≥ 3`, proving `M₃/M₁ < π/arccos(1/3) ∈ (2.5521496560, 2.5521496561)` for all odd-majority cuts outside the two residual finite-`k` tuples `k = 5, 11` (recording the explicit `𝔽₄⁵` diagnostic `dim(ker ψ) = 5` collapsing to `W' = 0` on all 29 non-incidences). In the `k → ∞` closed-cone Gaussian limit at `b = 0`, odd-majority cuts satisfy `M₃/M₁ ≤ 2.5521345042` (gap `> 1.515 × 10⁻⁵`), and at `M₃ = 1` general measurable Boolean cuts satisfy `M₃/M₁ ≤ 2.5521042011` (gap `> 4.545 × 10⁻⁵`) by Borell's theorem (1985). An explicit `Sym₃(𝔽₃)` incidence model (`k = 13`, rank histogram `{0: 1, 1: 26, 2: 234, 3: 468}`) achieves `maj₁₃ = 131072/55589` (uniquely optimal among all 64 symmetric odd cuts with `b ≥ 0`), mode dictator `(9/13, 10/13, 11/13)` (`b = 8/13`), and range-13 count score `(5/13, 8/13, 1)` (`b = 0`).
- **Theorem 4.1 (unrestricted range-1 `b = 0` cube-design bound).** Applying the 15-matrix `Sym₃(𝔽₃)` design to unrestricted range-1 placements on full `M₃(𝔽₃)` at `b = 0` in any `𝔽₂`-linear abelian category forces `h₀ ≤ 9t₀` for all `d₀ ≥ 0`, hence `x ≤ min(d₀ + 11t₀, 20t₀)` and `M₃/M₁ ≤ (d₀ + 31t₀)/(d₀ + 11t₀) ≤ 31/11` (eliminating `(1, 0, 1)`, crossing below `π/arccos(1/3)` for `d₀ ≥ 1.886t₀`, and hitting `2` at `d₀ = 9t₀`).

### Part II — all-range `𝔽₂`-linear abelian-category bounds on full `M₃(𝔽₃)`

- **Theorem 5.1 and Proposition 5.2 (range-1 three-term `W`-relation and constructive barriers).** Distinguishes arbitrary `𝔽₂`-linear abelian categories (no vector selection; all ranges `m ≥ 1`) from concrete finite-dimensional `𝔽₂`-vector space flags (where Paper 30 proved `H₂ ≤ (166/13)f + Cb` at `m = 2`). At `m = 1`, proves `a + 10t + 2θ ≤ 11u + Cb` (conditional threshold `t > 0.6534222476 u`, with `t ≥ (2/3)u ⇒ M₃/M₁ ≤ 33/13 < π/arccos(1/3)`). Verifies the unique `(3, 1, 0)` non-Fano realization `M₆ ⊕ L₁ ⊂ 𝔽₂⁷` (`M₃/M₁ = 7/3`, `θ = 2`), exhaustive proof over all `1,395` 3-spaces of `𝔽₂⁶` that `M₆` admits zero `PG(2,3)` point or line extensions, a 13D 4-step nilpotent Jordan block attaining `θ = 0`, and 12 idempotent 4-cycle obstructions forcing `(I + K₀' G₂)² = 0`.
- **Theorem 6.1, Proposition 6.2, and Theorem 6.3 (range-2 eight-triangle theorem and categorical records).** Proves the 16-matrix 8-triangle shared-complement parity theorem (`Δ = Π_{(P₁, Y₆)} + Π_{(P₁, Y₇)} = ∑ O_e`, sharp 3D witness for factor 2) and verifies a 45-frame `𝔽₄` circuit system for `|x| = 1` (`close_atoms` reaching rank `270`). Exact 9-orbit rational dual certificates prove `H₂ ≤ (15923/372)f + Cb`, `H₃ ≤ (1197/32)f + Cb`, `M₃ ≤ (1197/8)f + Cb` (`M₃/M₁ ≤ 3591/1205` at `b = 0`), and `X₂ ≤ (962/31)f + Cb`.
- **Theorem 7.1 (all-range three-circuit `𝔽₈` companion automorphism).** Three explicit even binary frame circuits of sizes `(38, 38, 26)` (`a = 48` internal, `b_ext = 13` external, `γ = 35/2`) paired with `𝔽₈ = 𝔽₂[T]/(T³ + T + 1)` companion matrices prove `H₂ ≤ k_m f + C_m b`, `H₃ ≤ 86f + C_m' b`, and `M₃ ≤ 65m² f + C_m'' b` for every fixed `m ≥ 1`, with `k₃ = 7421/120`, `k₄ = 936911/14808`, `k₅ = 769/12`, `k₆ = k₇ = 519/8` (width 7 alone `257/4`), and `k_m = 65` for all `m ≥ 8`.

### Part III — uniform twenty-three-label subspace-cone gaps and sparse matrix pinches

- **Theorem 8.1 (uniform 23-label `𝒦_sub(𝔽₂)` separation).** Eight six-pair frames from the 34-label ternary affine incidence table (16 variable pairs, 23 labels, connected, `𝔽₂`-rank 8, XOR sum `{(0, 2), (3, 2)}`) force squared distortion `≥ 1 + 1/700,000` for `R²` across the entire closed cone `𝒦_sub(𝔽₂)` (arbitrary dimension and atom count), via denominator clearing to `K = 2`, a 6-line pairwise splitting bound, the 3-line Projection Gain Lemma, and endomorphism rank cancellation `∑ T_f = π_a + π_b`. Contrasted with an exact distortion-1 `K = 4` embedding in `𝔽₃⁶`.
- **Theorems 8.2–8.3 (exact `ℓ₂² / ℓ₁` certificates and arbitrary-`K` limit).** One balanced vector `b ∈ ℤ³⁴` proves negative-type distortion `≥ 1032/845` for `R²`, `≥ 1.0360` for `R`, and `≥ 1.2092` for `D_arccos` (plus `+2` hypermetric on 7 labels, `37/32` on 11 labels, and `F_f + (14/5)Q_f ≥ 0` over all `4,096` cuts). Establishes the exact limit equivalence reducing `K → ∞` weighted flags to bivariate Gaussian cuts `J_ρ(s, t)` (`ρ ∈ {−1, −1/5, 1/5}`), alongside max nontrivial incidence biclique `9 < 15`, `396` exact `(7, 7)` non-Fano subconfigurations, and an explicit `(2, 3, 5, ≥ 1)` `𝔽₂⁵` non-Fano realization showing `ℋ₃` is not refuted by this table alone.
- **Proposition 9.1 and Theorems 9.2–9.3 (small-extension codes, exact GS genus, and polylogarithmic pinch).** Verifies 13 explicit `𝔽₉` (`e = 2`) and `𝔽₂₇` (`e = 3`) symmetric-square matrix configurations (`RS(9,4)`, `RS(10,4)`, `RS(10,5)`, `Herm(27, D=8..12)`, `GS₂(18, D=7,8)`, `RS(28,11..13)`). Proves the exact Garcia–Stichtenoth genus formula `g_l = (q^⌈l/2⌉ − 1)(q^⌊l/2⌋ − 1) < qA` for all `q = 3ʳ` (`r ≥ 1, e = 2r`) with tunable `ρ` and shortening (`t₀ = 1`, `η ≥ 1 − 2ρ`; all large `s`, `η ≥ (1 − 2ρ)/q`). Sharpens the transport-cube lemma (`γ = 1/3` net giving `3.128`, residual singular values `1/(16l)`, pure `[t(1−t)]^{−3/2}` density, cutting the constant product by `3.26 × 10¹⁵×`), lowering the upper constant from `Õ(a⁻⁵ ε⁻¹¹)` to `O(a⁻⁵ (log(1/ε))⁵)` on `t₀ = 1` (`3.70 × 10⁴³×` reduction at `q = 729`) and `Õ(a⁻⁵ ε⁻⁵)` for all large `s` (`2.90 × 10²²×` at `q = 81`). No constant crossing is claimed (`C_upper / c_lower ≳ 10¹⁷`).
- **Proposition 9.4 (two-midpoint and multi-seed scaling).** Shows generalized two-midpoint seeds scale norms by `1/t ≥ 1`, Euclidean `k`-way averages tie `R√(4π ln N)`, and `k`-subspace splittings give selector ratio `(2k − 1)/k ≥ 1`.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 15,500 | AST and raw-text exact-rational self-audit (`37,430` nodes, `79` names) |
| `[I.1]` | 11 | Lem. 2.1 (`15`-matrix `Sym₃(𝔽₃)` design, `20/29` pairs, `19` `3`-cubes, self-duality) |
| `[I.2]` | 16 | Thms. 2.3–2.4 (`GL_n(K)` `n=1..4`, `8n×8n` Gram, `47`/`8` checks, `C_n=765`, `c=1/48378`) |
| `[I.3]` | 23 | Thms. 3.3–3.4, Prop. 3.5 (Fourier, Abel, Fam. A, `𝔽₄⁵`, Borell, `maj₁₃`) |
| `[I.4]` | 4 | Thm. 4.1 (`16`-atom table, symbolic `h₀ ≤ 9t₀`, `1.886` crossover) |
| `[II.1]` | 10 | Thm. 5.1, Prop. 5.2 (`91` pairs, `33/13`, `M₆ ⊕ L₁`, `1,395` `3`-spaces, `13`D, `12` `4`-cyc.) |
| `[II.2]` | 43 | Thm. 6.1, Prop. 6.2, Thm. 6.3 (`8`-tri., `24` equiv., `S₄₅`, `9`-orbit duals) |
| `[II.3]` | 16 | Thm. 7.1 (`7` `𝔽₈` matrices, `(38,38,26)` circuits, `20`-frame id., widths `q=1..8`) |
| `[III.1]` | 8 | Thm. 8.1 (`140×124`, `23`-label `8`-frame cert., `500` `𝔽₂⁵`/`300` `𝔽₂⁴` tests, `1+1/700,000`) |
| `[III.2]` | 11 | Thms. 8.2–8.3 (`b ∈ ℤ³⁴`, `7`/`11`-label, `4,096` cuts, `396` NF, `𝔽₂⁵` `(2,3,5,≥1)`) |
| `[III.3]` | 22 | Prop. 9.1, Thm. 9.2 (`13` `𝔽₉`/`𝔽₂₇` codes, GS genus `q=3¹..3⁶`, shortening) |
| `[III.4]` | 15 | Thm. 9.3, Prop. 9.4 (sharpened cube lemma, `C_upper` table, `2`-midpoint/`k`-split) |

Total: **15,679 checks, 0 failures** (`2.38s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **GPT-6.3-Astra**, **Gemini 4 Helium**, **Gemini 4 Neon**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed discoveries, proofs, reductions, and exact finite verification checks across the fifteen-matrix `Sym₃(𝔽₃)` non-Fano symplectic obstruction and non-commutative `GL_n(K)` elimination, the uniform quantitative gap `1/48378` and `10751/16126`, closed-form odd-majority Walsh–Fourier weights and Abel partial-sum monotonicity, Family A Branch 1, 2, 3 eliminations and the `m = 1` `𝔽₄⁵` diagnostic, closed-cone Gaussian and Borell measurable-cut ceilings, the explicit `M₁,sym` model (`maj₁₃ = 131072/55589`), the unrestricted abelian-category cube-design bound `h₀ ≤ 9t₀`, the range-1 three-term `W`-relation `a + 10t + 2θ ≤ 11u + Cb` and its constructive barriers (`M₆ ⊕ L₁`, `1,395`-subspace non-extendability, `13`D Jordan tightness, and `12` four-cycle obstructions), the range-2 sixteen-matrix eight-triangle shared-complement parity theorem, the `45`-frame `𝔽₄` circuit system and improved range-2 categorical bounds (`15923/372`, `1197/32`, `1197/8`, `962/31`), the all-range three-circuit `𝔽₈` companion automorphism (`65f`, `86f`, `65m² f` and widths `q = 1, …, 8`), the uniform `23`-label `8`-frame `𝒦_sub(𝔽₂)` gap (`1 + 1/700,000`), exact `ℓ₂²/ℓ₁` certificates and the arbitrary-`K` bivariate Gaussian cut equivalence, the `13` explicit `𝔽₉` and `𝔽₂₇` configurations, the exact Garcia–Stichtenoth genus formula with shortening to `t₀ = 1`, the sharpened transport-cube lemma and polylogarithmic constant pinch, and the two-midpoint and `k`-splitting scaling analysis of Parts I–III, building on earlier frameworks recalled from Naik (2026), Papers 16–31.
- **Gemini 4 Helium** synthesized this monograph and assembled the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 16–31, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed. The author takes full responsibility for the content.

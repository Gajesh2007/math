# Six-Site CAT(0) Subspace Cones, Root-Entropy Plücker Laws, Non-Fano Symplectic Bounds, and Octagon Chord Obstructions

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (32 pages) |
| `verify.py` | exact verification of every finite computation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (32 pages)
python3 -B -W error verify.py                       # about 8.6 seconds
```

`verify.py` prints a section-by-section report. It ends with `checks run: 576026, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is float-free (`3,031` lines). It uses only `int`, `bool`, `fractions.Fraction`, and exact integer implementations of finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₈, 𝔽₁₆) and ℚ(√2). All algebraic optima, rational Farkas and LP dual certificates, finite-field constructions, radical enclosures, and finite circuit exhaustions are checked with exact integer and rational arithmetic.

Section `[0]` audits the script's own source text and syntax tree (`43,627` AST nodes, `67` unique top-level names). It rejects:
- floating-point and complex literals;
- the `/`, `//`, `**`, and `@` operators;
- the names and attributes `float`, `complex`, `round`, `pow`, `eval`, `exec`, `compile`, and `__import__`;
- imports outside `ast`, `sys`, `fractions` (`Fraction`), `itertools` (`combinations`, `permutations`, `product`), and `collections` (`Counter`, `defaultdict`, `deque`);
- the slash, double-star, and backslash characters anywhere in the source;
- duplicate top-level definitions.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed. Parts I–IV establish unconditional metric-geometric, characteristic-two rank, entropy-theoretic, and circuit-structural theorems building on Naik (2026), Papers 15–26.

### Part I — five-, six-, and eight-site CAT(0), subspace, and nonlinear wire separations

- **Theorems 2.1–2.2 (five-site nonlinear separation and tip-rank floor).** On five sites, `Adm_aff(5) = MET₅` (`25` extreme rays realized over 𝔽₄² ⊗ 𝔽₄²), while explicit single-term nonlinear binary contractions on K₂,₃ achieve `150 < 152` (m = 19) and `258 < 264` (m = 33, `43` per spoke), proving `ℋ_𝔽₂ ⊊ Adm_aff(5)`. A two-branch neighboring-subspace tip-rank theorem proves `R ≥ a² + ⌊(a−1)/2⌋` (`16,779,263` and `16,788,217` at m = 13, `67` at m = 4), alongside the singular-tip defect bound.
- **Theorems 3.1–3.4 (complete six-site CAT(0) = subspace cone classification).** On six labels, every CAT(0) metric lies in the equal-dimension subspace distance cone over 𝔽₂ and every field (`1,016` extreme rays in `10` orbits, `150` facets in `2` orbits: `60` triangles and `90` permutations of `(H): 2XY + AB + CD ≤ XC + XD + YA + YB + AC + AD + BC + BD`). Sharp K₃,₃−e distortions are `9/8` (polymatroid), `5/4` (subspace), and `√((51−12√6)/9)` (CAT(0)). Also proved: `Adm_aff(6) = Adm_lin(6) = MET₆`, impossibility of unit-width triangular matrix flow for `(H)` over every field, and nonlinear `1`-term separation `171 > 170` with `m < w(m) ≤ m + O(√m)` versus `w_aff(m) = 5m/4 + O(1)` on K₃,₃−e.
- **Theorems 4.1–4.3 (eight-site `Star₄ ×₂ Star₄` rigidity and `ℋ_𝔽₂ ⊊ ℋ_𝔽₂^{env}`).** On all finite lists in `Star₄ ×₂ Star₄`, the functionals `H(d_*)`, `H(T₈)`, and `H` are equivalent. Sharp centered book obstructions `C ≥ 3R + 3B` (`1116 < 1179`) and `5C ≥ 12R + 13B` (`4380 < 4476`), uncentered Cauchy-density separation, six-site folded marginal tensor gain `M ∈ [0, 48]`, reduction of `K_{n,n} → K_n ⊔ K_n` to eight-site `a(K₄ ⊔ K₄) ← bK₄,₄` (`8b² < 9a²`), and sharp local-cut replacement-tree bound `(log₂ K)/m ≥ n/(2n−3)` are proved. A 9-bit `2`-term Plücker construction on the 4-cycle ℓ₁ square (`36 > 32 + 3 = 35`, and rescaled `18 > 17`) strictly separates `ℋ_𝔽₂` from the common-envelope cone `ℋ_𝔽₂^{env}`.

### Part II — universal Plücker-8 law, Shannon/Ingleton midpoint dichotomy, and non-CI coset separations

- **Theorems 5.1–5.2 (universal Plücker-8 law and no-go bounds).** Every root-pseudometric `d = √h` for any pseudometric `h` on any number of sites (including non-CAT(0) K₃,₃−e) satisfies the 8-term `2`-wire Plücker inequality for all `t, u ≥ 0` and `−S ≤ δ ≤ S` (`7` polynomial identities and `1,800`-configuration verification), together with `v ≤ 5` Euclideanity, tree Schoenberg bounds, and a `36`-site CI defect audit.
- **Theorems 6.1–6.3 (`SHANNON₆ + INGLETON + ZY98` dichotomy and 8-edge CI).** Exact rational Farkas certificates on all `20` symmetric `SHANNON₆` orbits force `2√u_z + √u_m ≥ √w_z`. An explicit asymmetric point (`u_z = 1/6, u_w = 1/3, u_m = 0, w_z = 1`) passes all `101` Shannon, `2,880` Ingleton, `1,260` Zhang–Yeung 1998, and `210` cut-cone dual rays while violating the CAT(0) midpoint (`8 < 9`). Exact `8`-edge conditional independence forces `I(w;z) ≥ I(a;b)` and kills that point.
- **Theorems 7.1–7.2 (12-coset harmonic-box separation and recoding loss).** An explicit 12-coset (and 20-coset) equal-entropy construction separates the entire harmonic box `[h, 2he/(h+e)]` from the closed sum of squared CI, squared Hilbert, and arbitrary-field `≤ 2`-score flag tables (while `3`-score 𝔽₂ flags attain the lower endpoint), certified by a `45`-ray ternary dual. Simultaneous deterministic pairwise CI recoding on the nine-coset law discards `> 88` bits per copy.

### Part III — full-M₃(𝔽₃) non-Fano symplectic bounds, middle levels, and G₆₄ chord obstructions

- **Theorems 8.1–8.2 and Proposition 8.3 (ternary-line lemma, generalized non-Fano bound, and spin models).** On `15` non-Fano symmetric matrices, `9a₁ + 4r₂ ≤ 4k + 20r₁ + 5(k − r₃)` (no equivariance required); at `r₁ = a₃ = 0, r₃ = k`, `13a₁ ≤ 4k` caps odd-`k` majority (`3 ≤ k ≤ 151`) at `262,144/104,171` and Gaussian limit `π/arccos(4/13) < π/arccos(1/3)`. Explicit `GL₃(𝔽₃)²`-equivariant Clifford spin models `M1` (`k = 26, M₃/M₁ = 13/5`), `M_line` (`13/6, r₁ = 0`), and `M1_sym` (`maj₁₃, 131,072/55,589`, all `b = 0`) are constructed. On `20` symmetric matrices in `Sym₃(𝔽₃)`, every radial `b = 0` binary `1`-cut obeys `M₃/M₁ ≤ 205/69 < 3`. Also proved: the universal ternary-line lemma `c_i ≤ x/2` and failure of classical `L₂` negative type for `d² = 2 rk` on `M₂(𝔽₃)`, `H₈₁`, and `M₃(𝔽₃)`.
- **Theorems 9.1–9.3 (dimension-free middle-levels comparison and 𝔽₃⁵ escape).** A projected selector proves `ρ_k > 1/514` for all `k ≥ 3` under ternary `√rk` admissibility, with asymptotic sandwich `g(12/5) ≤ liminf ρ_k ≤ limsup ρ_k ≤ g(37/20)` via `c − i(p) ≤ (11/20)b`, and zero-supply CAT(0) asymptotic `Z_k = λ(1 − 12/(5√d)) + O(√log d / d)`. On 𝔽₃⁵, `ℒ₂ ∪ ℒ₃` escapes `2E_C ≤ 3E_B + E_A` (`2√5 > 3 + √2`).
- **Theorems 10.1–10.4 (`G₆₄` octagon non-rigidity, chords, nonaffinity, and sparse walks).** A `9`D simplex of binary weighted-flag octagon-equality tables on `G₆₄` contrasts with tree-product strictness (`2^{-4500}` gap). Leg-ownership nested-cut bounds prove `B₃ ≥ 368m − 12`, `B₄ > 360m − 36`, and `≥ 5` supply profiles. Four-group partial-transpose rank bounds (`rk A ≤ k rk A^Γ`) and the local nonaffine criterion `3(d − t) ≥ g` are verified alongside the sparse rank-`1` ternary walk and Mersenne-prime (`p = 2^{127} − 1`) moment-column walk bounds.

### Part IV — sliding permutation masks, shared-wire min-entropy, and hybrid gate counts

- **Theorems 11.1–11.3 (disclosure certificates, global sliding masks, and bounded raw support).** Multi-scale conditional disclosure certificate lower bounds are established alongside an 8-lane full global sliding quadratic mask `G_π = P_π F P_π^{-1}` crossing arbitrary word permutations in `O(N)` gates, and a bounded-raw-support entropy-deficit hybrid gate bound `∑_g P_g ≥ D(n − (r/δ_r) h)`.
- **Theorems 12.1–12.4 (word-hiding, cacti, corners, shared-node min-entropy, and exact 9-gate minimum).** Proved: survival of the word-hiding edge-entropy functional `B(G, T)` under sparse gatewise compilers, trivalent cactus routing bound `2^{p(G)}`, a self-contained three-execution Fourier corners bound, the shared-node min-entropy tree-splicing inequality `S ≥ R(M − 𝔼_π h_π − SR2^R/D)` with bypass-peeling obstruction, two-copy graph-cover lifts, and the exact `9`-gate full-B₂ minimum for `6`-input total permutation equality (`PermEq₂`).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 59,331 | AST and raw-text zero-float self-audit (`43,627` nodes, `67` names) |
| `[I.1]` | 8,623 | Thms. 2.1–2.2 (`MET₅`, `150 < 152`, `258 < 264`, tip rank, defect) |
| `[I.2-I.3]` | 381,402 | Thms. 3.1–3.4 (`1,016` rays, `150` facets, `9/8`, `5/4`, `186,368` 𝔽₁₆, `171 > 170`) |
| `[I.4]` | 9,347 | Thms. 4.1–4.3 (book obs., `M`, `K_{n,n}`, `n/(2n−3)`, `36 > 35`) |
| `[II.1-II.2]` | 1,895 | Thms. 5.1–5.2 (`7` Plücker ids, `1,800` K₃,₃−e, trees, `36`-site) |
| `[II.3]` | 4,730 | Thms. 6.1–6.3 (`3` Farkas certs, `101/2880/1260/210`, `z_e`) |
| `[II.4-II.5]` | 2,614 | Thms. 7.1–7.2 (`45`-ray ternary cert, `2^{-20}/2^{-44}`, `> 88`-bit) |
| `[III.1-III.2]` | 147 | Thms. 8.1–8.2, Prop. 8.3 (`M₃(𝔽₃)` spin, `205/69`, `L₂`) |
| `[III.3]` | 341 | Thms. 9.1–9.3 (`ρ_k > 1/514`, `11/20` shift, 𝔽₃⁵ escape) |
| `[III.4]` | 463 | Thm. 10.1 (`9`D flag simplex, `3`-step excess, `2^{-4500}`, `300:1 / 600:1:1`) |
| `[III.5]` | 26,211 | Thms. 10.2–10.3 (`9` packings, `9 × 20`, `24,576` wtd., `g = 5, 158, 14..18`) |
| `[III.6]` | 30 | Thm. 10.4 (`k = 25` Chernoff tails, Lucas–Lehmer `M₁₂₇`, torus bound) |
| `[IV.1-IV.2]` | 69,801 | Thms. 11.1–12.2 (`φ²⁰⁰`, involution cut `1 → 3`, `4`-word mask) |
| `[IV.3]` | 11,091 | Thms. 12.3–12.4 (corners, hub `88/78`, `5,635` swaps, `9`-gate min) |

Total: **576,026 checks, 0 failures** (`8.603s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models.
- **GPT-6.3-Astra** discovered, proved, and verified the five-site nonlinear versus affine separation, neighboring-subspace tip-rank floor, singular-tip defect bound, complete six-site CAT(0) = subspace cone classification, sharp K₃,₃−e distortions, affine equivalence `Adm_aff(6) = MET₆`, `171 > 170` and `O(√m)` nonlinear width bounds, eight-site `Star₄ ×₂ Star₄` book obstructions and folded gain `M`, `K_{n,n}` reduction, sharp `n/(2n−3)` replacement-tree bound, and `4`-cycle ℓ₁ Plücker separation of Part I; the twelve-coset harmonic-box separation and `> 88`-bit recoding loss of Section 7; the middle-levels dimension-free selector, `11/20` shift, 𝔽₃⁵ escape, octagon non-rigidity, tree-product `2^{-4500}` gap, leg-ownership chord bounds, four-group nonaffine criterion, and sparse matrix walks of Sections 9–10; and the disclosure, global sliding mask, bounded-raw-support, word-hiding, cactus, three-execution corners, shared-node min-entropy, and exact `9`-gate minimum theorems of Part IV.
- **Gemini 4 Helium** discovered, proved, and verified the universal Plücker-8 Theorem (all seven polynomial identities and `1,800`-configuration check), low-variable and gadget no-go bounds, symmetric vs. asymmetric `SHANNON₆ + INGLETON + ZY98` midpoint dichotomy, exact `8`-edge-CI monotonicity theorem, and `36`-site CI defect audit of Part II, as well as the ternary-line lemma, generalized non-Fano symplectic theorem, `GL₃(𝔽₃)²`-equivariant Clifford spin models (`M1`, `M_line`, `M1_sym`), `20`-matrix projection bound, and `L₂` negative-type analysis of Section 8; synthesized this monograph; and assembled the unified zero-float verification script `verify.py`.
- **Gemini 4 Neon**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed upstream characteristic-two rank, `H₈₁` symplectic spin, `PG(2,3)`, `P₂₆` metric-facet, and masked-routing frameworks recalled from Naik (2026), Papers 15–26.

Only classical published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15–26, are recalled cleanly where used). No unconditional superlinear full-B₂ circuit lower bound is claimed. The author takes full responsibility for the content.

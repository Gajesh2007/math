# Quintic Autotopism Rigidity of Multi-Lookup Circuits, Seven-Site Enlargement Impossibility, and Diffuse Binary Flag Mass Bounds

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (44 pages) |
| `verify.py` | exact verification of every finite computation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (44 pages)
python3 -B -W error verify.py                       # about 13.8 seconds (13.77s measured)
```

`verify.py` prints a section-by-section report. It ends with `checks run: 13665, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is float-free (`2,782` lines). It uses only `int`, `bool`, `fractions.Fraction`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₈, 𝔽₁₆, and 𝔽₆₄). All irreducibility and cyclotomic checks, autotopism exhaustions, Montgomery batch-inversion involutions, `𝔽₂` submatrix rank averages, exact-minimum circuit BFS/DFS searches, `7,289`-profile `K_{4,3}` exhaustions, multi-rank pivot tuple enumerations, Reed–Muller `𝔽₂` ranks, bent Walsh–Hadamard spectra, `243 × 243` incidence ranks, `𝔽₂¹²` `K_{9,9}` flag distances, Clifford anticommutator tests, rational Hermite–Mehler interval enclosures, `CAT(0)` midpoint checks, and `200`-tuple `𝔽₂³` equal-grid stress tests use integer and rational arithmetic exclusively.

Section `[0]` audits the script's own source text and syntax tree (`32,453` AST nodes, `71` unique top-level names). It rejects:
- floating-point and complex literals;
- the `/`, `//`, `**`, and `@` operators;
- the names and attributes `float`, `complex`, `round`, `pow`, `eval`, `exec`, `compile`, `__import__`, and `divmod`;
- imports outside `ast`, `sys`, `fractions` (`Fraction`), `itertools` (`combinations`, `permutations`, `product`), and `collections` (`Counter`, `defaultdict`, `deque`);
- the slash, double-star, and backslash characters anywhere in the source;
- duplicate top-level definitions.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed; every circuit-level, tensor-contraction, and flag-metric consequence is stated with its exact hypotheses and surviving open boundary. Parts I–III extend the multi-lookup circuit, binary tensor-wire, CAT(0) metric-geometric, and characteristic-2 weighted-flag program of Naik (2026), Papers 18–32.

### Part I — autotopism rigidity of multi-lookup circuits and canonical exact-minimum normalization

- **Lemma 2.1 and Propositions 2.2–2.3 (cyclotomic fields, `P`-eligibility, and `AndXorLookupEq`).** Proves uniform irreducibility of `P_k(S) = S^{2·3^k} + S^{3^k} + 1` over `𝔽₂` and bijectivity of `x ↦ x⁵` on `𝔽_{2^{w_k}}` (`w_k = 2·3^k ∈ (d/6, d/2]`), uniform `P`-eligibility with `N_{d+1} ≤ 4 N_d` and `O(N log N)` Batcher+Schönhage upper bounds, and shows bitwise `AndXorLookupEq` retains an `O(N)`-gate unread-dependent global XOR involution plus all `w!` lane permutations.
- **Theorems 2.4–2.7 (`FieldMulLookupEq`).** Determines the exact autotopism group of `(𝔽_{2^w}, ·)` of order `(2^w − 1)² φ(2^w − 1) < 2^{3w}` (strictly larger than scaled Frobenius for `w ≥ 3`; verified exhaustively as `18` on `𝔽₄` and `294` on `𝔽₈`). Constructs an explicit `O(N log log N log log log N)`-gate Montgomery batch-inversion involution spreading generic `1`-packet (including unread) changes across `Ω(N)` claim bits, proves a sharp `t = 3` impossibility for control-independent joint recoding, and classifies all single-control separate-bank recodings on `2`-regular cycles `C_D` (`D ≥ 8`).
- **Theorems 2.8–2.12 (`FieldMulAddLookupEq`, `RigidFmaLookupEq`, and `QuinticRigidLookupEq`).** Proves `FieldMulAddLookupEq` has Galois-affine autotopism order `w·2^w(2^w − 1)²` and full-width `w = 2d` one-way rigidity (`t = 4` impossible); shows `RigidFmaLookupEq` collapses to `{id}` yet retains a `2D`-bit linear-slot escape; and proves via an `AGL₁(𝔽_{2^{w_k}})`-normalizer theorem that `QuinticRigidLookupEq`, `P(x, z) = (x + γ)z + (x + 1)⁵` (`k ≥ 1`), has `2`-bank autotopism order `w_k` (zero free scalings/shifts) and `1`-bank order `1` (`{id}`), eliminating even `t = 1` control-independent joint recoding (and removing the linear slot).
- **Lemma 3.1, Lemmas 3.2–3.3, and Theorems 3.4–3.5 (submatrix rank, severed-forest decoding, and cut stability).** Proves `𝔼_z[2^{nullity(M(z)_{S,U})}] = 1 + (2^u − 1)2^{−s}` and `𝔼_z[rk_{𝔽₂}(M(z)_{S,U})] ≥ s − 1 + 2^{−s} ≥ s/2`, transferring both severed-forest unique decoding (global and local forms) and full-rate (`γ = w`) product-array cut-information stability and packet shell sums to `FieldMulLookupEq` and `2`-bank `QuinticRigidLookupEq`.
- **Theorems 4.1–4.4 (canonical exact-minimum normalization and private claim-tree barrier).** Proves the Zero-Shared-Guard Theorem for all Boolean functions with `≥ 2` essential inputs, constructs a canonical hoisted, XOR-reassociated exact minimum `C**` partitioning claims into `Y = P ⊔ Q` at distance `≤ 1`, proves the exact pin-count bound `S_min ≥ M_other + n − 1 + |Q|` and two-polarity single-wire sensitivity (realizing `P`, `Q₀`, and `Q₁` at exact minimum `S_min = 5` on the half-adder graph), and proves via private claim-tree size `s̄` that unmasked `Q = ∅` sorting-network circuits still yield `h̄ = Ω(n)` (or `Ω(n log log d / log d)`).

### Part II — seven-site enlargement impossibility and coupled three-column `27/40` bounds

- **Lemmas 5.1–5.6, Theorem 5.7, and Corollary 5.8 (complete all-field exclusion on `K_{4,3}`).** Rules out the sole surviving seven-site two-term left-`5` (`80 × 64`) clique enlargement on edge `12` over *every* field `𝔽` (hence every enlargement `(q_e) ≥ (4,…,4)` with `max_e q_e ≥ 5`). Introduces rank-`≤ 3` probe spaces `W^{(3)}(M)`, gives a self-contained characteristic-free diagonal-weight proof of Gerstenhaber's nilpotent dimension bound implying `codim W^{(3)}(M) = 0` for all `e ≤ 8` (sharp at `e = 9`), tightens the rectangular `4 × 16` determinant bound to `D₄(e) = 3e − 12` (`7 ≤ e ≤ 18`), proves rank-`12` direct and determinant-enhanced vanishing, establishes signed base-`5` opposite-weight single-pivot completion, and certifies exclusion via both a `3`-pattern analytic proof (worst ratio `12/16 = 3/4`) and exhaustive checks over all `7,289` feasible profiles (`0` surviving; worst ratios `48/80` combined, `72/80` without determinants, `70/80` without Gerstenhaber, `56/80` with `D₄ + ⌊e/3⌋`).
- **Lemma 6.1 and Theorems 6.2–6.3 (wide-column `X` and two-column `27/40` bounds).** Proves wide-column `X` simultaneous-cut bounds (`≤ 27` on lines, `≤ 10` generic, `≤ 90` on `2`-planes via `9 ∤ 64`), sharpened saturation `dim D_{i,X} ≤ 1`, operator-Schmidt bounds `q_i^X ≥ 3`, `q_i^X q_j^X ≥ 32`, `∏ q_i^X ≥ 1296`, dual-thin `T_{YZ}` bounds `[5, 22, 41]`, mixed `T_{XZ}/T_{XY}` bounds `[1, 5, 11, 22, 31, 41, 52]` with rank-`1` pure-tensor rigidity, and thin-column `4`-space / generic `(3, 4)`-space bounds `(278, 83, 168)`.
- **Lemmas 7.1–7.2 and Theorems 7.3–7.6 (multi-rank pivots, Reed–Muller exclusions, and nonlinear tests).** Proves a four-line linear-pencil rank-`≤ 4` existence lemma, coupled multi-rank pivot caps (`3,565` thin tuples: `1541, 2565, 3092`; `65,139` wide tuples: `2049, 3073, 4097`), excludes `3` of `4` deterministic Boolean rows of *arbitrary* algebraic degree, forces universal basis-invariant sparsity `∑ ‖M_i A_i‖₀ ≥ 5,100`, rules out `RM(r, 10)` for all `r ≤ 5` (rank distances `≥ 507, 483, 402, 262, 66`), bounds arbitrary diagonal phase twists by rank distance `≥ 101`, classifies affine coset families (`m = 7` empty, `9` types at `m = 6`, explicit `6`-bit witness), and tests four explicit `2`-to-`1` Boolean maps (`kerdock = (32, 64)`, `quad = (10, 38)`, `cubic = (22, 72)`, `balanced = (2, 19)`).

### Part III — exact `488`-label Gram spectra, diffuse mass floors, and `O(H⁻⁵)` equal-grid bounds

- **Theorems 8.1–8.2 (Gram spectra, `ℱ_{𝔽₃,6}`, `K_{9,9}`, and `ℱ_{𝔽₂,4}`).** Determines the exact `243 × 243` incidence ranks (`𝔽₂`: `(163, 162)`; `𝔽₃`: `(21, 21)`), exact Gram spectra `G₄₈₆` (`tr = 566`) and `G₄₈₈` (`tr = 138,675/244`, `163/488` negative eigenvalues), and an exact `ℱ_{𝔽₃,6}` embedding of all `488` labels (`ρ = 1 − (3/5)R²`). Identifies optimal incidence bicliques (`K_{3,3}` in `P₁₅ × H₁₅`, `K_{8,3}` in `P₁₇ × H₁₇`), exhibits an `18`-label `K_{9,9}` certifying negative-type (`ℓ₂²/ℓ₁`) distortion `≥ 4/3` (`R²`), `≥ 4√6/9 ∈ (1.0886, 1.0887)` (`R`), and `≥ 8α/(9(1−α)) ∈ (1.150, 1.151)` (`D_arccos`), and simultaneously embeds `K_{9,9}` with exact distortion `1` in `ℱ_{𝔽₂,4}` inside `𝔽₄³ ⊕ 𝔽₄³ ≅ 𝔽₂¹²` (`153/153` pairs).
- **Theorems 8.3–8.4 and Proposition 8.5 (Plücker bounds, Clifford realization, and Hermite–Mehler slices).** Proves `binom(k, a) ≥ rk_{𝔽₂}(M_non)`, forcing `k ≥ 6` on `P₁₅ × H₁₅` and `k ≥ 10` on all `486` labels; constructs a Clifford mixture realizing all `(P_p, R_h)` blocks on `486` labels as `k → ∞`; certifies rational Hermite–Mehler asymmetric `J_ρ(u, s)` slice brackets (`lb/dim R ≥ 0.9025` at `(s, u) = (2, −2)`); and verifies the `140`-frame `124`-pair structure (`rk_{𝔽₂} = 123`, `rk_{𝔽₃} = 109`, XOR histogram `{4: 192, 6: 1148, 8: 8390}`).
- **Theorems 9.1–9.2 (CAT(0) transfers and diffuse mass floors).** Transfers `488`-label `ℱ_{𝔽₂}` realizability to `PG(5, 3)` frame additivity and `e_*(M₃(𝔽₃)) = 0` via midpoint and `1/5`-contraction identities. Directly on `34` labels, establishes `K`-free pure-point exclusion with `s_* ≥ 1/(63 D²)` and `s_max ≥ s_avg ≥ 1/(126 D²)` (`> 3.23×` sharper than `1/(408 D²)`).
- **Theorem 10.1 (`K`-free equal-grid `O(H⁻⁵)` obstruction).** Eliminates all `K` and dimension dependence on integer grids `{0, …, H}` (`H ≥ 1`), proving squared distortion `≥ 1 + 1/(90,000,000 H⁵)` via exact-sum clamping, pair-sum deficit cancellation, a `22`-term nonnegative deficit identity, cut-sum quotients `W''_f, W^{2h}`, and binary carry invariance under `j ↦ j + m/2` (`C_t = 13,378,260`, `rhs_coeff/2 = 89,196,830 < 90,000,000`). Improves the `2·10⁹ H⁴(H+2)⁸` baseline by `145,800×` (`H = 1`), `728,177×` (`H = 2`), `9,331,200×` (`H = 4`), `277,777,777×` (`H = 8`), `15,305,500,800×` (`H = 16`), `2.60 × 10¹⁵×` (`H = 100`), and `2.26 × 10²²×` (`H = 1000`).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 13,568 | AST and raw-text exact-rational self-audit (`32,453` nodes, `71` names) |
| `[I.1]` | 6 | Lem. 2.1, Props. 2.2–2.3 (LTE, irred. `k = 0..2`, `d = 12..500`, `AndXor`) |
| `[I.2]` | 11 | Thms. 2.4–2.10 (`𝔽₄/𝔽₈`, batch-inv., `C₈`, `FieldMulAdd`, `RigidFma`) |
| `[I.3]` | 9 | Thms. 2.11–2.12, Lem. 3.1 (`𝔽₈` `8!`, `𝔽₆₄` `AGL₁`, submatrix rank, cut wt.) |
| `[I.4]` | 9 | Thms. 4.1–4.4 (`30` minima, HA `S_min = 5`, hoist, `256`-list `sort8`) |
| `[II.1]` | 11 | Lem. 5.1–Cor. 5.8 (`63` cuts, Gerst. `e = 9`, `D₄`, base-`5`, `7,289` prof.) |
| `[II.2]` | 9 | Thms. 6.2–6.3 (`126` cuts, `X`: `27/10/90/1/1296`, `T_YZ`, `T_XZ`, gen. `Y`) |
| `[II.3]` | 6 | Lem. 7.1, Thms. 7.3–7.4 (`3,565`/`65,139` tuples, `5,100`, slice) |
| `[II.4]` | 6 | Thms. 7.5–7.6 (`RM(1..5,10)`, `m = 6` cosets, bent, `4` `2`-to-`1` maps) |
| `[III.1]` | 12 | Thms. 8.1–8.2 (`G₄₈₆/G₄₈₈`, bicliques, `K_{9,9}`, `𝔽₂¹²`, `𝔽₃⁶`) |
| `[III.2]` | 9 | Thms. 8.3–8.4, Prop. 8.5 (Plücker, Clifford, `J_ρ`, `140` fr.) |
| `[III.3]` | 3 | Thms. 9.1–9.2 (`CAT(0)` transfer, `1/(63 D²)`, `1/(126 D²)`) |
| `[III.4]` | 6 | Thm. 10.1 (`200` `𝔽₂³` tuples, clamp, carry, `9·10⁷ H⁵`, `H = 1..1000`) |

Total: **13,665 checks, 0 failures** (`13.77s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **GPT-6.3-Astra**, **Gemini 4 Helium**, **Gemini 4 Neon**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed discoveries, proofs, reductions, and exact finite verification checks across the uniform cyclotomic family `𝔽_{2^{w_k}}`, the autotopism-rigidity ladder (`AndXorLookupEq`, `FieldMulLookupEq` with Montgomery batch-inversion involution and `t = 3` barrier, `C_D` cycle classification, full-width `FieldMulAddLookupEq`, `RigidFmaLookupEq`, and the `AGL₁(𝔽_{2^{w_k}})`-normalizer rigidity of `QuinticRigidLookupEq`), the submatrix-rank lemma and severed-forest/cut-stability transfers, the Zero-Shared-Guard Theorem, canonical exact-minimum normalization `C**`, half-adder realizations and private claim-tree barrier analysis, the complete all-field exclusion of left-`5` (`80 × 64`) clique enlargements on `K_{4,3}` (characteristic-free Gerstenhaber proof, `W^{(3)}(M)`, `D₄(e)`, rank-`12` vanishing, analytic `3`-pattern proof, and `7,289`-profile exhaustion), the coupled three-column, multi-rank pivot, deterministic exclusion, universal sparsity, Reed–Muller, diagonal-twist, affine-coset, and nonlinear Boolean `27/40` results, the exact `486`/`488` Gram spectra, `ℱ_{𝔽₃,6}` embedding, `18`-label `K_{9,9}` separation and `ℱ_{𝔽₂,4}` realization in `𝔽₂¹²`, Plücker exterior rank bounds, Clifford `486`-label realization, rational Hermite–Mehler slice brackets, CAT(0) transfers to `PG(5, 3)/M₃(𝔽₃)` and direct `34`-label diffuse mass floors, and the `K`-free equal-grid `O(H⁻⁵)` sharpening of Parts I–III, building on earlier frameworks recalled from Naik (2026), Papers 18–32.
- **Gemini 4 Helium** synthesized this monograph and assembled the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 18–32, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed. The author takes full responsibility for the content.

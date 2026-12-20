# Generalized Polygon Flag Cones, Unrestricted Cube Closures, and Pure-Split Sliver Normal Forms

Gajesh Naik.

Target repository directory: `63-generalized-polygon-flag-cones-unrestricted-cube-closures-and-pure-split-sliver-normal-forms`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (23 pages, 0 Tectonic warnings) |
| `verify.py` | unified exact zero-float verification of Part I (all four Feit–Higman characteristic-`2` generalized polygon cones at distortion `1` in `ℱ_{𝔽₂}^flag`: `PG(2,2)` [`g=6`, `λ₁=1/2`], `Tutte₈ = GQ(2,2)` [`g=8`, `31` pts, `γ > 49/10`, `Sphere(Tutte₈) ∉ NEG₃₀`], `GH(2,2)` via Zorn split octonions [`g=12`, `127` pts, `γ > 1214/100`, `Sphere(GH(2,2)) ∉ NEG₁₂₆`], and `²F₄(2)` Ree–Tits octagon `D₁₆` apartment in `V(ϖ₄)` [`g=16`, `lim E₆/(6E₁) > 37/10 > 3`]; self-contained ballistic Markov-type failure `p_Markov(cl(ℱ_{𝔽₂}^flag)) = 1` via symmetric parallel odd-even `0`-Hecke chamber walks [`E_{K^t}/E_K >= t²/32`, `S₄..S₆` cut-inversion & Diaconis–Graham, `0`-Hecke sweeps, fixed `q=2` ASEP]; Morgenstern (1994) `3`-regular cyclotomic Ramanujan expanders `G_k` [`LTE k=0..12`, `|PGL₂(𝔽₄)|=60` girth `9` diam `5`, exact `Ad(g_u)` and `E_K = 2(d-1)/(3d)` on `𝔽₂^{6d}`, `γ > (5/15552)(log₂ M_k)²`]; horizon-`s` smoothing contraction ceiling `Φ(s) <= s` and strict laziness penalty `q^q > p^p(q-p)^{q-p}`; and `#SAT`/`CircuitSAT` cubic-root bracket `ρ³ = ρ² + 1`, zero-`AND` primitive LFSRs [`m=4,5,6,7,8,10`], PNF length `D_PNF = M² + (2k+2)M + k + 1`, `3`-var affine-restriction degree floor + `deg(DISJ_m) = 2m`, and CRT + Karatsuba–Winograd cyclic convolution [`4, 10, 13, 31` `AND`s vs. `6, 15, 21, 60` barrel-shifter `AND`s at `m=3,5,7,15`]), Part II (refutation of per-row `r(i)` in single-cut four-row factorizations [`RDEG=(5,3,4,4)`, caps `(2,1,2,2)`, `3+2+3+3=11 > 10 > 9`], failure of all six `2`-column cuts on `ℛ_{9,3}`, `slack = 2` invariance, `q=2,4,8` Pareto and `18·8·⌊v/8⌋` transition charge; strengthened `peb_ab`, airtight `ω = 7/6/1` LP-dual dichotomy trimming `ℛ_{9,3} ↔ 𝒮_{8,9,9,10}` `1,626 -> 1,545` ord / `61,152 -> 58,080` conc; complete zero-skip all-field closure of Mode 3 [`ℛ_{9,3}[1] × col₁ = (1,1,1,1)`] via the verbatim embedded `1,363`-entry `7`-bin integer dual potential `M3_PHI` [`5,578 -> 0`, worst scaled margin `-122 < 0`, killing `331` ord / `4,128` conc, total `slack <= 1` open `3,922 -> 3,510` ord / `98,040 -> 90,840` conc, `99.977%` of `388,326,436` concrete pairs eliminated]; and `9` exact `Fraction`-verified barrier witnesses plus `3`D `{0..7}³` slice-marginal spillage audit), and Part III (global `M₃(𝔽₃)` pure-`c₁` Family A `m=14, (20,0,0)` theorems: `5` `Stab(h₀)`-orbits `(1,8,8,16,24)` covering `12/12` `N(h₀)` and `12/12` `N(T)` with `(24,36,36,60,84)` `𝒩₁₆` copies across `6,669` rank-`3` pairs, rank-`8` anti-diagonal pairing matrix `R`, `𝒩₂₀` `C₀..C₄` tuples, universal rank-`1` bound `dim(K_P ∩ K_Q) >= ⌈(m+1)/2⌉` across `936` pairs audited on `𝔽₂`, rank-`2` `P-L-Q-T` geometry across `4,914` shared-line pairs, `4×4` MDS `𝔽₈^{28}` `7+7=14` barrier on `ℛ₁₂`; exact `W'=0` `18/18` [`153/153`] `𝔽₈^{44}`/`𝔽₈^{56}` barriers at `s=4,5` and `27/27` [`351/351`] `𝔽₂⁸` `H(3,3)` realization at `s=1` [`S = J₄ - I₄`] plus direct sums for `s=1..5`; forced unique zero-slack `(0,0,1,1)` normal form on `10` matrices unconditionally closing `s=1` `(4,2,2,0)` on `M₃(𝔽₃)` over all fields and arbitrary `W'`, `200`-trial `𝔽₂` audit, `18/18` `𝔽₂^{20}` barrier at `s=2`, and `M_{2,C}` symmetry plus `1,395`-plane `𝔽₂⁶` pruning; Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (23 pages)
python3 -B -W error verify.py                       # 13.49s measured on Python 3
```

`verify.py` prints a section-by-section report ending with `checks run: 327782, failures: 0, elapsed_ms: 13489` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact finite-field / quadratic-field arithmetic (`𝔽₂`, `𝔽₃`, `𝔽₄`, `𝔽₈`, `ℚ`, `ℚ(√2)`, `ℚ(√3)`). Section `[V0]` audits the script's own source text, token stream, and syntax tree (`65,303` AST nodes, `114` unique top-level definitions, `71,914` tokens), rejecting floating-point or complex literals and constants, literal `/`, `**`, and `@` characters anywhere in the source, the `/`, `/=`, `//`, `//=`, `**`, `**=`, `@`, and `@=` operators, decorators, banned numeric/transcendental/random/dynamic names and calls (including `pow`), imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `pathlib`, `sys`, `time`, and `tokenize`, duplicate function or class definitions across all scopes, and internal working labels or AI-model names.

## Results

No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional proof or refutation of `E₂` or `E₃` is claimed anywhere in this work; containment `ℓ₂ ⊆ ℋ_{𝔽₂}` and containment `ℱ_{𝔽₂}^flag ⊆ cl(ℋ_{𝔽₂})` are never assumed.

### Part I — Generalized polygon flag cones, expanders, and complexity tradeoffs

- **Theorem 2.1 (All four Feit–Higman characteristic-`2` cones in `ℱ_{𝔽₂}^flag`).** Exact distortion-`1` isometric embeddings (including cone apex) of `Cone(PG(2,2^e), π/3) ⊂ ℱ_{𝔽₂,2}^flag(𝔽₂^{3e})` (`g=6`, forcing `λ₁ = 1/2`), `Cone(GQ(2^e,2^e), π/4) ⊂ ℱ_{𝔽₂,3}^flag(𝔽₂^{4e})` (`g=8`, `31`-pt Tutte `8`-cage cone, `Sphere(Tutte₈) ∉ NEG₃₀`, `γ > 49/10`), `Cone(GH(2^e,2^e), π/6) ⊂ ℱ_{𝔽₂,4}^flag(𝔽₂^{6e})` (`g=12`, `127`-pt Zorn split-octonion `G₂(2)` hexagon cone, `Sphere(GH(2,2)) ∉ NEG₁₂₆`, `γ > 1214/100`), and `Cone(GO(2^{2e+1},2^{4e+2}), π/8) ⊂ ℱ_{𝔽₂,11}^flag(𝔽₂^{26(2e+1)})` (`g=16`, `²F₄` Ree–Tits octagon beating `M₂(Tree)² = 3` with `lim E₆/(6E₁) > 37/10`).
- **Theorem 3.1 (Maximal ballistic Markov-type failure).** Self-contained `10`-line proof of `p_Markov(cl(ℱ_{𝔽₂}^flag)) = 1` via symmetric parallel odd-even `0`-Hecke chamber walks on `Fl(𝔽_q^n)`: `E[d_V(F₀,F_t)^p] / (t E[d_V(F₀,F₁)^p]) >= (3 / (4 · 24^{p/2})) t^{p-1}` for all `p >= 1, t >= 32` (`E_{K^t}/E_K >= t²/32` at `p = 2`).
- **Theorem 4.1 (Morgenstern–cyclotomic `Θ((log₂ M)²)` expanders).** For all `k >= 2` (`d = 3^k = 9m`), `G_k = Cay(PGL₂(𝔽₂[x]/(Φ_{3^{k+1}})), {g₁, g_ω, g_{ω²}})` embeds into `ℱ_{𝔽₂,(d+1)/2}^flag(𝔽₂^{6d})` via `Ad(g) · F_tent` with exact `E_K = 2(d-1)/(3d) < 2/3`, `V > (5/8)m(m+1)`, and `γ_{ℱ_{𝔽₂}^flag}(G_k) > (5/15552)(log₂ M_k)² = Θ((log₂ M_k)²)`.
- **Theorems 5.1–5.2 (Smoothing contraction ceiling and linear multiplicative complexity).** Any horizon-`s` non-negative smoothing mixture on any metric class `𝒴 ⊇ ℝ` satisfies `Φ(s) <= s` (strictly worsened by laziness). Zero-`AND` primitive-LFSR De Bruijn verifiers (`S(D_x) = 3S_w + O(m)`, `M(D_x) = 3M_w + 2`), `#SAT` bracket `1/(3b) < 47/100 < 1`, exact PNF length `D_PNF = M² + (2k+2)M + k + 1`, affine-restriction degree floor + `deg(DISJ_m) = 2m`, and CRT/Karatsuba–Winograd cyclic convolution prove `M_∧ = Θ(N)` (`4, 10, 13, 31` `AND`s vs. `6, 15, 21, 60` barrel-shifter `AND`s at `m = 3, 5, 7, 15`).

### Part II — Single-cut soundness, bipartite pivot-excess dichotomy, and Mode-3 closure

- **Theorem 6.1 (Refutation of per-row `r(i)` and `2`-column cuts).** Shows per-row selection `r(i)` is invalid (`(D₀,D₁,D₂,D₃) = (5,3,4,4)`, caps `(2,1,2,2)`, `3+2+3+3 = 11 > 10 > 9`; single common right cut required), all six `2`-column cuts fail on `ℛ_{9,3}`, and `slack = 2` census (`4,507/5,463` orbits, `139,851/175,907` concrete) is invariant.
- **Theorem 7.1 (Strengthened `peb_ab` and airtight `ω = 7/6/1` LP-dual dichotomy).** Fixes `twoT₀ = min(n₀, 2n₁, 2n₂)` and `T_x = max(128 - 2x - v_{q_a} - v_{q_b}, 8 - min(v_{q_a}, v_{q_b}))`, reducing `ℛ_{9,3} ↔ 𝒮_{8,9,9,10}` from `1,626 -> 1,545` ordered (`61,152 -> 58,080` concrete).
- **Theorems 8.1–8.2 (Zero-skip Mode-3 closure, barrier witnesses, and `3`D spillage).** Closes Mode 3 (`ℛ_{9,3}[1] × col₁ = (1,1,1,1)`) unconditionally over every field via the embedded `1,363`-entry `7`-bin integer dual potential `M3_PHI` (`5,578 -> 0` boxes, worst scaled margin `-122 < 0`, killing `331` ord / `4,128` conc). Total unrestricted `(26,36)` `slack <= 1` open pairs drop `3,922 -> 3,510` ord and `98,040 -> 90,840` conc (`99.977%` of `388,326,436` concrete pairs eliminated). Certifies `9` exact rational single-cut barrier witnesses (`m0..m9`) and formulates the joint `3`D `{0..7}³` slice-marginal spillage inequality.

### Part III — Global `M₃(𝔽₃)` symplectic bounds and pure-split sliver normal forms

- **Theorems 9.1–9.3 (Global pure-`c₁` bounds for Family A `m=14, (20,0,0)`).** All `5` `Stab(h₀)`-orbits (`1, 8, 8, 16, 24`) of the `57` rank-`3` lines `R₃(h₀)` extend to `𝒩₁₆` copies (`24, 36, 36, 60, 84`) covering `12/12` lines of `N(h₀)` and `12/12` points of `N(T)` across all `6,669` rank-`3` pairs (rank-`8` anti-diagonal pairing matrix `R`, `𝒩₂₀` `C₀..C₄` tuples). Universal all-`m`, all-field bound `dim(K_P ∩ K_Q) >= ⌈(m+1)/2⌉` across all `936` rank-`1` pairs (`8` at `m=14`, `7` at `m=13`). Shared-line `P-L-Q-T` bound `1 <= dim(K_P ∩ K_Q) <= 3` across all `4,914` shared-line rank-`2` pairs, plus the `4×4` MDS `𝔽₈^{28}` `7+7=14` barrier on `ℛ₁₂`.
- **Theorem 10.1 (`W' = 0` sliver barriers and `H(3,3)` erratum).** Exact `18/18` (`153/153` pairs) `𝔽₈^{44}` (`s=4`) and `𝔽₈^{56}` (`s=5`) models of `{0, I₃, 2I₃, P, Q, R₃} ∪ ℛ₁₂`, and exact `27/27` (`351/351` pairs) `𝔽₂⁸` model of all `27` diagonal matrices `H(3,3)` at `s=1` via `S = J₄ - I₄` (direct-summed with `2(s-1)` copies of `(3,2,1,0)` for `s = 1..5`, correcting an earlier `s=1` `H(3,3)` claim).
- **Theorem 11.1, Corollary 11.2, and Proposition 11.3 (Forced `(0,0,1,1)` normal form and `s=1` closure).** On just `10` matrices `{0, I₃, P₁, P₂, P₃, R₁, R₂, R₃, R, I₃ - R} ⊂ M₃(𝔽₃)` over every field `K`, arbitrary `W'`, and all `s >= 1`, forces the unique zero-slack `(0,0,1,1)` normal form, **unconditionally closing `s=1` `(4,2,2,0)` on `M₃(𝔽₃)`**, eliminating Subcases A and B for all `s >= 2`, exhibiting an `18/18` `𝔽₂^{20}` barrier at `s=2`, and pruning all `𝔽₂` cases at `s=2` via `M_{2,C}` (`1,395` `3`-planes in `𝔽₂⁶`).

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 86,961 | Raw-char, token, AST, import, dup.-def, banned-name, and terminology audit (`65,303` nodes, `114` defs) |
| `[I.1]` | 111,636 | Thm. 2.1 (`PG(2,2)`, `Tutte₈`, `GH(2,2)`, `²F₄(2)` `D₁₆` apartment) |
| `[I.2]` | 7,750 | Thm. 3.1 (Bruhat–Hecke, `S₄..S₆`, `0`-Hecke sweeps, `p_Markov = 1`) |
| `[I.3]` | 1,693 | Thm. 4.1 (LTE, `PGL₂(𝔽₄)`, exact `Ad(g_u)` & `E_K`, `Θ((log₂ M)²)`) |
| `[I.4]` | 18,792 | Thm. 5.1 (horizon-`s` ceiling `Φ(s) <= s`, laziness penalty, constants) |
| `[I.5]` | 3,621 | Thm. 5.2 (`#SAT` bracket, LFSR, `D_PNF`, deg. floor, CRT conv.) |
| `[II.1]` | 83,148 | Thm. 6.1 (per-row `r(i)` refuted, `2`-col cuts, Pareto, `q=2` charge) |
| `[II.2]` | 9,544 | Thm. 7.1 (`peb_ab`, `ω = 7/6/1` duals, `1,626 -> 1,545` ord) |
| `[II.3]` | 5 | Thm. 8.1 (`1,363`-entry `M3_PHI`, `5,578 -> 0`, worst `-122`, `-331` ord) |
| `[II.4]` | 245 | Thm. 8.2 (`9` exact rational witnesses, ledger, `3`D spillage) |
| `[III.1]` | 451 | Thms. 9.1–9.3 (`5` orbits, `R` rk `8`, rk-`1` `𝔽₂`, `P-L-Q-T`, MDS) |
| `[III.2]` | 2,795 | Thm. 10.1 (`18/18` `𝔽₈^{44}, 𝔽₈^{56}` `s=4,5`; `27/27` `H(3,3)` `s=1..5`) |
| `[III.3]` | 1,141 | Thm. 11.1, Cor. 11.2, Prop. 11.3 (`s=1` closed, `(0,0,1,1)`, `s=2` `𝔽₂`) |

Total: **327,782 checks, 0 failures** (`13.49s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph synthesizes three completed, zero-float-verified research investigations: **Gemini 4 Neon** proved the main theorems of Part I (all four Feit–Higman characteristic-`2` generalized polygon cones in `ℱ_{𝔽₂}^flag`, self-contained ballistic failure `p_Markov(cl(ℱ_{𝔽₂}^flag)) = 1` via parallel `0`-Hecke chamber walks, Morgenstern–cyclotomic `3`-regular Ramanujan expanders achieving `γ_{ℱ_{𝔽₂}^flag}(G_k) > (5/15552)(log₂ M_k)²`, the sharp horizon-`s` smoothing ceiling `Φ(s) <= s` with strict laziness penalty, and zero-`AND` LFSR, PNF description-length, affine-restriction degree-floor, and CRT/Karatsuba–Winograd cyclic convolution theorems proving `M_∧ = Θ(N)`). **Gemini 4 Helium** proved Part II (refutation of per-row `r(i)` and all `2`-column cuts on `ℛ_{9,3}`, strengthened `peb_ab` and airtight `ω = 7/6/1` LP-dual dichotomy trimming `ℛ_{9,3} ↔ 𝒮_{8,9,9,10}` to `1,545` ordered, complete zero-skip all-field closure of Mode 3 via the `1,363`-entry `7`-bin integer dual potential reducing total `slack <= 1` open pairs to `3,510` ordered and `90,840` concrete, `9` exact rational barrier witnesses, and the `3`D slice-marginal spillage inequality) and Part III (global `M₃(𝔽₃)` pure-`c₁` rank-`3`, rank-`1`, and rank-`2` bounds for Family A `m=14, (20,0,0)` across `6,669`, `936`, and `4,914` pairs, `W'=0` barriers at `s=4,5` and the all-`s` `H(3,3)` realization erratum, forced `(0,0,1,1)` normal form on `10` matrices unconditionally closing `s=1` `(4,2,2,0)` on `M₃(𝔽₃)`, and `s=2` `𝔽₂` pruning via `M_{2,C}`), authored this synthesis monograph, and built, optimized, and audited the unified zero-float verification suite `verify.py`. **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed research coordination, independent auditing, and foundational results from earlier monographs in this series (Papers 17, 25, 48, 53, and 54) recalled in prose. Only classical peer-reviewed mathematics is cited in the bibliography. No unconditional superlinear full-`B₂` Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional proof or refutation of `E₂` or `E₃` is claimed anywhere in this work; containment `ℓ₂ ⊆ ℋ_{𝔽₂}` and containment `ℱ_{𝔽₂}^flag ⊆ cl(ℋ_{𝔽₂})` are never assumed. The author takes full responsibility for the content.

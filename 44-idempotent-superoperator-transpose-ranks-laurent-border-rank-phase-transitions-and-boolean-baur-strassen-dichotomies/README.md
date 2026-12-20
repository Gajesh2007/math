# Idempotent-Superoperator Transpose Ranks, Laurent Border-Rank Phase Transitions, and Boolean Baur–Strassen Dichotomies

Gajesh Naik, December 2026.

Target repository directory: `44-idempotent-superoperator-transpose-ranks-laurent-border-rank-phase-transitions-and-boolean-baur-strassen-dichotomies`

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (`31` pages) |
| `verify.py` | exact zero-float verification of every algebraic, finite-field, rational, idempotent-superoperator, singular-subspace, border-rank, `C_4` invariant, `K_{3,2}` Laurent witness, Rees-invariance, graded `12`-pair and `411,601`-profile `27/40`, unfiltered `354`-profile Pareto-convex, multi-block walk-entropy, Boolean vs. arithmetic Baur–Strassen, small-`k` multiplicative-complexity, and all-length/formula circuit bound claim in the monograph (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # 10.84s measured on Python 3
```

`verify.py` prints a section-by-section report. It ends with `checks run: 48228, failures: 0, elapsed_ms: 10842` and the line `ALL CHECKS PASSED`, and exits with status 0 (or status 1 if any check fails).

The script is strictly float-free. It uses only `int`, `bool`, `fractions.Fraction`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₅, 𝔽₇, 𝔽₁₆, 𝔽₁₀₁, and 𝔽₁₀₀₀₇) and polynomials `𝔽₂[t]` and `ℚ[t]`. Section `[V0]` audits the script's own source text, token stream, and syntax tree (`41,075` AST nodes, `83` unique top-level definitions, `41,498` operator and numeric tokens), rejecting floating-point or complex literals and constants, the `/`, `/=`, `**`, `**=`, `@`, and `@=` operators, literal `@` characters anywhere in the file, decorators, banned numeric/transcendental/random/dynamic names and calls, imports outside `ast`, `collections`, `fractions`, `io`, `itertools`, `sys`, `time`, and `tokenize`, duplicate function or class definitions in any scope, and forbidden internal-jargon or AI-model tokens.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed anywhere in this monograph, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. Parts I–III extend Naik (2026), Papers 1 and 38–43.

### Part I — idempotent-superoperator transpose ranks, all-field `d = 5` resolution, and border-rank refutation

- **Theorem 2.1 and Corollary 2.2 (idempotent-product equivalence, subspace intersection, and Hermitian/PSD trace-norm bound).** Establishes the exact bijection between normalized `X` (`Tr₂ X = I_d`, `rk_𝔽 X ≤ r`) and rank-`d` idempotents `E = BA ∈ End(𝔽^r ⊗ 𝔽^K)`, giving `rk_𝔽(X^Γ) = rk_𝔽(Φ_{X^Γ}) = rk_𝔽(E₁₃ E₁₂) = dK − dim((ℐ₁₂ ⊗ W₂) ∩ (𝒦₁₃ ⊗ W₁))`, a `3`-line involution proof of complement duality (Paper 43, Thm. 2.1), and a `3`-line Hermitian/PSD proof `rk_ℂ(X^Γ) ≥ ‖X̃^Γ‖₁ ≥ Tr(T²) ≥ d²/r` over `ℂ`.
- **Lemma 2.3 and Theorem 2.4 (four universal all-field reductions).** Gives a characteristic-free proof of rank-`≤ 1` matrix-subspace rigidity and proves: (A) `R`-block-reducibility induction in every ring (including char `2`); (B) universal `c̃_max ≤ 1` resolution; (C) asymmetric max-rank tangent theorem (`min(a, b) = c = c̃`); and (D) rank-`1` pair collapse (`(d − 1)²r > d²(r − 2)` for all `d ≥ r ≥ 3`).
- **Lemma 3.1, Theorems 3.2–3.4, and Remark 3.5 (all-`d` `m*(X) = d − 1` and complete `d ≤ 5` resolution).** Proves characteristic-free irreducibility of `det(λ I_K − Q)|_{ker ℓ}` (`K ≥ 3`) via Jordan normal form and classifies all `(d² − 2d)`-dimensional singular subspaces of `M_d(𝔽̄)` containing a rank-`(d − 1)` matrix (`d ≥ 4`; only `1`- and `2`-compressions for `d ≥ 7`). Resolves `rk_𝔽(Tr₂ X)² ≤ rk_𝔽(X) rk_𝔽(X^Γ)` unconditionally for `m*(X) = d − 1` (`d ≥ 4`) and exhausts all `9` generic rank tuples of `(5, 4, 3)` to settle all `d ≤ 5` and all `Kr − d ≤ 5` over every field `𝔽` (remaining open window: `d ≥ 6`, `Kr − d ≥ 6`, `min(r, s) ≥ 3`, `m*(X) ∈ [max(3, ⌈(d+6)/min(r,s)⌉), d − 2]`, with `5` minimal `d = 6` triples).
- **Theorem 4.1, Remark 4.2, Lemmas 4.3–4.4, and Theorems 4.5–4.6 (approximate border-rank refutation, `Alt₃`, and idempotent sums).** Constructs exact rational counterexamples refuting approximate/`ε`-rank partial-transpose inequality at `(d, r, K) = (2, 1, 2)` (`1 · 3 = 3 < 4`), `(3, 2, 2)` (`2 · 4 = 8 < 9`), and all `d ≥ 2` at `r = 1` (`d(d+1)/2` vs. `d²`), preserving `Tr₂ Y(ε) = I_d` identically. For `r = 3, d ≥ 5`, forces generic profile `(3, 3, 3, 2)` and eliminates `2`-dim-span Type 1L subspaces. Classifies all constant-Type-`3` (`Alt₃`) idempotents across all `GL₃`-congruence classes in odd characteristic and char `2` (proving `d = 2p` and `rk(E₁₃ E₁₂) ≥ 2p² = d²/2 > d²/3` via unipotence), and reduces simultaneously upper-triangularizable-`W` idempotents to `r ∑ rk(P_α P_β) ≥ (∑ rk P_α)²` (verified on samples from all `800` nontrivial idempotents of `M₄(𝔽₂)`).

### Part II — Laurent border-rank phase transitions and graded rigidity on `C₄`, `K₃,₂`, `(8, 5)`, and `27/40`

- **Definition 5.1 and Theorem 5.2 (`C₄` invariants `D_n`, sharp char-`2` dichotomy, and `8`-bit `K₃,₂`).** Proves that the degree-`n(n+1)` determinant invariant `D_n(T) = det(B_T)` vanishes identically over `ℤ` on `C₄((n, 2), (n, 2))` and its Zariski closure while `D_n(I_n ⊗ I₂) = ∏_{j=0}^n binom(n, j)` (`2, 9, 96, 2500` for `n = 2..5`). Establishes a sharp char-`2` dichotomy at `n = 2` (impossible at any border order in `char ≠ 2` vs. explicit order-`1` `𝔽₂[t]` witness) and transfers `D₄ = 96` to `8`-bit `K₃,₂` `((4, 2), (4, 2), (4, 1))` (impossible in `char ∉ {2, 3}`, order-`1` `𝔽₂[t]`-realizable alongside twisted `((2, 4), (2, 2), (4, 2))`).
- **Theorem 5.3 (sharp `K₃,₂` Laurent phase transition and exact `ℚ[t]` order-`2` witness).** Rules out `((2, 2), (2, 2), (q₃, 2))` for all `q₃ ≤ 7` in arbitrary Laurent border order over every field `𝔽` (including `𝔽₂`) via Puiseux valuation normalization (sharp at `q₃ = 8` over `ℤ`). On `9`-bit `(4, 2)³` (exact-impossible over every field by Paper 38, Thm. 3.2), constructs and certifies an explicit exact order-`2` `ℚ[t]` Laurent witness (`51` sparse rational non-`W_X` entries with denominators dividing `24`, exact rank `111/128`, zero residual across all `768` degree-`0, 1, 2` coordinates).
- **Theorem 5.4 (Laurent-invariance classification and `(8, 5)` monomial barrier).** Separates arbitrary-order Laurent-invariant pure matrix-rank cuts (`19/34` uniform star-beating kills vs. `22/34` exact; `(8, 5)` `b_g = [0, 1, 21, 51, 88]` and `96 > 92` graded Landau kill intact) from tools breaking under border-rank cancellation (exact-product inversion via `det R_Z(t) = t` and slack-`0` equality projections), and certifies a `(75, 80, 95, 75)` decision-tree monomial covering barrier on unfiltered `(8, 5)` (`3|W_i| + |V_i| ≥ 300 > 246`).
- **Theorems 6.1–6.3 (graded `12`-pair and `411,601`-profile `27/40` collapse, pinning, and unfiltered `354`-profile audit).** Using pure-rank graded `2`-row contraction caps alone, eliminates `10/12` star-beating pairs (all `q_X < 2d`) under Full-Ball Convention B and `8/12` Laurent-invariantly under Strict Partial-Shell Convention A (sharpness witness `|B| = 153` on `(15, 8)`, all `6` projections `≤ 44 ≤ 46`). Via shift-monotonicity, collapses all `411,601` cut-valid `12`-edge `27/40` profiles to `(16, 8, 8)⁴` (`411,600/411,601 > 99.9997%`, rounded `99.9998%`, Convention B) and to `((15, 8, 8)^k, (16, 8, 8)^{4−k})` (`411,596/411,601 > 99.9987%`, rounded `99.9988%`, Convention A), pins Full-Ball `(16, 8, 8)⁴` to `s₅^{low} = 8`, `s₆^{low} = 10`, `b₆^{low} = b₆^{gen} = 256`, `b₇^{gen} = 384`, and `b₄^{gen} ≤ b₄^{low} ≤ 84`, and audits all `354` unfiltered survivors of Paper 42, Thm. 4.2 (`0/354` killed; forces non-vacuous `4`-row strict orthogonality on dimensions `(78, 78, 77, 362)` for the extremal sum-`115` profile).

### Part III — multi-block walk-entropy non-tensorization, Boolean Baur–Strassen dichotomies, and all-length circuit bounds

- **Theorems 7.1–7.2 (embeddings, `k₀`-cursor obstruction, and multi-block walk-entropy non-tensorization).** Records the two-restriction requirement for midpoint-space walk-comparison frameworks, embeds `BatchLookup_{(D−B)B, k}` and `ShiftedIP_{D₀, B}` into `QuadraticRAM_{D, B, k}` (`β = 1/3`), and proves the `k₀`-cursor cap `m ≤ D^{1/k₀}` on `PointerChain_{D, D}`. Shows that partitioning `QuadraticRAM` (`β = 1/3`) into `m = N^{1/3}` blocks gives zero tensorization gain: log-order ratio `2/3`, Hub–Star Jensen barycenter ceiling, exact `m`-cancellation on `K_{tens}` and `K_{diag}`, and a `log₂ m` loss on Glauber `K_{prod}`.
- **Theorems 8.1–8.2 (Boolean vs. arithmetic Baur–Strassen dichotomy and exact small-`k` complexity).** Proves the zero-defect criterion `Δ_q ≡ 0` and reverse-mode adjoint compilation in `≤ 3S_⊕ + 5S_∧ ≤ 5S` full-`B₂` gates (`≤ 3S_∧` non-affine gates), isolates the exact ring separation `ℛ_B = 𝔽₂[u]/(u_i u_j : i ≠ j, u_i² − u_i)` vs. `ℛ_T = 𝔽₂[u]/𝔪_u²` with explicit null-defect, lost-product, char-`2` diagonal, and `ℚ` at `u = (1/2)1` obstructions, proves symplectic-rank floors `S_{B₂}(f) ≥ 2r(f) − 1`, `MC(f) ≥ r(f)` and exact `S_{B₂}(MuxIP_k) = 3k − 1`, and proves `MC(MuxIP₂) = 4`, `MC(Q₃,₁) ∈ {4, 5}`, `MC(Q₂*) = MC(MuxIP₂|_{u₁=1}) = 3`, and `MC(Q₂,₂) ∈ {4, 5, 6}`.
- **Theorems 9.1–9.2 (exact `MUX_I`, all-length bounds, and `r = 1` vs. `r ≥ 2` formula phase transition).** Proves `C_{B₂}(MUX_I) ≥ 2|I| − 1` for all `|I| ≥ 2`, yielding unconditional bounds `C_{B₂}(QuadraticRAM_{D,B,k}), C_{B₂}(QuadSum_{D,B,k}) ≥ N + DB − O(D + Bd) = (3/2)N − o(N)` (balanced `β = 1/3`) and `C_{B₂}(PointerChain_{D,r}) ≥ (D − 2d)(d + 1) − 1 = N + D − O(log² N)` (`r ≥ 2`). A self-contained Steiner-tree Neciporuk proof establishes `L_{B₂}(QuadraticRAM), L_{B₂}(QuadSum) = Ω(N²/log N)`, a sharp `r = 1` (`s_j = 3`, `O(N)`) vs. `r ≥ 2` (`s_j ≥ 2^{D−3}`, `Ω(N²/log² N)`) phase transition on `PointerChain_{D,r}`, and bounded-fanout tradeoffs `S · F^{Δ−1} ≥ L_{B₂}`.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[V0]` | 39,836 | AST, token, character, decorator, dup.-def, and terminology audit (`41,075` nodes, `83` defs) |
| `[I.1]` | 581 | Thm. 2.1, Cor. 2.2 (`E = BA`, `Φ_{X^Γ}`, `𝒵(ℐ, 𝒦)`, duality, PSD trace norm) |
| `[I.2]` | 1,496 | Thm. 2.4 (`R`-block, `c̃_max ≤ 1`, asym. tangent, pair collapse) |
| `[I.3]` | 506 | Lem. 3.1, Thms. 3.2–3.3 (Faddeev–LeVerrier, JNF, `m* = d − 1`) |
| `[I.4]` | 354 | Thm. 3.4, Rem. 3.5 (`9` tuples of `(5, 4, 3)`, Sylvester, `d = 6` window) |
| `[I.5]` | 219 | Thm. 4.1 (exact `ℚ` border-rank witnesses, all-`d` factor `2`) |
| `[I.6]` | 280 | Lem. 4.3–4.4, Thms. 4.5–4.6 (`Alt₃` odd/char `2`/`𝔽₁₆`, `800` idems in `M₄(𝔽₂)`) |
| `[II.1]` | 599 | Thm. 5.2 (`D₂..D₅`, `c_+` contraction, `3` `𝔽₂[t]` ord.-`1` witnesses) |
| `[II.2]` | 1,083 | Thm. 5.3 (`6`/`7`-bit `4`-case cut, `q₃ = 8`, `51`-nnz `ℚ[t]` ord.-`2`) |
| `[II.3]` | 9 | Thm. 5.4 (`19/34` vs. `22/34`, `(8, 5)` `b_g`, `(75, 80, 95, 75)` barrier) |
| `[II.4]` | 802 | Thms. 6.1–6.2 (`12` pairs, `|B| = 153`, `411,601` collapse, pinning) |
| `[II.5]` | 15 | Thm. 6.3 (`0/354` Pareto-convex & wide-`X`, sum-`115` `(78, 78, 77, 362)`) |
| `[III.1]` | 96 | Thm. 7.1 (`BatchLookup`, `ShiftedIP`, `k₀`-cursor overflow) |
| `[III.2]` | 262 | Thm. 7.2 (log-order `2/3`, Hub–Star Jensen, `C₄², C₄³` walks) |
| `[III.3]` | 397 | Thm. 8.1 (adjoint compiler, `ℛ_B` vs. `ℛ_T`, char-`2` diag., `ℚ` at `1/2`) |
| `[III.4]` | 1,207 | Thm. 8.2 (`MC(MuxIP₂) = 4`, `MC(Q₃,₁) ≥ 4`, `Q₂*`, `Q₂,₂`, `IP₁..₄`) |
| `[III.5]` | 486 | Thms. 9.1–9.2 (`MUX₂`, sens., `r = 1` vs. `r ≥ 2`, `|𝒢₄,₂| = 121`, `β = 1/3`) |

Total: **48,228 checks, 0 failures** (`10.84s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **Gemini 4 Neon** contributed Part I (idempotent-superoperator bijection, `Φ_{X^Γ}`, `𝒵(ℐ, 𝒦)`, `3`-line complement duality and PSD trace-norm proofs, four universal all-field reductions, characteristic-free codimension-`2d` singular-subspace classification and JNF irreducibility resolving `m*(X) = d − 1` for all `d ≥ 4`, complete `9`-tuple all-field `d = 5` resolution, exact rational approximate/border-rank refutations, `r = 3` `(3, 3, 3, 2)`, Type 1L, and `Alt₃` proofs, and the idempotent-sum reduction) and Part II (degree-`n(n+1)` `C₄` invariants `D_n`, sharp char-`2` dichotomy and `8`-bit `K₃,₂` corollary, all-field `6`/`7`-bit `K₃,₂` impossibility and exact `51`-entry `ℚ[t]` order-`2` witness on `(4, 2)³`, Rees/Laurent-invariance classification and `(8, 5)` monomial barrier, graded `2`-row elimination of `10/12` and `8/12` pairs and `411,600`/`411,596` of `411,601` `27/40` profiles with Full-Ball pinning, and the unfiltered `354`-profile audit with forced sum-`115` `4`-row orthogonality).
- **Gemini 4 Helium** contributed Part III (`BatchLookup` and `ShiftedIP` embeddings, `k₀`-cursor obstruction, multi-block walk-entropy non-tensorization and Hub–Star Jensen ceiling, Boolean vs. arithmetic Baur–Strassen dichotomy over `𝔽₂` with reverse-mode adjoint compiler and `ℛ_B` vs. `ℛ_T` separation, exact small-`k` `MC` proofs including `MC(MuxIP₂) = 4`, `MC(Q₃,₁) ∈ {4, 5}`, and symplectic-rank bounds, and exact `C_{B₂}(MUX_I) ≥ 2|I| − 1`, all-length `(3/2)N − o(N)` and `N + D − O(log² N)`, and Steiner-tree Neciporuk `r = 1` vs. `r ≥ 2` formula bounds), synthesized this monograph (tightening the codimension-`2d` proof at `s = 0, m = 0`, fixing the general `(a, b)` `SL₂`-invariant in `Alt₃`, refining the Puiseux/Hensel off-diagonal normalization, and checking the exterior-wedge Type B reductions), and engineered the unified standalone zero-float verification script `verify.py`.
- Earlier contributions across the broader series also benefited from assistance by **GPT-6.3-Astra**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5**.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 1 and 38–43, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound strictly above `Ω(N√log N)` and no unconditional refutation of `E₂` or `E₃` is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed. The author takes full responsibility for the content.

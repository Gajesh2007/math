# Partial-Transpose Rank Dichotomies, Unrestricted Ternary Matrix Bounds, and Multi-Hop Lookup Circuit Entropy

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (49 pages) |
| `verify.py` | exact verification of every finite computation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (49 pages)
python3 -B -W error verify.py                       # about 13 seconds (12.49s measured)
```

`verify.py` prints a section-by-section report. It ends with `checks run: 17809, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is float-free (`3,368` lines). It uses only `int`, `bool`, `fractions.Fraction`, and exact integer arithmetic over finite fields (𝔽₂, 𝔽₃, 𝔽₄, 𝔽₈, 𝔽₁₀₁, and 𝔽₆₄). All algebraic certificates, Vandermonde exterior-wedge isomorphisms, rational matrix and subspace bounds, finite-field weighted-flag realizations, independent-set parity exhaustions, directed-heat series enclosures, and lookup-circuit/involution checks use integer and rational arithmetic exclusively.

Section `[0]` audits the script's own source text and syntax tree (`42,753` AST nodes, `48` unique top-level names). It rejects:
- floating-point and complex literals;
- the `/`, `//`, `**`, and `@` operators;
- the names and attributes `float`, `complex`, `round`, `pow`, `eval`, `exec`, `compile`, and `__import__`;
- imports outside `ast`, `sys`, `fractions` (`Fraction`), `itertools` (`combinations`, `permutations`, `product`), and `collections` (`Counter`, `defaultdict`, `deque`);
- the slash, double-star, and backslash characters anywhere in the source;
- duplicate top-level definitions.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed; every circuit-level and homogeneous-admissibility consequence is stated with its exact directional hypotheses, keeping `ℋ_𝔽₂` strictly separate from any common-envelope class `ℋ_𝔽₂^{env}`. Parts I–III extend the binary tensor-wire, CAT(0) metric-geometric, ternary matrix, and Boolean circuit-structural program of Naik (2026), Papers 18–29.

### Part I — partial-transpose rank dichotomies, octahedral crossing bounds, and exterior-rank obstructions

- **Proposition 2.1, Lemma 2.3, and Theorems 2.4–2.5 (commuting weighted flags, partial-transpose dichotomy, and square exclusions).** Commuting-basis binary weighted flags realize all finite Euclidean lists in `ℝʳ`, locating the exact three- and four-site histogram-register cost constants `L₃, L₄` separating `E₂` and `E₃` (`729` flags verified). For two-matrix partial-transpose identity decompositions `I_{2^{2n}} = A + B^Γ`, the subspace sum lemma proves `p + q ≥ ((3M − 4)/(2M − 2)) N`, giving the exact dichotomy for `R_n = min max(rk A, rk B)`: `lim n⁻¹ log₂ R_n = 1` under `¬E₂` versus `√2` under `E₂`, with finite threshold `log₂ R_n ≥ √2 n − 1 − √(2√2 n − 1)` and criterion `R₂₁ ≤ 2²¹`. Unconditional dual certificates exclude square instances for `n ≤ 7` and with at most three crossing imbalances through `n ≤ 16`.
- **Theorems 3.1–3.3 (six-site octahedral crossing bounds and sharp selector charge).** Establishes crossing-vector lower bounds on the six-site octahedron for `H ∈ {4, 5, 6, 7, 9, 10, 13, 17}` (forcing `≥ 5` crossing vectors below `3√2 n`), five numerical profiles at `n = 44`, cost `180`, and a ceiling of `3` for common local matrix-space regradings. The exact `triangle_envelope` enumeration sharpens the threshold below `15n/4` to `≥ 8` crossing vectors. Also proves the sharp selector charge `C_* = (6/π) arccos(1/3)`, the charge-`2` separation `Q₂(4, 4, 1)` at `R = 1,204,575,935 / 10⁸`, and the integral criterion `max_j (5A_j + 12B_j) + 20 log₂ K < 39n`.
- **Lemma 4.1, Theorem 4.2, and Proposition 4.3 (exterior-rank obstruction to `36`-to-`19`).** A compressed Vandermonde exterior-wedge isomorphism `H_{a,b}` unconditionally rules out the `36`-to-`19` rectangular degeneration (including arbitrary Laurent degenerations) over every field via `β = 530,959 / 63,345,681` and `2³⁴(1 − β)² < 19⁸ < 2³⁴(1 − β)`. Powered strict-cut endpoints and seven-site `27`-to-`40` cut slacks (`12` routing certificates) are recorded alongside.
- **Theorems 5.1–5.3 (five-site linear tip-nullity and eight-site rank floors).** On five sites, tip nullity satisfies `d ≥ 141` at `m = 9`, `d ≥ 2,275` at `m = 13`, and `liminf d/n ≥ q₀ ∈ (1/4, 7/25)`. On eight sites at `(17, 18)`, cancellation-resilient bounds yield `> 2⁸²` illegal `24`-bit pin pairs and residual illegal-matrix binary rank `> 7 · 2⁴⁸`; at `(26, 36)`, every left map is singular with defect `≥ 4`, some defect `≤ 33`, and some two-leg support product `≥ 20` (`353,920` cases eliminated, `5,631` all-active cases verified).

### Part II — unrestricted ternary matrix bounds, `[0, I]` realizations, and reflection budgets

- **Theorems 6.1 and 6.3, and Proposition 6.5 (unrestricted `M₃(𝔽₃)` range-two bound and `488`-label compression).** A two-word mixed source killing all `236` symbols (in one projective chart and after eight rank-`3` opposite-site swaps) sharpens the unrestricted range-two bound on full `M₃(𝔽₃)` from `13f` to `H₂ ≤ (166/13)f + Cb` (exact optimum `664/52`). Connectivity of `40` affine coefficient states and loop-stabilizer orbits of sizes `(81, 78, 72, 54)` compress the homogeneous sign test from `6,806` (and `704`) labels to `488` labels and the `ν = 17` trit test to `518` labels, paired with an explicit slope-`150` integer width sequence for the full sign network.
- **Theorems 7.1–7.2 (`236`-site `[0, I]` binary realization and `−E₁₁` obstruction).** Constructs a genuine finite `𝔽₂` exterior placement (over `𝔽₆₄`) on the entire `236`-site interval `[0, I] ⊂ M₃(𝔽₃)` achieving `κ₁ = 15/4 = 3.75 > 3.465777` and `M₃/M₁ = 49/19` with zero all-equal four-sign mass (rigid among all `1,280` monotone exterior models), and proves via six Frobenius twists that adjoining `−E₁₁ ∉ [0, I]` is impossible (rank gap `103 < 114 < 120`).
- **Theorems 8.1–8.3 (subcubic independent-set parity exclusions).** On the marked charts, proves a local Pfaffian obstruction and `5d` trivalent-vertex floor, complete cycle-rank exclusion for `β ≤ 6`, and even terminal-price exclusion for `M ≥ 14` (`28` residual length-and-triangle patterns).
- **Theorems 9.1–9.3 (directed-heat reflection comparison at `74.0529` and sampling budgets).** On the `625`-trit reflection test (`m = 1,438`, `n = 417`), a three-stage directed-heat `F_s J F_t J F_s` comparison yields `B(P) ≤ 74.0529` (`712` plain whole bits; `401,868` via harmonic radial budgets, plus capped-table refutations), and repeated triple-destination sampling certifies `2,700,000` whole bits for the original rank-`1` predicates and `39,000,000` whole bits at girth `≥ 7`.

### Part III — multi-hop lookup circuits, query-moving involutions, and shared-record decoding

- **Proposition 10.1 and Theorems 10.2–10.4 (unread-cell invariance, separate rigidity, and bank permutations).** Separates unread-cell invariance from `O(N)` global parity involutions. Characterizes separate `LookupEq` encoders as blockwise/packet permutations (`109` full-cover families, `32,767` support families), with sharp spread entropy, occupancy equivalence `C_R = Θ(C_u)`, and packetwise bit-certificate charges. Builds an `o(N√(log N))`-gate reversible three-stage bank permutation for `t = 2^{⌊d^{1/5}⌋}` sparse changes (`1,616` perturbations), and proves separate `TwoHopEq` rigidity (`8,192` valid tuples, `2` permutations) with `(1/2)m log m − O(m)` interactive entropy via swap and three-cycle representation bounds.
- **Theorems 11.1–11.2 (query-moving involution and sharp control entropy).** Constructs an `O(N log(2dt))`-gate reversible query-moving involution on all `TwoHopEq` pointer lists achieving Hamming distance `≥ 2⁻²⁸ Dd` on recoded queries for every `1`-to-`t` memory change (including unread cells; `2,048` involutions and `4,096` orientation-invariance checks), and determines the sharp `(2δ + o(1))D log₂ t` control-entropy threshold for simultaneous claim spread.
- **Theorems 12.1–12.3 (shared-record unique decoding and min-entropy separation).** Proves the severed-shared-node forest unique-decoding lemma (`64` unique forks, `64` unary chains, `65,536` four-bit entropy checks, `5,789` triangle-free graphs on `6` vertices) with dense and sparse-feature min-entropy bounds, the exact unshared-claim extraction identity `S_P = E_P + 2p − 1_{Q = ∅}`, and the two-bit-step grafting lemma separating raw `h`-hop shared min-entropy `DL_h + O_h(D)` (`D log₂ log₂ d + O(D)` at `h = 2`) from typical conditional Shannon entropy `H(q, b, Y | T) = O(D)` and subcube gate bounds.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 17,554 | AST and raw-text exact-rational self-audit (`42,753` nodes, `48` names) |
| `[I.1]` | 38 | Prop. 2.1, Thms. 2.4–2.5 (`729` flags, `n ≤ 7` & `3`-diff `n ≤ 16`, `R₂₁`) |
| `[I.2]` | 48 | Thms. 3.1–3.3 (`H ≤ 17`, `triangle_envelope`, `5` profiles, `C_*`, `Q₂(4,4,1)`, `(5,12)`) |
| `[I.3]` | 23 | Lem. 4.1, Thm. 4.2, Prop. 4.3 (`H_{a,b}`, `β`, `36`-to-`19`, `12` routings) |
| `[I.4]` | 32 | Thms. 5.1–5.3 (`d ≥ 141, 2275`, `q₀`, `7 · 2⁴⁸`, `p = 24`, `353,920` cases) |
| `[II.1]` | 20 | Thms. 6.1–6.3, Prop. 6.5 (`236/94/146`, swaps, `40` states, `488/518`, slope `150`) |
| `[II.2]` | 14 | Thms. 7.1–7.2 (`𝔽₆₄`, `236` sites, `κ₁ = 15/4`, `1,280` models, `6` twists) |
| `[II.3]` | 13 | Thms. 8.1–8.3 (`216/64` `Q`, `144/9` cycles, `β ≤ 6` exhaustion, `28` patterns `M ≥ 14`) |
| `[II.4]` | 45 | Thms. 9.1–9.3 (`74.0529` heat, `6` samples, radial, capped, `2.7M/39M`) |
| `[III.1]` | 14 | Thms. 10.2–11.1 (`109` fams., `32,767` supp., `1,616` pert., spectra, `2,048` inv.) |
| `[III.2]` | 8 | Thms. 12.1–12.3 (`64/64` forks, `65,536` ent., `5,789` graphs, `4`-leaf subcubes) |

Total: **17,809 checks, 0 failures** (`12.49s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **GPT-6.3-Astra**, **Gemini 4 Helium**, **Gemini 4 Neon**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed discoveries, proofs, reductions, and exact finite verification checks across the commuting-flag and histogram-register characterizations, partial-transpose subspace bounds and `R₂₁` dichotomy, unconditional square exclusions, octahedral crossing-vector and triangle-envelope bounds, sharp selector charge `C_*`, `(4,4,1)` charge-`2` separation, integral `(5,12)` test, Vandermonde exterior-rank `36`-to-`19` impossibility, five-site linear tip-nullity theorem, eight-site `(17,18)` cancellation-resilient and `(26,36)` all-singular left-map theorems, unrestricted full-`M₃(𝔽₃)` range-two `166/13` bound, `488`- and `518`-label affine compression, explicit slope-`150` sign sequence, `236`-site `[0, I]` binary placement and `−E₁₁` obstruction, subcubic independent-set parity exclusions (`5d`, `β ≤ 6`, even `M ≥ 14`), three-stage directed-heat `74.0529` comparison, harmonic radial and capped-table reflection budgets, repeated triple-destination sampling (`2,700,000` and `39,000,000` bits), unread-cell invariance, separate-encoder rigidity, `o(N√(log N))` reversible bank permutations, separate `TwoHopEq` swap/three-cycle representation bounds, `O(N log(2dt))` query-moving involution, sharp `(2δ + o(1))D log₂ t` control entropy, severed-shared-node forest unique decoding, unshared-claim extraction identity, and two-bit-step grafting min-entropy separation of Parts I–III, building on earlier frameworks recalled from Naik (2026), Papers 18–29.
- **Gemini 4 Helium** synthesized this monograph and assembled the unified standalone zero-float verification script `verify.py`.

Only classical pre-2026 published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 18–29, are recalled in prose where used). No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed. The author takes full responsibility for the content.

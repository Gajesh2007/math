# Unit-Supply Polynomial-Chain Obstructions, Octahedral Matching Rates, and Ternary Cayley CAT(0) Cones

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph (40 pages) |
| `verify.py` | exact verification of every finite computation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings (40 pages)
python3 -B -W error verify.py                       # about 7.8 seconds
```

`verify.py` prints a section-by-section report. It ends with `checks run: 81230, failures: 0` and the line `ALL CHECKS PASSED`, and exits with status 0. It exits with status 1 if any check fails.

The script is float-free (`2,295` lines). It uses only `int`, `bool`, `fractions.Fraction`, and exact integer implementations of finite fields (𝔽₂, 𝔽₃, and the cyclotomic binary tower `K_k = 𝔽₂[s]/(s^{2·3^k}+s^{3^k}+1)`). All algebraic certificates, Farkas LP duals, interval branch-and-bound exhaustions, finite-field constructions, rational and radical enclosures, and exact circuit/module checks use integer and rational arithmetic exclusively.

Section `[0]` audits the script's own source text and syntax tree (`28,799` AST nodes, `44` unique top-level names). It rejects:
- floating-point and complex literals;
- the `/`, `//`, `**`, and `@` operators;
- the names and attributes `float`, `complex`, `round`, `pow`, `eval`, `exec`, `compile`, and `__import__`;
- imports outside `ast`, `sys`, `fractions` (`Fraction`), `itertools` (`combinations`, `permutations`, `product`), and `collections` (`Counter`, `defaultdict`, `deque`);
- the slash, double-star, and backslash characters anywhere in the source;
- duplicate top-level definitions.

## Results

No unconditional superlinear full-B₂ Boolean circuit lower bound is claimed, and `ℓ₂ ⊆ ℋ_𝔽₂` is never assumed (Part II characterizes the exact `E₂` vs. `E₃` threshold on a six-site octahedron). Parts I–IV establish unconditional wire-impossibility, metric-geometric, characteristic-two flag, Cayley-walk, matrix-pencil, and permutation-equality circuit-structural theorems building on Naik (2026), Papers 15–27.

### Part I — unit-supply polynomial chains, five-site spoke rigidity, and star-product rates

- **Theorem 2.1 and Corollary 2.2 (six-vertex polynomial-chain obstruction).** Over every field and for arbitrary nonlinear local arrays, supplying 1 bit per cross pair of `K_{u,v}` (`u,v ≥ 6`) admits no single-term realization whenever 6 vertices of one shore demand `K₆` plus `≥ v−6` outside same-shore bits each and 1 vertex of the opposite shore demands `≥ u−2` same-shore bits. This rules out the 32-site `225`-demand/`256`-supply target, its `89`-demand subprofile, and the `36`-demand/`49`-supply profile, alongside recalled extensions to `n−3` odd bits (`n ≥ 16`), `Ω(√n)` odd-degree deficits (`127`-demand subset), local nonaffinity in 2 and 3 terms, width-3 operator Schmidt rank products (`2^{158}`, `2^{159}`), and book/two-star multi-term ceilings.
- **Theorems 3.1–3.3 (five-site two-term spoke rigidity).** Over every field and with arbitrary branch cancellation, no two-term realization of `tr(X₀X₁X₂) ⊗ I_n` (`n = 2^m`) on `K_{2,3}` with all twelve spoke widths capped at `m` can save even one bit on any spoke (`3·512·1023 ≤ 4·1024·324` contradiction at `m = 5`; every spoke `> 131n/256` for `n ≥ 8` and `> 133n/256` for `n ≥ 16`, plus `m = 1,2` rank-one test). Uniform tip-rank floors (`≥ 112,764` at `m = 9`, `≥ 28,867,529` at `m = 13`), largest-tip-rank floors (`735, 2940, 11760, 187888, 48094452` at `m = 5,6,7,9,13`), and characteristic-two mixed-rank floors (`548δ + 1444δ² ≥ 1`; `≥ 477` and `≥ 121,879`) are proved.
- **Theorems 4.1, 4.3, 4.5, and 4.6 (star-product duality, `b = a` Laurent barrier, legal histories, and folded marginal).** Common-cap variational duality gives `w_{3,2} ≤ √10/3`, `w_{4,3} ≤ √5/2` (via `24` exact rational Farkas certificates covering `1,024` completions), and `w_{4,4} ≤ 3√2/4`, with equality iff `H` holds on the corresponding star-product table and strictness transfer `(3,2) ⇒ (4,3) ⇒ (4,4)`. Also proved: impossibility of `b = a` Laurent degenerations with arbitrary catalysts over every field; legal-history entropy barrier `b/a ≥ 5/4` forcing `≥ 765·2^{203}` distinct illegal tuples, `≥ 28·2^{204}` single-site changes, and `> 7.2×10⁶·2^{204}` illegal histories at `(17,18)`; and the six-site folded marginal intermediate-axis loss (`h ≥ 1,114` and `1,527`), universal-sequence dual `C_r` (`r ≥ 11`), and red-return triangle condition.

### Part II — six-site octahedral matching trichotomy and full-M₃(𝔽₃) bounds

- **Theorems 5.1, 5.4 and Lemmas 5.2–5.3 (octahedral matching trichotomy).** On the six-site octahedron `1±,2±,3±` (`n` demand bits per opposite pair, supplies on the 12 non-matching edges, `C = 4−√2`), `Q = inf (C/n) log₂ ∑_j 2^{c_j/C}` equals strictly `3` (if `E₂` fails), `2+√3` (if `E₂` holds and `E₃` fails), or `3√2` (if `E₃` holds), via the CAT(0) cone dimension / Helly ball-intersection lemma, the sharp `2+√3` quadratic variance bound, and a two-reader returned-wire selector. Individual-bit cut echelonization proves every sum with `≤ 3` distinct supply profiles satisfies `∑_j w_j 2^{(c_j − 3√2 n)/C} ≥ 1`.
- **Theorems 6.1–6.5 (full-M₃(𝔽₃) range-two `13f`, 338D flag, 18-graph, compression, and subcubic parity).** Single-word projective-triangle binary symbol elimination (full-rank certificates `115/115`, `94/94`, `146/146`, plus `R₁, R₀, B, S` giving `2444/173` and `10`) and a faithful ordered-dimension quotient prove `H₂ ≤ 13f + Cb` unconditionally across all 𝔽₂-linear abelian categories. Paired with: the 338D projective graph flag (`H₂/f = 5/2`, `M₃/M₁ = 13/5`) and 42-trit shifted-normal sign (`M₃/M₁ > 2.3483687399368` at `b = 0`); the 18-graph 9-bit Boolean decomposition proving `2M₃ + 5t ≤ 5M₁ + 4(d−e)` with Maschke column-change idempotents; `6,806`-label midpoint compression (`5,184` connected triangle pairs) and Student crossings `91,528` and `5,956,458`; five-width sign criterion, `9`-apartment `P₂₆` reduction, and equivalence of `H`-failure on `P₂₆, R₈₃, R₁₁₃` to a subcubic bipartite independent-set parity graph with `|S| < M|D|`.

### Part III — directed heat, tripod-chamber CAT(0) cones, and matrix-pencil ratios

- **Theorems 7.1–7.2 (directed heat and balanced-word diameter).** Directed-heat comparison `2h_t < d ln 3 (1 − e^{−t/b})` avoids premature symmetrization and yields `B ≤ 54.4826` at `(625,1438)` (certifying `390/391/417`-copy reflection budgets `2², 2¹⁰, 2²⁰¹`). Exact diameter and typical-distance asymptotics `(α_c + o(1))d`, exact balanced-word laws (`r = R + O(log m)` with probability `r/m` per column), and `Γ₁, √Γ₂ = R + O(1)` are proved.
- **Theorems 8.1–8.2 (tripod-chamber CAT(0) cone and linear sandwich).** Whenever `3 ≤ t ≤ m` and minimum relation weight `s ≥ 4πt/5`, a complete CAT(0) cone (with a first-principles globalization proof) realizes `D(x,y)² = min(w(x−y), t)` with `E = L = 1`, `v = t/4`, yielding the linear sandwich `(5α_c/(8π) − o(1))d ≤ B_{CAT(0)} ≤ Γ_{CAT(0)} ≤ (α_c + o(1))d` and `(625,1438)` rank-1 witness `t = 75` (`B_{CAT(0)} ≥ 75/2`, `A/L > 2881/417`), while leaving binary-wire comparison open.
- **Theorems 9.1–9.2 (matrix-pencil ratios and step-rank-one caps).** Exact random-sample limit `ℛ₂ → max{2/(3δ_c), √2 c/(c−1)}` via Clifford quadratic-form pencils; exact rank interpolation (`407` on steps, `719` elsewhere at `(625,1438)`, `Δ > 1211h/2`); and simultaneous step-rank-one caps `q ≤ 19` (`V < 24L²`, uniform vectors) and `q ≤ 23` (`V < 32L²`, `GL₂₅(𝔽₃)`) with `q = Ω_{c₀}(d^{3/2})` for failure `V ≥ c₀ dL²`.

### Part IV — `S_D`-Specht mask rigidity, forward-address moment tree, and control entropy

- **Proposition 10.1 and Theorem 10.2 (`PermEq_{D,2d}` sorting network and `S_D`-Specht lattice).** Deterministic `O(N log N)` sorting-network decider (`≤ 42,392 Dd(7d−2+8d) + D(d+4d) − 1` gates). Exact `𝔽₂[S_D]`-submodule lattice `{0, J, H₀, 𝔽₂^D}` and multiplicity formula `dim L = (D−1) dim W + dim ρ_W(A)` proving a sharp `D−1`-bit threshold for `Y`-only linear summaries under arbitrary nonlinear coding, contrasted with `S_D`-invariant nonlinear counterexamples and an `S₃^b` adaptive-read influence bound.
- **Theorem 11.1 (forward-address rational-fraction moment tree).** Cyclotomic towers `K_k = 𝔽₂[s]/(s^{2·3^k}+s^{3^k}+1)` power a division-free product tree `(AF+CB, BF) mod z^t` computing `t = 2^{⌊d^{1/5}⌋}` permuted moments and malformed-control checks in `o(N√log N)` gates, with transpose-based involutive recoding (`F = I+AH`) and `Ω(dt)` / `Ω(N)` control-advice lower bounds.
- **Theorems 12.1–12.3 (four-point meetings, fractional certificates, and control-subgroup entropy).** Three `Ω(N log N)` charge bounds for `s = O(N log N)` circuits: `(1/10 − o(1))N log N` from four-point meetings (with `2^{-Ω(N)}` permutation tails and `o(D)`-summary-erasing control swaps); `Q_{cert} ≥ q H(π|A) − n log(S/n) = (2/5 − o(1))N log N` (plus assumption-free multiscale clipped bounds and a `2b−2 = o(n)` prefix-encoder counterexample); and control-subgroup conditional gate entropy `∑_{g,G} H(g|π_{-G}, T_G) ≥ (1/40 − o(1))N log N` without fan-out weights.

## Map of the verification script

| tag | checks | verified claims |
|---|---:|---|
| `[0]` | 12,137 | AST and raw-text exact-rational self-audit (`28,799` nodes, `44` names) |
| `[I.1]` | 1,711 | Thm. 2.1, Cor. 2.2, Rem. 2.3 (`225/256`, `89/127`, `338L`, book gaps) |
| `[I.2]` | 63,092 | Thms. 3.1–3.3 (`m=5`, `4,066+12,144` interval trees, `m=1..13` floors) |
| `[I.3]` | 311 | Thms. 4.1, 4.3, 4.5–4.6 (`24` Farkas certs, `27/40`, `I≥765/2`, `J₀>7.2M`, `h≥1114/1527`) |
| `[II.1]` | 395 | Thms. 5.1, 5.4, Lem. 5.3 (`7` exceptions, `u(c)` bounds, `q₂₄`) |
| `[II.2]` | 1,712 | Thm. 6.1 (`153` triangles, `R₁/R₀/B/S`, `115/94/146` certs, `13f` slacks) |
| `[II.3]` | 196 | Thm. 6.2 (`338`D flag Gram, `H₂/f=5/2`, `280`-term normal sign `>2.3483687`) |
| `[II.4]` | 945 | Thms. 6.3–6.5 (`18` graphs/`512` pats., `5,184` tri. pairs, `9` apts., `A³=I`) |
| `[III.1]` | 93 | Thms. 7.1–8.2 (`10` heat rows, `α_c` roots, `f(1)>5/4`, `t=75, s≥189`) |
| `[III.2]` | 126 | Thms. 9.1–9.2 (`δ_c`, `8×8` Clifford, `407/719`, `10+7` step-rk-`1` rows) |
| `[IV.1]` | 135 | Thm. 10.2 (`𝔽₂[S₄]` lattice, `dim L`, `D−1`, nonlinear toggle, `S₃²` index) |
| `[IV.2]` | 291 | Thm. 11.1 (`K₀,K₁,K₂` fields, `G/G⁻¹`, `D=8` moment tree, `6/13` pad code) |
| `[IV.3]` | 86 | Prop. 10.1, Thms. 12.1–12.3 (`42,392`, `PermEq₂` reverse walks, `1/10, 2/5, 1/40`) |

Total: **81,230 checks, 0 failures** (`7.81s` wall time under `python3 -B -W error verify.py`).

## Provenance

This monograph was directed by Gajesh Naik and developed with substantial assistance from AI models:
- **GPT-6.3-Astra**, **Gemini 4 Helium**, **Gemini 4 Neon**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5** contributed discoveries, proofs, reductions, and exact finite verification checks across the unit-supply polynomial-chain, five-site spoke-rigidity, star-product rate, folded-marginal, octahedral trichotomy, full-M₃(𝔽₃) projective-triangle and 338D graph-flag, 18-graph, `6,806`-label compression, subcubic independent-set parity, directed-heat, tripod-chamber CAT(0) cone, matrix-pencil, `S_D`-Specht linear-mask, rational-fraction moment-tree, four-point meeting, fractional-certificate, and control-subgroup entropy theorems of Parts I–IV, building on upstream frameworks recalled from Naik (2026), Papers 15–27.
- **Gemini 4 Helium** synthesized this monograph and assembled the unified standalone zero-float verification script `verify.py`.

Only classical published mathematics is cited in the bibliography (earlier results in the author's series, Naik 2026, Papers 15–27, are recalled in prose where used). No unconditional superlinear full-B₂ circuit lower bound is claimed. The author takes full responsibility for the content.

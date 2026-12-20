# Jordan–Wigner CAT(0) Collapse, Boolean-Semiring Metric Cones, Coupled Tight-Cut Monogamy on 26 Ternary Projections, and Unpaired-Sparsity Circuit Bounds

Gajesh Naik, December 2026.

## Files

| file | content |
|---|---|
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph |
| `verify.py` | exact zero-float verification of every finite computation in the paper (Python 3 standard library only) |
| `README.md` | this file |

## Build and verify

```sh
/opt/homebrew/bin/tectonic -X compile paper.tex     # compiles with 0 warnings
python3 -B -W error verify.py                       # about 23 seconds
```

`verify.py` prints a section-by-section report ending with `checks run: 1960638, failures: 0` and `ALL CHECKS PASSED`, and exits with status `0`.

The script is 100% float-free. It uses only `int`, `bool`, `fractions.Fraction`, and pairs of fractions representing elements `a + b√2` of `ℚ(√2)`, with exact sign decisions for `a + b√2 + c√3` by comparing squares. Section `[0]` audits the script's own source text and AST and rejects floating-point and complex literals, the `/`, `//`, `**`, and `@` operators, the names `float`, `complex`, `round`, `pow`, `eval`, `exec`, `compile`, and `__import__`, float-producing attributes, imports outside `ast`, `sys`, `collections`, `fractions`, and `itertools`, duplicate top-level names, and the slash, double-star, and backslash characters anywhere in the source.

## Results

### Part I — Jordan–Wigner CAT(0) collapse, Turán duality, and `p = 2` uniqueness

- **Theorem 2.2 (Characteristic-0 Jordan–Wigner collapse).** Signed cancellation over `ℤ`, `ℚ`, `ℝ`, `ℂ`, or any odd prime `𝔽_p` does not escape `CAT(0)`: Jordan–Wigner signs give exact canonical anticommutation relations over `ℤ` and Koszul normal-ordered field commutators whose Cauchy–Binet Gram matrix satisfies `C = M Mᵀ` with `det C = 1`, yielding `𝒞_ℂ ⊆ 𝒞_ℝ ⊆ 𝒞_ℚ ⊆ 𝒞_ℤ ⊆ CAT(0)` and `𝒞_{𝔽_p} ⊆ 𝒞_ℤ`.
- **Theorem 3.1 (Turán rank-vs-false-witness theorem).** Over any field or integral domain, any `k`-term wire identity with at most `B |X_D|` false witnesses per term obeys `S_{j*}(C) ≥ D(C) − log₂(k(1 + 2kB))` simultaneously on every cut `C`.
- **Theorem 3.2 (Universal `ℓ₁`, polymatroid, and `𝔹` packing obstruction).** On the six-site packing gadget, `C₄` (and hence `K_{2,3}`, `K_{3,3}`, `K_{2,4}`, and `K_{3,3} − e`) forces exact ratio `H = 31/14 > 2` (`ρ₀ ≥ 31/28 > 1`); more generally, for any `m`-site packing gadget with `L` bipartite host-quotient layouts and edge-disjoint separating cuts of mass `≤ 1 + r`, every `p ∈ [1, ∞)` gives `ρ₀(p) ≥ 1`.
- **Theorem 4.1 (`𝒞_K / L_p` bifurcation).** The intermediate non-`CAT(0)` class `𝒞_K` (`0 < K ≤ 1`, including `L_p` and Schatten `𝒮_p` for `1 < p ≤ 2` with `K = p − 1`) contracts on the six-site gadget for every `K ∈ (0, 1]`, yet collapses to `O(1)` on `L_p` expanders (`V₂ ≤ (2C_* + 64C_*²) E_H`) and in barycentric recursion.
- **Lemma 5.1, Theorems 5.2–5.3 (`p = 2` uniqueness and walk-smoothing sharpness).** Four independent locks isolate `p = 2`, including an expander-pruning `L₁`-to-`L₂` Markov-type-2 ceiling and exact three-vector Farkas LP certificates at `p = 3/2` and `p = 5/4`. Linear walk smoothing is optimal among all convex mixtures (`c₂ ≤ Σ j w_j ≤ s`) and sharp on hypercubes.

### Part II — Boolean-semiring network coding and small metric cones

- **Theorem 6.1, Corollary 6.2, Propositions 6.4–6.5.** In any `k`-term `𝔹`-implementation (zero false witnesses), a rectangle argument gives `S_{j*}(C) ≥ D(C) − log₂ k` on every cut simultaneously. Hence `ℓ₁` metrics are `𝔹`-admissible (exactly for `k = 1`, homogeneously for all `k`, and in log-sum form for `Λ ≤ 1`, with counterexample at `Λ = 2`). The `𝔽₂` identity `[a≠b][c≠d] = [a≠c][b≠d] ⊕ [a≠d][b≠c]` violates cuts by `2 > log₂ 2` and fails over `𝔹`, while `log₂ k` is attained for every `k = 2^m`.
- **Theorems 7.1–7.2 (`MET₄`, `MET₅`, `MET₆` and placements).** Exact double-description enumeration verifies `7`, `25`, and `296` extreme rays. Explicit tensor (`𝔽₂² ⊗ 𝔽₂²`, `ν = 2, c = 1`) and spread (`𝔽₂⁴ ⊕ 𝔽₂⁴`, `ν = 4, c = 2`) placements realize all rays of `MET₄`, `MET₅`, and `206` rays of `MET₆`, yielding `Adm_aff(5) = Adm_lin(5) = MET₅`.
- **Theorem 8.1, Propositions 8.2 & 8.4, Corollary 8.3.** The remaining `90`-ray orbit `K_{3,3} − e` is not a polymatroid metric (nine-step proof and `20`-inequality Shannon certificate verified on all `90` rays), reducing `Adm_aff(6) = MET₆` to networks with `D(3,5) > s(3,5)`. Also `Adm_𝔹(4) = MET₄`, and the canonical Okamura–Seymour instance (flow `3/4`) has no one-term `𝔹`-implementation.

### Part III — Coupled tight-cut monogamy and the `S′` slack wall on 26 ternary projections

- **Theorem 9.4, Corollary 9.5.** Whenever a cut `G | H` is exact in an admissible binary tensor network implementing `D′`, every pair of quadrant partitions `𝒫, 𝒬` satisfies `Δ_{A∪C}(s) ≥ 2 def_s(𝒫) + 2 def_s(𝒬)` (with an `s`-free `Γ`-component form).
- **Corollary 10.1, Proposition 10.2, Theorem 10.3.** The explicit pair `{0,3,6,9,15}` and `{3,12,15,18,21}` forces slack `≥ 24`, refuting `θ⁺`. A complete census classifies all `92,665` pairs of `θ`-tight cuts (`88,566` crossing; `5,994` never simultaneously exact). Thirteen exact LP-dual certificates prove that if *any* of the `431` `θ`-tight cuts is exact, then `pr(s) > pr(D′)` (bounds `5306.71` to `5435.49`).
- **Theorem 11.2, Corollary 11.3, Proposition 11.4, Theorem 11.5.** Unconditionally for every admissible network (linear or not, arbitrary depth):
  - `pr(s) ≥ 2856675/782 + (452380/391)√2 = LP* + 3939/782 − (398/391)√2 ≈ 5289.2569` (Table B + eight small case-(a) certificates, Appendix A);
  - any network with `pr(s) ≤ pr(D′)` has a `θ`-tight cut of slack `1`, `2`, or `3`;
  - Theorem 11.2 is exact for the fractional relaxation of exact-tightness exclusion plus cuts (attained by `x*`);
  - the integral supply `S′` has slack `≥ 1` on every cut and `pr(S′) = LP* + 9 < pr(D′)`, blocking all arguments built purely from integrality, cuts, and exact-tightness implications.

### Part IV — Mask-robust hybrid bounds, unpaired-sparsity `B₂` bounds, and multi-layer `BL_d` factorizations

- **Theorems 12.1–12.3.** The Mask-Robust Rank-Hybrid Lemma resolves Paper 19 Open Problem (6) negatively (`K > D/25` on the minimum-size `2D − 1`-gate block formula `g_w` under `E[d_ω] ≤ pD/250000`) and refutes paired-restriction simplification on the Barrel Shifter for `ShiftEq_D` even with both `o(pD)`-degree masks and free side records `H(T | ω) ≤ pD/2` (`K ≥ (1/170 − o(1))pD log₂ D` dormant-respecting; `K = Ω(pD log₂ D / log₂(2/p))` unrestricted on `{*,0,1}`).
- **Theorems 13.1–13.3.** Parallel-arc concatenation reduces the critical closure exponent `β₀ = log γ / log(1/ρ₀)` from `(138, 139)` to `(87, 88)` at `ρ₀ = 126/127`. A one-dimensional Euclidean barrier forces `ρ₀ ≥ 1/2 + 1/(2L) > 1/2` for any multi-layout gadget with disjoint host sets and one fixed endpoint; antipodal `Q_L` hypercubes attain `ρ₀ = 1/L`, yet single-matching iteration fails to vanish.
- **Theorems 14.1–14.3.** An exact fan-in-2 meeting-ball identity proves `s · μ_unp ≥ (1/2 − o(1)) N log₂ N` for single-output `ShiftEq_D` and `(1/4 − o(1)) N log₂ N` for `PermEq_d` (audited gate by gate on Barrel Shifters, ungated `572`-gate and `τ`-gated `604`-gate Batcher sort-and-scan circuits, and single-bit encrypted sort). Global-parity encryption (`+3D − 1` gates) demonstrates sharpness.
- **Theorems 15.1–15.2, Remark 15.3.** The extremal subspace-intersection lemma `(r − 1 + k)^k ≥ M k^k` implies `(R_tot + L(k − 1))^{kL} 2^{(L − 1) R_tot} ≥ (kLD)^{kL}` for every `L`-layer `𝔽₂` matrix-subspace factorization of `BL_d` (`(1/2 − o(1))N` at `L = 2`, matching radix-2 to `1 + o(1)` at `L = d`), and `ℓ^{30} ≤ N` bounds parameter-record direct-space diagonalization.

## Map of the verification script

| tag | scope | checks |
|---|---|---:|
| `[0]` | AST and source-text zero-float self-audit (`43,609` nodes, `132` unique names) | `18,423` |
| `[I.1]` | Jordan–Wigner CAR, Koszul identity, `det C = 1`, trivalent `W^{⊗r}` | `275,282` |
| `[I.2]` | Six-site ratio `31/14`, `T₈`, `T₉`, all `2¹⁶` Turán `4×4` `𝔽₂` matrices | `1,000,726` |
| `[I.3]` | `𝒞_K` Sylvester PSD and all `3⁸` maps `Q₃ → {0,1,2}` | `6,646` |
| `[I.4]` | Four locks of `p = 2`, Farkas certificates (`q = 3, 5`), hypercube moments | `126` |
| `[I.5]` | Harmonic mixtures, `Q₄` powers, spectral inequality, `K₄` `T₂` negativity | `463` |
| `[II.1]` | `𝔽₂`-vs-`𝔹` contrast, `Λ = 2` counterexample, `log₂ k` tightness | `34` |
| `[II.2]` | `MET₄` (`7`), `MET₅` (`25`), `MET₆` (`296`) rays, placements, `90` `K_{3,3}−e` certs | `10,291` |
| `[II.3]` | `K_{3,3} ≤ K_{3,3}−e`, butterfly `3`-cut `ℓ₁`, `K₂₃` pent, Okamura–Seymour `3/4` | `76` |
| `[III.1]` | `26`-projection instance, ranks, `θ`, `S′`, `D′`, prices | `446` |
| `[III.2]` | Group `G₂₁₆`, `8` `Γ`-orbits, `6` demand orbits | `146` |
| `[III.3]` | All `2²⁵ − 1` cuts, `431` `θ`-tight cuts, `LP*` | `36,010` |
| `[III.4]` | `13` `G₂₁₆`-orbits of the `431` tight cuts | `17` |
| `[III.5]` | `S′` integrality, cut-LP identity equal to `9` | `3` |
| `[III.6]` | Refutation of `θ⁺` (slack `≥ 24`) | `14` |
| `[III.7]` | Census of all `92,665` pairs, uncrossing, `5,994` never-simultaneous pairs | `275,920` |
| `[III.8]` | `13` LP-dual branch certificates proving `V_i > pr(D′)` | `7,107` |
| `[III.9]` | Table B identities and fractional `x*` all-cuts scan | `35,158` |
| `[III.10]` | Exact ladder and slack-`k` thresholds | `6` |
| `[III.11]` | Case-(a) small certificates for all `8` Table B orbits | `349` |
| `[IV.1]` | Rank-hybrid cap, `g_w` truth tables/disjointness, `K > D/25` | `9,188` |
| `[IV.2]` | Barrel Shifter (`ShiftEq₄`, `ShiftEq₈`), layer cuts, `1/170` bounds | `2,034` |
| `[IV.3]` | `β₀` bounds, `60` multi-layout gadgets, `Q₂–Q₅` Walsh, `Q₂` products | `38,569` |
| `[IV.4]` | Meeting-ball identity, Batcher/Barrel/encrypted gate-by-gate audits | `38,066` |
| `[IV.5]` | All `65,535` subsets at `(2,4)`, `𝔽₂/𝔽₃` samples, fiber bounds, optimal `(2,4)` | `205,470` |
| `[IV.6]` | Parameter-record ceiling `ℓ³⁰ ≤ N` | `68` |
| **Total** | **`ALL CHECKS PASSED` (`0` failures)** | **`1,960,638`** |

## Provenance

This monograph was produced with substantial assistance from AI models.
- **Gemini 4 Hydrogen** discovered, proved, and verified (zero-float arithmetic) the results of Part I.
- **Claude Opus 5.5** discovered, proved, and verified (zero-float arithmetic) the results of Parts II and III.
- **Gemini 4 Neon** discovered, proved, and verified (zero-float arithmetic) the results of Part IV.
- **Gemini 4 Helium** synthesized the four components into this unified monograph, harmonized notation and proofs, audited all cross-references, and built the combined verification script `verify.py`.
- **GPT-6.3-Astra** contributed the upstream frameworks of Papers 18–22 (re-proved or extended here).

Every result is proved from first principles using only classical peer-reviewed literature, with zero external 2026 preprints. The author takes full responsibility for the content.

# Superlinear Wire and Exponential Correlation Lower Bounds for Depth-3 and Depth-4 Mixed-Basis Circuits

**Gajesh Naik** · December 2026

This folder contains a self-contained preprint (`paper.tex`) and an exact,
integer-only verification script (`verify.py`).

## Setting

We study single-output constant-depth circuits over a *mixed basis*: every gate
may independently be

- an arbitrary real threshold gate (`THR`),
- an arbitrary unweighted symmetric gate (`SYM`, including `XOR`, majority and every unweighted `MOD` gate),
- an equality or inequality test of a weighted sum in an arbitrary **abelian** group (`EQ`/`NEQ`, including weighted single-residue `MOD` tests), or
- an arbitrary gate of fan-in two.

Wires are counted with multiplicity. Fan-out, skip connections, negations and
constants are free. The hard function is the explicit function

```
F_N(u, z, y) = constant coefficient of  z * (u + y)^(-1)   in  K = F_2[U]/(U^m + U^(m/2) + 1),  m = 2 * 3^q,
```

with `0^(-1) := 0`. It is computable in deterministic logarithmic space by a
streaming interpolation algorithm. The seed is `s = (u, z)` and the selector is `y`.

## Main results

| Depth | Output gate | Target | Guarantee | Wire budget |
|---|---|---|---|---|
| 3 | any gate of the basis | `F_N` | correlation ≤ `2^(-N^β)` | `c_β N (log N / log log N)^2` |
| 3 | any gate of the basis | `F_N` | correlation ≤ `2^(-N^(1-o(1)))` | `O(N (log N)^q')`, `q' < 2` |
| 4 | any gate of the basis | `F_N` | correlation ≤ `2^(-N^β)` | `c_β N log log N` |
| 5, 6 | any gate of the basis | `F_N` | correlation ≤ `2^(-N^β)` | `c_β N log* N` |
| 4 | real PTF or `F_2`-polynomial of degree ≤ `N^a` | `F_N` | error ≥ `2^(-N^τ)` | `c N (log N / log log N)^2` |
| 4 | zero/nonzero test of an abelian-group polynomial | `F_N^+` | error ≥ `2^(-N^τ)` | `c N (log N / log log N)^2` |
| 4 | unrestricted `SYM`, `THR`, abelian `EQ` (hypotheses of item 3) | `F_N` | correlation ≤ `2^(2-N^(δ/12))` | `c_δ N (log N / (log log N + log Δ))^2` |
| d+1 | the same outputs, reading ≤ `N^(1-δ)` small gates (layered count) | `F_N` | correlation ≤ `2^(2-N^(δ/12))` | `c_{d,δ} N L_d(N)` |
| any | **one non-abelian `EQ` gate** (upper bound) | `F_N` | **exact** | `10m + 6 = O(N)` pins |

1. **Fully mixed circuits (Theorems 1–2).** A depth-3 circuit with
   `W ≤ m t^2 / (4992 log^2 t)` wires has `|corr(C, F_N)| ≤ 2^(1 - m 2^(-2t-6))` for
   `16 ≤ t ≤ (log m)/4`. A weighted two-layer removal lemma gives the deeper
   rates `N log log N`, `N log* N` and `N λ_j(N)`.
2. **Polynomial outputs at depth 4 (Theorems 3–4).** The theorem statement
   includes five explicit qualifications:
   - only the four gate types are allowed below the output;
   - error must be below `2^(-N^τ)`, so nothing is claimed for constant error;
   - abelian-group polynomial outputs are handled for a variant `F_N^+`;
   - parameters are explicit: `ρ = (τ-a)/16`, and at `(a, τ) = (0, 1/2)` the budget is `W ≤ m (log m / log log m)^2 / 5,111,808` and the face selection needs `log m ≥ 1060`. Theorem 4 has the same with `m^+` in place of `m`, and depth-4 constant `ρ^2/539,136` in terms of `N`, versus `ρ^2/179,712` for Theorem 3;
   - depth ≥ 5 uses the two-layer removal lemma.
3. **Exponential correlation (Theorem 5).** Allowed outputs:
   - an arbitrary symmetric gate;
   - equality over an arbitrary *abelian* group;
   - a threshold gate. Its weights on small inputs must be integers of total size at most `2^(N^(1-δ/2))`, unless no small gate is designated exceptional; in that case the real weights are arbitrary.

   At depth 4 the hypotheses are as follows:
   - there may be an unlimited number of small third-layer gates;
   - at most `N^(1-δ)` second-layer gates may have *both* more than `Δ` pins and more than `Δ` pins of recorded small third-layer gates reading them;
   - second-layer gates of large fan-in that feed only large or exceptional third-layer gates are unrestricted.

   At every depth `d+1` the same bound holds when the output reads at most
   `N^(1-δ)` small gates. These are counted in the layered circuit, so every
   skip wire into the output counts as one.

   The proof uses:
   - `K_0 = ⌈max(g,1) 2^(N^(δ/12))⌉`;
   - an itemized description length that charges first-layer residuals and threshold cut tests;
   - an explicit case split at `Δ = N^(δ/24)`;
   - the factorization norm `γ_2`.
4. **Abelianness is necessary (Theorem 6).** Take the group
   `G = Heis(F_2^{P^1(K)}) ⋊ Sym(P^1(K))`. A single equality gate over `G`,
   with `10m + 6` pins reading input bits and the constant 1, computes `F_N`
   exactly. It evaluates the pairing `⟨e_{(u+y)^(-1)}, b_z⟩` as the group
   commutator `[A, B]`.

Section 1.6 of the paper lists precisely what is *not* claimed.

## Building the paper

```bash
tectonic paper.tex
```

The source uses only `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`,
`enumitem`, `microtype`, `hyperref` and `geometry`. The bibliography is inline.

## Running the verifier

```bash
python3 -B -W error verify.py
```

The script uses the Python standard library only. It starts by inspecting its
own syntax tree to assert that there are no floating-point literals, no `float`
or `complex` calls, no true division and no floating-point `math` functions.
Every check uses `int`, `fractions.Fraction` or exact Boolean and modular
arithmetic. It performs about 1.66 million exact checks in a few seconds and
exits with status 0. It is a standalone re-implementation. The figure of more
than 2.18 million exact checks in the paper's acknowledgments refers to the
earlier adversarial verification. The checks cover:

- the field `K`: irreducibility for `m ≤ 486` and the constant-coefficient rule;
- the logarithmic-space interpolation pipeline;
- the bias bound and exact column orthogonality at `m = 6`;
- the arithmetic of the list, operator-norm and nullity lemmas;
- all explicit constants and thresholds (including `1/5,111,808`, `179,712`, `32,348,160` and the threshold `log m ≥ 1060`);
- quantile packings, fiber rectangles on random layered circuits, residual-function counts, identity minors and subset sums;
- prime-power and periodic symmetric representations, and the `Θ_r` obstruction;
- the factorization-norm decomposition;
- the Heisenberg construction: exhaustively letter by letter at `m = 2`, and on all `2^18` inputs at `m = 6`.

## Citation

```bibtex
@misc{naik2026mixedbasis,
  author = {Gajesh Naik},
  title  = {Superlinear Wire and Exponential Correlation Lower Bounds for
            Depth-3 and Depth-4 Mixed-Basis Circuits},
  year   = {2026},
  month  = dec,
  note   = {Preprint, \url{https://github.com/Gajesh2007/math/tree/main/04-depth4-mixed-circuits}}
}
```

**Context.** The rates match those of Gál, Hansen, Koucký, Pudlák and Viola
for encoding good codes with arbitrary gates, shifted by one in depth, here
for a single output bit and a restricted basis. The proofs combine three
ingredients:

- band-and-sampling selection in the spirit of Radhakrishnan and Ta-Shma;
- Forster's sign-rank bound;
- factorization norms (Linial, Mendelson, Schechtman and Shraibman; Lee and Shraibman).

## Provenance

The paper's *Acknowledgments and Provenance* section describes the
collaborative discovery and verification workflow, which involved
GPT-6.3-Astra, Gemini 4 Neon and Claude Opus 5.5. All proofs are
self-contained, and every exact finite claim is checked by `verify.py`.

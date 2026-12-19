# Expanding Signed Cubic Bipartite Graphs with Logarithmic Sign Girth, Linear 2-Torsion Excess, and Residual-Chain Rank Non-Uniqueness over Free Group Rings

**Author:** Gajesh Naik · **Date:** December 2026

The paper is unconditional. It uses only linear algebra over finite fields, spectral graph
theory, integer Smith normal forms and group rings. All proofs are self-contained.

## Setting

A *signed pair* is a pair `(A_0, A_1)` of 0/1 matrices with disjoint supports. Write
`A_± = A_0 ± A_1` and let `L_B = [[A_0, A_1], [A_1, A_0]]` be the coefficient matrix of the
signed double cover. The rank asymmetry over a field `K` is

```
Δ_K = rk_K L_B − 2 rk_K A_+ .
```

The *odd-sign girth* `g_sign` is the length of the shortest cycle whose sign is odd. Earlier
work left two obstructions:

- in characteristic 0, `|Δ_Q| ≤ 32 n ln(D+1) / ln g_sign`;
- in every characteristic, `Δ` vanishes for hyperfinite families.

Over `F_2` these leave open whether linear asymmetry can coexist with growing odd-sign girth.
By the unimodular identity `Δ_F2 = Δ_Q + 2τ_2(A_+) − τ_2(L_B)`, linear asymmetry over `F_2`
is the same thing as a linear *pure 2-torsion excess*.

## Main results

**Theorem A (expanding cubic graphs with linear pure 2-torsion excess).** There is an
infinite family of square signed pairs of order `N → ∞` with these properties:

- **Graph.** The incidence graph `G` of `A_+` is a simple connected cubic bipartite graph.
- **Expansion.** `G` and its signed double cover are uniform edge expanders, and therefore
  uniform spectral expanders.
- **Sign girth.** `g_sign = Θ(log N)`, which is optimal for expanding double covers.
- **Exact 2-adic Smith forms.** `A_+`, `A_−` and `L_B` are nonsingular. The 2-adic
  valuations of their Smith invariant factors are exactly:

  | matrix        | 2-adic Smith list   |
  |---------------|---------------------|
  | `A_+`, `A_−`  | `0^(N−k) 1^k`       |
  | `L_B`         | `0^(2N−k) 2^k`      |

  Here `k = Ω(N)`.
- **Asymmetry.** It follows that `Δ_Q = 0` and `Δ_F2 = 2τ_2(A_+) − τ_2(L_B) = k = Ω(N)`.
  The pair is rigid, and both binary kernels have linear minimum distance.

**Theorem B (two nested residual chains, different rank limits).** Let `Γ` be a free group of
rank `|J| − 1 ≥ 4,718,521`. There is one fixed binary matrix `𝔅` over `F_2[Γ]`, of size
`32|J| × 64(|J| − u)` with `u = 2,359,261`, built from products of 36 determinant factors. There
are also two strictly descending chains of finite-index normal subgroups

```
Γ = N_0 > N_1 > N_2 > ...    and    Γ = N'_0 > N'_1 > N'_2 > ...
```

with `⋂ N_i = ⋂ N'_i = {1}`. Along each chain the normalized ranks converge, and the two
limits differ by at least `32 · 2^−41 = 2^−36`:

- along the second chain the limit is the full row rank `32|J|`;
- along the first chain every rank is at most `32|J| − 2^−36`.

**Corollary.** Parts (2) and (3) of the positive-characteristic Lück approximation conjecture
of Jaikin-Zapirain and Souza (Conjecture 2 of their paper) fail for finitely generated free
groups over `F_2`. Part (2) says the limit does not depend on the chain; part (3) says the
limit equals the rank over the universal division ring. Both chains are genuinely nested, and
the paper explains why this is strictly stronger than using non-nested residual sequences.
This is consistent with the positive pro-p theorem of Jaikin-Zapirain and Souza: their chains
have finite p-group quotients, whereas beyond the first stage no quotient in either chain here
is a 2-group.

## Key ingredients and constants

| quantity | value |
|---|---|
| matching parameters | `h = 16`, `q = 2^32` |
| good labels with nonzero half interpolants | `|J_0| ≥ q/4 − 2(2^16 − 1) = 1,073,610,754` |
| local Reed–Solomon degree (`ℓ = 32`, Theorem A) | `d = 32(2^16 − 1)`, `4d + 2 = 8,388,482` |
| local Reed–Solomon degree (`ℓ = 36`, Theorem B) | `d = 2,359,260`, `u = d + 1`, `4d + 2 = 9,437,042` |
| dimension lemma (all `r ≥ 30`, `Q = 2^r`) | `dim ≥ Q^2 / 2^20` on `F_Q^2 \ {0}` |
| Tanner code at the marked label (`Q ≥ 2^41`) | `dim ≥ Q^4 / 2^41` |
| uniform stage bound along the first chain | normalized nullity `≥ 2^−41` |
| cyclic `2^j` decoration along the second chain | normalized nullity `≤ u / 2^j` |
| rank gap / crossover index | `2^−36`; the bound separates for all `j ≥ 63` |
| cubic gadget `T` (6×6) | `det T = 5`, cofactor `(1,1) = 4` |

The construction has four parts:

1. **Determinant products.** Products of Frobenius-shifted determinants over `F_Q`, with
   `Q = 2^r`. The proof of independence uses an initial-coefficient formula, a mod-2/mod-3
   bit-pair partition (`e_t = 5t`, total degree `15(M − 1)`) and Frobenius shifts.
2. **Polynomial matchings and a Tanner code.** Polynomial matchings over `F_{2^32}` give a
   Tanner code whose weighted Reed–Solomon local codes are self-orthogonal for one common
   diagonal form.
3. **Random reductions.** Random steps force rigidity, linear distance and expansion, while
   keeping logarithmic odd-sign girth.
4. **Exact Smith factors.** An `F_4`-lift modulo 4, an integer-safe degree reduction and an
   explicit cubic gadget fix the Smith factors exactly.

Theorem B reuses the same local codes over a free group ring. It adds an interpolation lemma
with auxiliary columns, which avoids any cumulative loss between stages, and a cyclic 2-power
decoration that is bounded by a determinant degree over a discrete valuation ring.

## Files

| file | contents |
|---|---|
| `paper.tex` | LaTeX source (standard packages, inline bibliography) |
| `paper.pdf` | compiled paper |
| `verify.py` | exact, floating-point-free verification script (Python 3 standard library only) |

## Build

```
tectonic -X compile paper.tex
```

## Verify

```
python3 -B -W error verify.py
```

The script exits with status 0 exactly when all 186 checks pass, and it runs in about one
second.

**Zero-float policy.** Before doing anything else, the script audits its own source. It
rejects float or complex literals, true division, negative exponents, `float`, `complex`,
`round`, `pow`, and floating-point modules or format specifiers. Planted negative controls
confirm that the audit actually fires.

**What it checks:**

- all parameter arithmetic, including every inequality of the dimension lemma for
  `30 ≤ r ≤ 4000`;
- the bit-pair partition and the unitriangular minors;
- the initial-coefficient formula and the Frobenius shift identity, symbolically in
  `F_16[z,x,y]`;
- polynomial matchings, half interpolants, determinant identities and common weights, on a
  complete instance with `h = 4`;
- nonbacktracking products;
- kernel-pairing, switching, extraction, insertion and forcing lemmas;
- 2-adic Smith tools;
- the auxiliary interpolation lemma;
- group-ring kernels, the coset formula and the cyclic decoration bound;
- the gadget `T`;
- the counting constants of the random reductions (`3^5 · 4^6 < 2^20`,
  `6 · 48^4 < 2^25`, binomial and short-cycle estimates) and the expansion algebra;
- the facts behind the comparison with the pro-p theorem: 2-subgroups of `GL_2(F_Q)` have
  exponent 2, and a commutator of two generators acts non-scalarly.

**End-to-end instance.** The script also runs the full exact Smith pipeline on the smallest
rigid pair. The result is a connected cubic signed pair with these values:

| quantity | value |
|---|---|
| order | `N = 5096` |
| Smith list of `A_±` | `0^5092 1^4` |
| Smith list of `L_B` | `0^10188 2^4` |
| `Δ_F2` | `4` |
| odd-sign girth | `60` |

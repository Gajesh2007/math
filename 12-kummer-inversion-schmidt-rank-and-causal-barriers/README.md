# Kummer Cubic-Tower Field Inversion, Exponential Operator-Schmidt Rank, Level-2 Super-Logarithmic Bounds, and Four Barriers to White-Box Causal Compilation

*Gajesh Naik, December 2026*

This paper studies the Boolean circuit complexity of inversion in the cubic tower of fields
`K_j = F_2[U]/(U^{2·3^j} + U^{3^j} + 1)` (`n = 2·3^j`), and of the single-bit inversion function
`B_N(x, z) = ℓ(z·x^{-1})` on `N = 2n` bits. It also proves structural barriers to super-logarithmic
lower bounds for such functions in the full binary basis `B_2`. Every proof is complete and
self-contained, and every finite claim is checked by an exact, float-free verifier.

## Main results

1. **Kummer cubic-tower inversion.** A norm/adjugate self-reduction `K_j → K_{j-1}` needs no
   basis-change gates. Its Frobenius maps cost at most `n/2` XOR gates in depth one, and it handles
   `J(0) = 0` without special cases. It gives `I(n) ≤ (9/2)·M̄(n) + 4n` for every regular
   multiplication bound, so `B_N` has circuits of size `O(N log N log log N)` and depth `O(log² N)`.
   This removes the `log N` factor of half-gcd inversion. Multiplication circuits of size
   `O(n log n)` would give `O(N log N)`; that bound is stated conditionally.
2. **Hua equivalence and transposition.** The characteristic-2 identity
   `xy = ((x^{1/2} + y^{-1})^{-1} + x^{-1/2})^{-1} + x^{1/2}` gives `M ≤ 4I + 11n`. Its exceptional
   set is handled exactly (190 exceptional pairs on `F_64`). Together with `I(n) ≥ n`, this gives
   `M ≤ 15·I`, so `I(n) = Θ(M_{F_2}(n))` for regular multiplication bounds. Every circuit for `B_N`
   that is linear in `z` has at least `M/8 − 13n/8 − 1 ≥ M/12 − O(n)` gates, where `M` is
   multiplication in `K_j`. In terms of polynomial multiplication, that is at least
   `M_{F_2}(n)/24 − O(n)`.
3. **Iterated, batched and multi-point inversion.** Iterated Möbius maps via `GL_2`
   associativity, Montgomery batch inversion, and multi-point Cauchy sums in
   `O(N log² N log log N)`.
4. **Operator-Schmidt rank versus fast convolution.**
   - For every `n` and every direct sum `F_{2^n} = V_A ⊕ V_B` with `dim V_B = b ≤ dim V_A`, the map
     `(u_A, u_B) ↦ J(u_A + u_B)` has full column rank `2^b`.
   - On `F_64`, the kernel `ℓ((xy+1)^{-1})` has operator-Schmidt rank 60 to 63 (out of 64) on all ten
     balanced bit cuts (62 at the standard cut). For comparison, the Hamming twist `I + B_2` has
     rank 3 there (a factor of 20), and a second degree-2 tensor twist has rank 4 (a factor of 15).
   - The same kernel is a cyclic convolution over `Z_63`, and the additive kernel `ℓ((x+y)^{-1})` is
     computed exactly by an integer Walsh–Hadamard transform.
   - Corrected accounting: at label length `ℓ = Θ(J/T²)` with `T = Θ(log J)` stages, the
     convolution bound is `Θ(NJ)`, not `O(NJ/log J)`.
5. **Level-2 subspace-flow bounds.** A three-line radial integration argument shows that every
   full-rank operator forces multi-scale overheads `Ω(√(log log N))` with square-root charges
   (`r = 1/2`) and `Ω(log log N)` with linear charges (`r = 1`).
6. **Refuting XOR-invariant and `GL_n(F_2)`-invariant formula potentials.** Explicit read-once and
   read-twice formulas defeat each of these potentials: second-order influences, Gowers
   `U²`/`U³` norms, polar rank, Hessian and derivative spans, AND-gate shrinkage, and balanced cut
   rank.
7. **Four barriers to white-box causal compilation.**
   - Wall 1: one AND gate raises the cut rank of all ten balanced cuts of `F_2^6` at once. So
     every gate-sound additive multi-scale rank potential has total weight at most 1 and never
     exceeds its largest scale. When the scales are at most `2N`, the ceiling is linear.
   - Wall 2: sparse expanders and depth-one saturation pad any circuit to `Ω(n)` mixed gates on
     every balanced cut at cost `+7n`.
   - Wall 3: linear-size cut-rank, control-projection and exterior-price spoofing.
   - Wall 4: the chasm between unit-cost wires and subtransform charges.

## Files

| File | Contents |
| --- | --- |
| `paper.tex` | The paper (self-contained LaTeX, inline bibliography). |
| `verify.py` | Exact verifier: Python 3 standard library only, integer/rational/finite-field arithmetic, no floats. |

## Build the paper

```sh
tectonic -X compile paper.tex
```

## Run the verifier

```sh
python3 -B -W error verify.py
```

Ten suites (`[S0]`–`[S9]`) run in about one second, and the script exits with status 0. Before
running, `[S0]` parses the script's own source and confirms that it contains no float literals, no
`float`/`complex` calls, no true division, and no non-stdlib imports. The other suites check the
tower and Frobenius costs, the Kummer self-reduction on all of `F_64`, the Hua exceptional set,
transposition, Möbius/Montgomery/Cauchy, the full Schmidt-rank census, the convolution circuits
and corrected accounting, the Level-2 inequalities, the potential refutations, and the four-wall
constructions.

## Provenance

The paper's *Acknowledgments and Provenance* section describes the AI-assisted workflow of
discovery, formalization and independent adversarial verification behind these results.

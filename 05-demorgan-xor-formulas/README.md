# Quadratic-Scale Lower Bounds and Sharp Small-Formula Bounds for De Morgan Formulas over Affine Parities

**Gajesh Naik** (December 2026)

This paper studies De Morgan formulas whose leaves are arbitrary affine functions `<v, y> + c` over GF(2) (the class DM∘⊕). Size is the number of leaves, and `L_⊕(f)` is the minimum size of such a formula for `f`. The paper is self-contained. Every finite computation and exact inequality in it is re-checked by `verify.py`.

## Main results

### Part I: a quadratic-scale lower bound

- **Walk approximation.** Let F be a De Morgan formula with `s` leaf occurrences, whose leaf signs have Fourier l1-norm at most `B`. Then for every `0 < eta <= 1` the sign `(-1)^F` has an `eta`-approximant `p` with
  - `||p||_A <= 1 + 2 (B K_s)^T`,
  - `K_s = 1 + 2 ceil(log(s+1))`,
  - `T = ceil((2/eta) sqrt(1 + 4s/eta))`.

  The proof uses a walk of two reflections on the edge space of a series-parallel resistor network. The key points are:
  - the conjugate operator `R~ = Delta^{-1} R Delta` (with `R^2 = I`) is used in exact rational coordinates;
  - every subtree cut has rank one;
  - a Collatz–Wielandt certificate gives `|| |R| || <= K_s`.
- **Iterated-logarithm refinement.** A one-variable formal-series argument (`81/17 < 5`) is iterated at a doubly logarithmic size cutoff. This gives `log(2 + ||p||_A) <= sqrt(s) log(2B) C_eta^(1 + log* s)`.
- **Main lower bound.** Two explicit LOGSPACE functions need size `s >= N^2 2^(-O(1 + log* N))` in DM∘⊕, even to reach a constant correlation. They are the inner product and an explicit field-evaluation function `G_N`. A second bound is `s = Omega(N^2/(log log N)^2)`.
- **Extensions.** The bound extends to:
  - leaves of bounded Fourier norm;
  - a few arbitrary gates;
  - binary formulas whose XOR subtrees contain few nonlinear gates (sign norm at most `2^t`).

### Part II: sharp bounds for small inner products

- `L_⊕(IP_1) = 2` and `L_⊕(IP_2) = 6`. With literal or block-local leaves, `IP_2` needs 8 leaves.
- `10 <= L_⊕(IP_3) <= 12`.
  - The upper bound is a 12-leaf formula built from an isometry `M` in `O+(6,2)`.
  - The lower bound is an exact induction over all 106 alternating AND/OR topologies with at most six leaves (OEIS A000669).
  - Its inputs are the 126 hyperplanes (63 of each type), the 2,604 four-flats, and the exact covering numbers `[0,0,8,12,18,27]` (zeros) and `[0,0,0,4,6]` (ones).
  - The final contradiction is `8 + 27 = 35 < 36`.
- `L_⊕(IP_4) <= 23` (via two isometries in `O+(8,2)`) and `L_⊕(IP_5) <= 36`.
- For every `t >= 0`, `L_⊕(IP_m) <= (4/3) m^2` for `m = 3·2^t`, and `L_⊕(IP_m) <= (23/16) m^2` for `m = 4·2^t`. The naive constant is 2.
- **Parity Karchmer–Wigderson rectangles.**
  - For the bent gadget `IP_m`, the largest separating rectangle covers a fraction `2^(m-1)(2^(m-1)+1)/(4^m - 1)` of all pairs, which tends to `1/4`.
  - An exhaustive census covers all 254 compositions `X o IP_2` and all 4,095 parities.
  - A gadget-local parity is strictly best for 244 outer functions, and local and cross-gadget parities tie for 8.
  - For exactly two outer functions, `EXACTLY_1` and its negation, every best parity is cross-gadget. The rectangle sizes are `1,091,328` vs `1,074,560`, a ratio of `8526/8395`.
  - The cause is that the first derivative `(1-p)(1-3p)` nearly vanishes at the gadget bias `p = 3/8`.

## Files

| File | Contents |
|------|----------|
| `paper.tex` | The paper (standard LaTeX packages only, inline bibliography) |
| `verify.py` | Exact, zero-float verifier (Python standard library only) |
| `README.md` | This file |

## Build and verify

```sh
tectonic paper.tex
python3 -B -W error verify.py
```

`verify.py` uses only integers, `fractions.Fraction` and GF(2) bit operations. At start-up it parses its own source and refuses to run if it finds a float literal, a true division, or a call to `float()`, `round()`, `pow()` or a floating-point library function.

It runs in a few seconds, performs more than 21,000 exact checks, prints `ALL ... CHECKS PASSED`, and exits with status 0 exactly when every check passes.

## Context

Related work:
- **Classical bounds.** Khrapchenko, Nechiporuk, and the shrinkage line Andreev–Håstad–Tal.
- **Quantum-walk / span-program approximation of AND-OR formulas.** Farhi–Goldstone–Gutmann; Ambainis–Childs–Reichardt–Špalek–Zhang; Reichardt.
- **Bipartite inner product.** Tal's quadratic lower bound for bipartite formulas computing inner product.
- **Low-communication leaf gates.** Kabanets–Koroth–Lu–Myrisiotis–Oliveira on De Morgan formulas with low-communication leaf gates.

The present proof of Part I needs no quantum algorithm and no span-program spectral theorem.

## Citation

```bibtex
@misc{naik2026demorganxor,
  author = {Gajesh Naik},
  title  = {Quadratic-Scale Lower Bounds and Sharp Small-Formula Bounds for
            De Morgan Formulas over Affine Parities},
  year   = {2026},
  month  = dec,
  note   = {Preprint, folder 05-demorgan-xor-formulas of https://github.com/Gajesh2007/math}
}
```

## Provenance

The results were obtained in a collaborative workflow with AI models:
- GPT-6.3-Astra discovered the conjugate-walk lower bound.
- Gemini 4 Neon found the small inner-product formulas, the `IP_3` topology induction and the census.
- Claude Opus 5.5 did the cold-start adversarial verification.

See the section *Acknowledgments and Provenance* of the paper.

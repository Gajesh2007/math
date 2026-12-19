# Breaking the 10/3 Barrier on PG(2,3) and Exponential (1309/1000)^D Projective Fittings for Arbitrary Characteristic-Two Sylvester Ranks

**Author:** Gajesh Naik (December 2026)

A *fitting* of the finite projective space PG(D,3) is a block matrix indexed by hyperplanes and points. Its block is zero at every incidence and invertible at every non-incidence. This paper bounds the smallest possible rank of a fitting, divided by the block size `r`, over every ring of characteristic two. Rank is measured by an arbitrary normalized Sylvester matrix rank function `rho`. This covers:

- all fields and division rings of characteristic two;
- all rank functions on von Neumann regular F2-algebras;
- generalized fittings with rectangular blocks, where incident blocks have rank zero and opposite blocks have mean rank `r > 0`.

## Main results

| Result | Statement |
|---|---|
| **Theorem A** (the plane) | `rho(M) >= (25277/7583) r = (10/3 + 1/22749) r` for every characteristic-two Sylvester rank, every block size and every value of the unselected eigenspace dimension `m >= 0`. The weaker variant with constant 12 in one input gives `27197/8159 = 10/3 + 1/24477`. |
| **Theorem B** (block size six) | Over any field of characteristic two, every fitting of PG(2,3) with 6x6 blocks has rank at least 21. Over any field containing F4, in particular over the algebraic closure of F2, rank 21 is attained. So the minimum is exactly 21. |
| **Theorem C** (compression and products) | Rectangular blocks with a positive lower bound `mu` on opposite ranks give `rho(M) >= c(P) mu`. For product patterns, `c(P x Q) >= c(P) c(Q)`. |
| **Theorem D** (projective three-space) | `rho(M) >= (16004/3265) r > 4.90168 r`. The signed incidence matrix satisfies `Q Q^T = 27 I_40` and `N N^T = 9 I + 18 J`. |
| **Theorem E** (all dimensions) | `rho(M) >= (1309/1000)^D r` for every `D >= 1`, and `rho(M) >= (329/250)^D r` for `D = floor(19 * 2^k / 10)`. |
| **Corollary F** | `rho(M) >= (D - 2 + 25277/7583) r > (D + 1) r` for every `D >= 2`. |

### Proof methods

- **Theorem A.** The proof is an exact nonnegative combination of twelve geometric inequalities. Each inequality is proved from first principles using a calculus of positive primitive dimensions for Sylvester ranks. The calculus consists of:
  - the dimension formula `k - rho[A B] + rho(B)`;
  - exact inclusions on admissible modules;
  - duality via `rho^op(C) = rho(C^T)`;
  - the central F4 extension `nu = (rho o phi)/2`.
- **Theorem D.** The proof eliminates nine inequalities.
- **Theorem E.** The proof combines a triangular binary mask on integer-lifted words with two further arguments:
  - exact integer polynomial arithmetic for `1 <= D <= 4095`;
  - an exponentially tilted local limit estimate with 86 rational interval certificates for `D >= 4096`.

## Files

- `paper.tex` contains the complete, self-contained monograph, and `paper.pdf` is the compiled version.
- `verify.py` is an exact, floating-point-free verifier that uses only the Python standard library. It starts with an AST audit that rejects float literals, true division and floating-point `math` calls. It then checks every finite computation, certificate and rational inequality used in the paper.

## Build and verify

```sh
tectonic -X compile paper.tex
python3 -B -W error verify.py
```

The verifier finishes in a few seconds and prints `ALL CHECKS PASSED`.

# Superlinear Lower Bounds and Sharp Barriers for Square-Zero Polynomial Systems, Depth-Free Bilinear Circuits, and Formulas over Small Parities

**Author:** Gajesh Naik · **Date:** December 2026

This folder contains a self-contained paper (`paper.tex`) and an exact verifier (`verify.py`). The paper proves lower bounds, matching upper bounds and barriers for three restricted models of Boolean computation over GF(2).

## Main results

**Square-zero ideals at bounded AND-depth (Sections 3–4)**
- *Tight bound.* For every logspace schedule `d = d(N)` with `D = 2^d = o(N)`, an explicit language in L requires and admits `Θ(N²/D)` binary gates at AND-depth `d`.
  - Only bottom AND gates are counted; affine gates are free.
  - The bound holds on affine restrictions of codimension `⌊N/131072⌋`, under perturbations of degree `< D`, and after arbitrary nonlinear prefixes within the same budget.
- *Schedules.* The bound gives `Θ(N^{3/2})`, `Θ(N^{1+1/96})` and `Θ(N log⁶ N)` at AND-depths `½ log₂ N`, `(95/96) log₂ N` and `log₂ N − 6 log₂ log₂ N`.
- *Large prefixes.* A variant tolerates prefixes and restrictions of size `βN` for any fixed `β < 1/5`.

**Where square-zero counting stops (Section 5)**
- A universal dictionary of `O(N²/D)` products of affine forms serves every function of degree `≤ D`. This collapses to `O(N)` at `D = Θ(N)`. Conversely, any such dictionary needs `N²/(6D)` members.
- A forest of at most `N − 1` AND gates passes every homogeneous square-zero ideal test at AND-depth `⌊log₂ N⌋ + 1`.
- An explicit linear-size function in L has binary rank `2^{Ω(N)}` on every large rectangle, even after perturbation.

**Depth-free bounds with data multipliers; separators (Sections 6–7)**
- *Data multipliers.* For circuits analysed through control coefficients, there is a tradeoff in which every product term may carry an arbitrary data multiplier of unbounded degree. It needs no assumption on depth, fan-out or separators.
  - It gives `Ω(N^{4/3})` and `Ω(N²)` under constant per-gate decomposition budgets.
  - Feature/tap presentations need `Ω(N^{2−2/t})` gates.
- *Separators.* Circuits of unbounded internal degree whose gate graph has hereditary separators need `Ω(N log² N)` gates for sparse wiring and `Ω(N log N)` with dense affine pin offsets.

**Formulas over small parities (Section 8)**
- *De Morgan formulas.* De Morgan formulas over parities of weight `≤ w` need `Ω_ε(N^{3−ε}/w^{2−ε/2})` leaves for Andreev's function. This is beyond `N²` whenever `w ≤ N^{1/2−δ}` with `ε < δ`.
- *Bounded XOR-depth.* Full-basis formulas with at most `r` XOR/XNOR gates on every root-to-leaf path need `Ω_ε(N^{3−ε}/2^r)` leaves. This is superquadratic for `r ≤ (1−δ) log₂ N`.
- *Threshold formulas.* Threshold formulas of arbitrary depth and fan-in over parities of weight `w` need `Ω(N²/(w log² N))` leaves.
  - The proof uses a corrected count of unbounded fan-in threshold formulas: at most `2^{S(3L+6)}` functions of size `S`.
  - The count eliminates unary gates and uses `16^S` tree shapes, because little Schröder numbers exceed `4^S` for `S ≥ 19`.
  - The bound is tight up to `O(log² N)` at `w = Θ(N/log N)`.
- *Transfer.* Any lower bound for threshold formulas over literals transfers to parities of weight `w` at a cost of a factor `6 w^{log₃ 6}`.

## Building the paper

```sh
tectonic -X compile paper.tex
```

The source uses only standard packages and an inline bibliography.

## Running the verifier

```sh
python3 -B -W error verify.py
```

`verify.py` uses only the Python 3 standard library and finishes in about two seconds.
- It checks the finite and numerical claims of the paper: inequalities between explicit constants, algebraic identities, explicit witnesses and exhaustive finite instances.
- It uses only exact integer, rational (`fractions.Fraction`) and finite-field arithmetic.
- Before any check runs, an AST self-check rejects float literals, `float()` calls, true division and floating-point `math` functions.
- It exits with status 0 and prints `ALL ... CHECKS PASSED` on success.

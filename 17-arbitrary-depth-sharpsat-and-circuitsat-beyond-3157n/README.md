# Arbitrary-Depth Polynomial-Space Exact `#SAT` up to 1.406678995·n Nonaffine Gates and Full-B₂ `CircuitSAT` Past 3.103·n and 3.157·n

**Gajesh Naik**, December 2026.

A self-contained monograph on exact exponential algorithms for Boolean circuits.
Part I removes every depth restriction from polynomial-space exact counting
parameterized by the number of nonaffine gates. Part II pushes deterministic
polynomial-space satisfiability over the full binary basis `B₂` past `3.103·n`
(as a fixed-wire compiler) and past `3.157·n` (as a decision algorithm). Every
proof is given in full; nothing is deferred to external notes.

## Main results

**Theorem A (arbitrary-depth exact counting).** Let `ρ > 1` be the real root of
`X³ = X² + 1`, `a = log₂ρ` and `b = 2a/(1+a)`. Every acyclic circuit with `n`
inputs, description size `s`, `M` nonaffine fan-in-two gates and *any* number of
affine (`XOR`/`XNOR`) gates — of arbitrary depth, fan-in and sharing — has its
satisfying assignments counted exactly by a deterministic algorithm in time
`2^min(n, bM) · poly(s+n)` and space `poly(s+n)`, where

```
710894243492/10^12 < b < 710894243493/10^12,
1406678995/10^9 < 1/b < 1406678996/10^9.
```

So exact deterministic polynomial-space counting beats `2ⁿ` whenever
`M < 1.406678995·n`, with no bound on the `AND`-depth.

**Theorem A′ (conditional sharpening).** With `b₁ = 346009/500000`,
`k = ⌈b₁M⌉` and `m = M − k`: if `m = 0` or the suffix demand map of the last `m`
nonaffine gates has rank `R ≥ (99/100)m`, the same counting problem is solved in
time `2^min(n, b₁M) · poly(s+n)` and polynomial space — an exponential
saving whenever `M ≤ 1.445·n`. The rank hypothesis is a genuine extra
assumption and is stated as such.

**Theorem B (fixed-wire compiler).** For every constant `c < 1291/416 ≈ 3.10337`
there are `ε_c > 0` and a deterministic polynomial-time algorithm mapping every
`n`-input `B₂`-circuit of size at most `cn` to an equisatisfiable circuit of
polynomial size with at most `⌊(1−ε_c)n⌋` inputs, from whose witnesses a witness
of the original is recovered in polynomial time.

**Theorem C (decision).** For every constant

```
c < (1236 + 55·1406678995/10^9)/416 = 52534693789/16640000000 ≈ 3.15713
```

satisfiability of `n`-input `B₂`-circuits of size at most `cn` is decidable
deterministically in polynomial space and time `2^(1−ε_c)n · poly(n)`.

## Exact constants

| object | value |
| --- | --- |
| prices `(D, A, E, T)` | `(361, 251, 55, 1236)` |
| potential | `H = s + eX − aL`, `(a, e, τ) = (A, E, T)/D` |
| price identities | `D − A = 2E = 110`, `2T = 6D + A + E`, `4T = 13D + A` |
| derived | `q = 12`, `d₀ = 37`, `p = 165/2`, `b₀ = 110`, `4D − T = 208` |
| tilted measure | `m = 200000`, `Λ = 4m²`, `P = 4CΛ`, `R = 1 + 1/P`, `S = 1 + Λ/P²` |
| potential function | `Φ = 2ⁿ R^(DH − Tn) S^n`, mass `2^(−d) R^(Td−h) S^(−d)` |
| composite surpluses | `F₂, F₃, F₄, F₅ = 30, 2, 0, 5` |
| compiler threshold | `1291/416` |
| decision threshold | `52534693789/16640000000` |
| counting rate | `b = 2log₂ρ/(1 + log₂ρ)`, `ρ³ = ρ² + 1` |

## Build

```
tectonic -X compile paper.tex
```

## Verify

```
python3 -B -W error verify.py
```

`verify.py` is standalone (Python 3 standard library only: `fractions`, `ast`,
`sys`, `time`) and contains **no floating-point arithmetic at all**: it parses
its own source first and rejects float and complex literals, true division,
negative exponents and the names of floating-point modules and functions.
Randomness comes from a fixed integer linear congruential generator, so runs are
reproducible. It performs about 20,900 exact checks in roughly four seconds:

* **A** — the bracket `ρ₋ < ρ < ρ₊`, certified rational series bounds for
  `ln 2`, `ln ρ±` and `ln u`, the brackets for `b` and `1/b`, `μb < 1 − 10⁻¹¹`,
  the stopping dimension `k` for `1 ≤ M ≤ 300`, and all constants of Theorem A′.
* **B** — a full implementation of the counting algorithm (product normal form,
  frequency expansion, backward affine partition with its size bound, mask
  selection by conditional expectations, small-leaf enumeration and Dickson's
  reduction on large leaves) compared with brute force on random circuits with
  arbitrarily nested nonaffine gates.
* **C** — Dickson's reduction on random quadratics and the suffix-rank estimate
  `N_s² · 80^R ≤ 16^m · 41^R`.
* **D** — the price ledger: all 31 branching rows recomputed from `(D,A,E,T)`,
  the base charges of the composite move for every profile, the continuation
  value `12p`, the values `F_r`, the sensitivity analysis showing the protection
  lemma is load-bearing, and both thresholds with their admissible `C`.
* **E** — the exact tilted measure in integer arithmetic: the basic inequalities,
  the binomial estimate, `S^C < R`, and exact masses below `1` for every row and
  every composite list (`r = 2..5`) at `C = 16` and `C = 37`.
* **F** — finite lemmas by exhaustive truth tables, including soundness of every
  saving list through an exposed-signal reproduction checker, the counterexample
  that shows the knot hypotheses cannot be dropped, the neutral-branch rescue for
  all product-type pairs, and the non-parsimony example.
* **G** — circuit simulations that assume no structural lemma: applying rules
  (C1)–(C3) exhaustively to random DAGs preserves satisfiability and forces every
  reader of a private input to be product-type; planted `XOR`-type readers of
  private inputs are all absorbed; and on hundreds of reduced parity
  configurations the parity step is executed by substitution and constant
  propagation, every candidate either keeping two distinct consumers, or being
  covered by a cleanup credit, or by a neutral-branch rescue whose dropped member
  is verified by brute force to lose no witness.

## Files

| file | contents |
| --- | --- |
| `paper.tex` | the monograph (LaTeX source) |
| `paper.pdf` | the compiled monograph |
| `verify.py` | the exact, float-free verification script |
| `README.md` | this file |

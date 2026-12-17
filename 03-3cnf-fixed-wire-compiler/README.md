# Oblivious Deterministic Linear-Size Fixed-Wire Compilation for 3-CNF Below 0.26k and General CNF Length

**Gajesh Naik** · December 2026

A *fixed-wire compiler* maps a CNF formula `F`, in deterministic polynomial time, to one
fan-in-two Boolean circuit with `m` free inputs. The whole circuit, including every
wire, is written down before any free input is read. `F` is satisfiable exactly when
some input is accepted, and every accepted input is decoded by the circuit itself into
a satisfying assignment. Trying all `2^m` inputs therefore decides SAT in polynomial
space, but the compiled object is stronger than a branching algorithm: it is a single
oblivious, linear-size verifier with `m` nondeterministic bits.

## Main results

| | Class | Gates | Free inputs | Time by enumeration |
|---|---|---|---|---|
| **Theorem A** (unconditional) | 3-CNF, `k` clauses, `L₀ ≤ 3k` occurrences | `O_ε(k+1)` | `⌊(4353/50000 + ε)L₀⌋ ≤ ⌊(0.26118 + 3ε)k⌋`; with `ε = 1/150000`, `⌊0.2612k⌋` | `O*(1.1985^k)` |
| **Theorem B** (unconditional) | any CNF, any clause widths, length `L` | `O(L+1)` | `⌊μ(F)⌋ ≤ ⌊min{(703/8040)L, u*·R}⌋`, where `R = Σ(d_x − 2)₊` | `O*(1.062482^L)`; on 3-CNF `⌊703k/2680⌋`, `O*(1.199401^k)` |
| **Theorem C** (conditional) | 3-CNF | `O_ε(k+1)` | `⌊0.25949k⌋`, below `0.26k` | `O*(1.1971^k)`, per occurrence `< 1.0618^L` |

- **Theorem A** uses a degree-weighted measure (weights `1/6`, `1/3`, and `4353/50000·d`
  for degree `d ≥ 5`). It is proved through a single-pivot rule for degree ≥ 6 (50
  vectors), a two-pivot degree-five analysis (76 vectors), and new degree-four and
  degree-three rules.
- **Theorem B** works for clauses of unbounded width at the parameters
  `u* = 2860231/17161380` and `r* = 703/8040`. It has strict slack everywhere (57
  degree-≥5 vectors, all with Kraft sum `< 1`) and a terminal cubic rule with
  `K = 1430115`. It needs no additive `ε`. The exact enclosure is
  `1.062481566 < 2^(703/8040) < 1.062481567`.
- **Theorem C** is an implication. It assumes Hypothesis 6.3, a precisely stated local
  degree-five lemma whose case analysis is *not* reproduced in the paper. Granting it,
  the paper proves the bound and certifies all 197 branching vectors exactly
  (147 degree-five vectors and the 50 vectors for degree ≥ 6). The paper also shows
  that the hypothesis does not follow from the Theorem A rules: 27 of those 76 vectors
  fail at the sharpened weight.

## Context

Selected published worst-case bounds:

| Result | Bound |
|---|---|
| Hirsch (J. Autom. Reasoning, 2000) | `2^{0.10299L}`, `2^{0.30897k}` |
| Wahlström (ESA 2005) | `2^{0.0926L}` |
| Chen–Liu (WADS 2009) | `O(1.0652^L)` |
| Chu–Xiao–Zhang (AAAI 2021) | `O*(1.2226^k)` |
| Peng–Xiao (SAT 2021) | `O*(1.0646^L)` |
| Peng–Xiao (journal version, arXiv:2105.06131) | `O*(1.0638^L)`, which is `1.203871014072^k` on 3-CNF |

Theorems A and B give bounds in `k` and `L` for general (mixed-degree) formulas that
are strictly below these. Both also come with explicit linear-size fixed-wire circuits,
not just search trees.

### Scope notes, stated precisely in the paper

- The compilers preserve satisfiability and produce witnesses. They do **not**
  preserve the number of satisfying assignments.
- The per-occurrence rate `4353/50000` (base `< 1.06221`, not `< 1.0622`) is proved
  only for width ≤ 3. For general widths the rate is `703/8040`, which gives base
  `< 1.062482`. That base is not below `1.06248`.
- Every circuit is fixed before any free input is read. The wiring of Theorem A
  depends only on the clause hypergraph (which variables occur in which clauses), and
  the literal signs enter as constants. The wiring of Theorem B depends on a
  compile-time preprocessing (unit, pure-literal and degree-two resolution steps),
  which does depend on the signs.
- On some restricted classes, bounds in other parameters are stronger. Examples are
  Peng–Xiao (IJCAI 2023) on degree-4-regular 3-CNF and Liu (ICALP 2018) on
  degree-5-regular 3-CNF. The constants in the construction are astronomically large.

## Files

- `paper.tex`: the full paper, self-contained, with an inline bibliography.
- `verify.py`: an exact verifier that uses only the standard library and **no
  floating-point arithmetic**. It checks itself for float literals, `float`, true
  division and float-module imports before running.
- `README.md`: this file.

## Build and verify

```sh
tectonic paper.tex
python3 -B -W error verify.py
```

The verifier runs in under a second and ends with `ALL CHECKS PASSED`. It certifies:

- every numerical comparison in the paper, using interval-certified powers of two;
- the compilation-layer constants;
- exhaustive Boolean identities for every deterministic reduction;
- all branching vectors and unit prices for Theorems A, B and C, including that
  exactly one of the 197 vectors has Kraft sum exactly 1, namely `(1,1)`;
- the monotone-projection enumerations, the closure graphs, and the cycle and matching
  counts of the terminal rule.

It also runs a live end-to-end suite. A simple fixed-wire compiler is executed on 160
formulas (123 satisfiable, 37 unsatisfiable) over all 7008 free-input words. The suite
checks bit-for-bit agreement with a reference implementation, soundness, completeness,
sign-independence of the wiring, and a gate count of at most `32(L+1)`. This suite
tests the fixed-wire mechanics. It does not test the exponent-saving rules, whose
prices are certified separately.

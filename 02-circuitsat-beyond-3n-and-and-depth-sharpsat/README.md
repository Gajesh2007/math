# Breaking the 3n Barrier for Unrestricted Full-B₂ CircuitSAT and Exact Deterministic Poly-Space #SAT for Bounded and Growing AND-Depth

**Author:** Gajesh Naik · **Date:** December 2026

This folder contains a self-contained preprint (`paper.tex`) and an exact, float-free verification script (`verify.py`).

## Main results

### Part I: unrestricted B₂-circuits beyond 3n

- **Main theorem.** Fix a constant c < 73/24 ≈ 3.04167. There is a deterministic polynomial-space algorithm that decides satisfiability of n-input B₂-circuits of size at most cn in time 2^{(1−ε)n}·poly(n).
  - One may take ε = 1/(5760000·C²) for any integer C ≥ 4 with C(73 − 24c) ≥ 5. For example, c = 3.04 gives ε = 1/(9·10¹⁰).
  - No fast matrix multiplication is used.
- **Prior frontier.** Golovnev–Kulikov–Smal–Tamaki (MFCS 2016 / TCS 2018, Remark 2) count satisfying assignments of B₂-circuits of size (3 − ε)n. Our algorithm decides *existence* of a satisfying assignment. Some of its branching steps are satisfiability-preserving projections that do not preserve the number of solutions.
- **How it works.** The algorithm is a measure-and-conquer branching procedure with potential H = s + eX − aL at the weights (a, e, τ) = (2/3, 1/7, 10/3).
  - It uses an explicit system of **28 branching vectors**, ten of them tight.
  - Each vector is certified by a second-order rational certificate that is uniform in the distance to the threshold. Exact checks are made at the endpoints C = 4 and C = 10⁹.
  - The case analysis includes:
    - the guarded shared-parent rule;
    - the sole-successor extra deletion;
    - the swap guard c_B = c_A;
    - the acyclicity argument when the second successor of B is the successor of A;
    - the tight vector (3 − a, 5 − a).
- **Root-transfer theorem.** Suppose circuits with at most μn nonlinear gates can be solved in time 2^{(1−δ)n}. Then all circuits of size cn can be solved with an exponential saving, for every c < (70 + 3μ)/24. The paper states two consequences **only conditionally**, under explicitly named root-solver hypotheses that it does not prove:
  - c < 1855879/600000 ≈ 3.09313, deterministic, exponential space;
  - c < 19/6 ≈ 3.16667, randomized, polynomial space.
- **Compiler.** Every circuit of size at most cn is mapped in polynomial time to an equisatisfiable circuit of *polynomial* size with ⌊(1 − ε)n⌋ inputs.

### Part II: exact counting parameterized by the number M of nonlinear gates

- **AND-depth d.** For circuits with M AND/OR gates, any number of XOR gates and arbitrary skip wires, the algorithm computes #SAT exactly. It is deterministic and runs in polynomial space and time 2^{((2^d−2)/(2^d−1))·M}·poly(n+s).
  - The DFS stack uses O((n+M)²) bits, and the polynomial factor does not depend on d.
  - The bound therefore also holds for growing depth d ≤ c·log₂log₂M, saving at least M/((log₂M)^c − 1) bits.
  - The case d = 1 is the theorem of Ehrenfeucht–Karpinski (1990, Thm. 3).
- **Corollaries for input circuits of AND-depth ≤ 2, 3, 4.** These give the CircuitSAT thresholds 149/48, 49/16 and 1025/336.
  - The depth test is applied only at the root, because parity branching can increase AND-depth.
  - For decision, the classical Reed–Muller distance bound already gives polynomial time for every fixed d. The new content is exact counting in deterministic polynomial space.
- **Black-box counting modulo 2^t.** A sharp degree lemma for 2-adic partial sums yields exact counting for degree-D polynomials in time 2^{h_D n}·poly(n). Here h_D = (D−1)·log₂ r_D < 1 − 1/(2D), where r_D^D = 1 + r_D. The saving is superpolynomial for every D = n/ω(log n).
- **Mixed AND-depth two.**
  - Unmixed circuits are counted in O*(2^{M/2}), and semi-mixed circuits in O*(2^{0.61315·M}).
  - An O(n³) shortest-cycle pin-cover theorem holds for m₁ ≤ n first-layer gates. It has a sharp barrier at m₁ = n + 1.
- **SETH barrier.** Under SETH, no algorithm decides satisfiability of linear-size circuits of AND-depth log₂n + O(1) in time O(2^{(1−δ)n}).

### What is not claimed

- No new circuit lower bounds.
- No gate-count exponent of the form 2^{γs}.
- No thresholds beyond those listed above.
- The status of E^NP ⊄ SIZE(2^n/(2n)) is open. The known near-maximum lower bounds are for:
  - Σ₃^E ∩ Π₃^E (Kannan);
  - Δ₃^E = E^{Σ₂^P} (Miltersen–Vinodchandran–Watanabe);
  - Σ₂^E ∩ Π₂^E and S₂^E (Chen–Hirahara–Ren; Li).

## Reproducing

Compile the paper:

```sh
tectonic paper.tex
```

Run the verifier (Python 3, standard library only):

```sh
python3 -B -W error verify.py
```

The script runs in about one second and ends with `ALL ... CHECKS PASSED`. It first audits its own source: no float literals, no `float()`, no `/`, and no `math`/`random` imports. It then checks, in exact integer and rational arithmetic:

- the 28 branching vectors, their first-order values, the exponent range and the dominations used in the case analysis;
- the exact masses at C = 4 and C = 10⁹, and all measure constants;
- all thresholds and the root rule;
- the Boolean facts behind the cleanup rules, including the three-gate collapse and the fact that a multiplexer needs three gates;
- soundness of the four knot-breaking projections in every context with up to three pendant successors, with a failing instance for each dropped hypothesis;
- a potential-tracking simulation of the counterexample windows (swap guard, acyclicity argument, guarded shared-parent rule);
- the cut-layer counting algorithm, the Dickson elimination, the mixed depth-two algorithm and the black-box 2-adic counter, each against brute force;
- the degree lemma and its tightness, the ball lemma, and h_D < 1 − 1/(2D) for 2 ≤ D ≤ 64 by integer certificates;
- the pin-cover algorithm and its sharp barrier for n = 2, …, 10;
- the Reed–Muller and SETH constructions.

## Citation

```bibtex
@misc{naik2026breaking3n,
  author = {Gajesh Naik},
  title  = {Breaking the $3n$ Barrier for Unrestricted Full-$B_2$ {CircuitSAT} and Exact
            Deterministic Poly-Space {\#SAT} for Bounded and Growing {AND}-Depth},
  year   = {2026},
  month  = dec,
  note   = {Preprint, \url{https://github.com/Gajesh2007/math}}
}
```

The results were obtained in a collaborative workflow with the AI models GPT-6.3-Astra, Gemini 4 Neon, Gemini 4 Hydrogen and Claude Opus 5.5. The paper's Acknowledgments and Provenance section describes their roles.

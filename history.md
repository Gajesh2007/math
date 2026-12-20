# History

This page tracks new manuscripts, result-family expansions, adversarial verification milestones, and proof repairs in [`Gajesh2007/math`](https://github.com/Gajesh2007/math).

For any updated manuscripts, version notes and exact verification breakdowns are recorded in each directory's `README.md` and `Acknowledgments and Provenance` section. If a gap is ever found in a released manuscript, it will be documented transparently here and in the paper's `README.md` with a link to the archived version. Every paper in this collection ships with an independent, stdlib-only, **100% zero-float** Python verification suite (`verify.py`, using only exact integer and `fractions.Fraction` arithmetic under `python3 -B -W error`, currently totaling **`> 14.41 million` exact checks** across `32/32` manuscripts).

---

## December 19, 2026

**New Results Added (20 Manuscripts across 6 Result Families)**

We have added twenty new self-contained manuscripts ([`13`](13-smooth-fourier-potentials-and-quadratic-affine-leaf-formulas/) through [`32`](32-symplectic-majority-ceilings-all-range-abelian-category-bounds-and-uniform-subspace-cone-gaps/)), expanding the catalog to **32 manuscripts across 7 result families** and pushing automated exact-arithmetic verification past **14.41 million zero-float checks**.

### *Nonlinear parity wire networks, metric cones, Jordan–Wigner $\mathrm{CAT}(0)$ collapse, and circuit dichotomies* ([Family 07](CONTENTS.md#family-07))

Eleven new manuscripts develop an exact algebraic and geometric theory of binary tensor-network coding, metric admissibility cones, and Boolean circuit sparsity—answering *when* nonlinear parity cancellation beats linear network coding, *why* characteristic $2$ is uniquely required for such gains, and *how* finite geometric or algebraic threshold crossings compile into superlinear unrestricted Boolean circuit lower bounds.

- **Why this is useful and what it changes:**
  1. **Nonlinear coding strictly beats linear coding on symmetric demands:** Classical multicommodity flow and affine network coding treat parity cancellation over $\mathbb{F}_2$ as either linear subspace routing or cut capacity. Paper 18 exhibits explicit single-term (`478 < 480` bits) and two-term (`473 < 480` bits) nonlinear parity-cancelling $\mathbb{F}_2$ wire networks on $K_{4,4}$—and Paper 21/25 extend this to 26 ternary projections (`2086` bits vs. `2940` cut optimum; `3586 + 2668\sqrt{2} < \mathrm{SP}(D')`)—proving that nonlinear Boolean interference strictly outperforms all affine network codes even on simple bipartite demands.
  2. **Characteristic $2$ is uniquely special (Jordan–Wigner $\mathrm{CAT}(0)$ collapse):** A natural hope in algebraic complexity and quantum/tensor coding is to get stronger cancellations by working over $\mathbb{Z}$, $\mathbb{C}$, or odd finite fields $\mathbb{F}_p$ with $\pm 1$ signs. Paper 24 proves that **all** two-wire canonical anticommutation splits over $\mathbb{C}$, $\mathbb{R}$, $\mathbb{Q}$, $\mathbb{Z}$, and every odd prime $\mathbb{F}_p$ collapse inside $\mathrm{CAT}(0)$ geometry via a unimodular ($\det C = 1$) Koszul commutator Gram matrix, while monotone Boolean-semiring ($\mathbb{B}$) networks collapse to $\ell_1$ cut metrics. Thus genuine parity-cancelling escapes from $\ell_1$ without $\pm 1$ sign obstructions belong uniquely to characteristic $2$.
  3. **Exact phase transitions and mask-quotiented reductions for Boolean circuit lower bounds:** Paper 24 proves an unconditional full-$B_2$ unpaired-sparsity tradeoff $s \cdot \mu_{\mathrm{unp}} \ge (\frac{1}{2}-o(1))N\log_2 N$ for cyclic shifts (and $(\frac{1}{4}-o(1))N\log_2 N$ for permutation equality), which Paper 26 strengthens to defeat arbitrary linear and nonlinear $r = (\log N)^{1/2-\epsilon}$-bit global masks alongside $O(N\sqrt{\log N})$ extended-BCH / Bruhat–BCH barriers, $(9+o(1))N$ randomized fingerprinting, and 3-wise-independent Gray-code GMW-masked sorting circuits. Simultaneously, Paper 25 establishes the **`{0} \cup [1/2, 1]` Entropy-Comparison Dichotomy** and Paper 26 reduces odd-prime $\sqrt{\operatorname{rank}_{\mathbb{F}_p}}$ wire violations to single-network ($K=1$) thresholds on $M_s(\mathbb{F}_p)$, breaks single-star $c_b = 3$ on $\mathrm{PG}(2,3)$ via `N23` ($c_b = 56/19$), and constructs 40D $\mathbb{F}_4$ Clifford spin realizations on $H_{81}$ blocked from extending by even a single non-Fano matrix.

- [Nonlinear Parity-Cancelling $K_{4,4}$ Networks, Plücker Lower Bounds, and Quadratic Syzygy Barriers](18-nonlinear-parity-wire-networks-k44-plucker-bounds-and-syzygy-barriers/paper.pdf) ([`verify.py`](18-nonlinear-parity-wire-networks-k44-plucker-bounds-and-syzygy-barriers/verify.py))
- [Geodesic Branching, Rectangle-Cascade and Markov-Type Wire-Price Ceilings, and Minimum-Size Shape-Blindness](19-geodesic-branching-cascade-barriers-and-markov-type-wire-price-ceilings/paper.pdf) ([`verify.py`](19-geodesic-branching-cascade-barriers-and-markov-type-wire-price-ceilings/verify.py) — `623,130` checks)
- [Jordan–Wigner $\mathrm{CAT}(0)$ Collapse, Boolean-Semiring Metric Cones, Coupled Tight-Cut Monogamy on 26 Ternary Projections, and Unpaired-Sparsity Circuit Bounds](24-jordan-wigner-cat0-collapse-coupled-monogamy-and-unpaired-circuit-sparsity/paper.pdf) ([`verify.py`](24-jordan-wigner-cat0-collapse-coupled-monogamy-and-unpaired-circuit-sparsity/verify.py) — `1,960,638` checks)
- [Kernel-Star Ceilings, Multi-Center Bounds on $M_3(\mathbb{F}_3)$, the Entropy-Comparison Dichotomy, and Ternary-Projection Bridges](25-multistar-maschke-ceilings-entropy-comparison-dichotomy-and-projection-bridges/paper.pdf) ([`verify.py`](25-multistar-maschke-ceilings-entropy-comparison-dichotomy-and-projection-bridges/verify.py) — `23,048` checks)
- [Symplectic Spin Realizations, Three-Neighbor Obstructions, Minimal Non-$\ell_1$ Facets, and Masked Routing Circuits](26-symplectic-spin-realizations-three-neighbor-obstructions-and-masked-routing-circuits/paper.pdf) ([`verify.py`](26-symplectic-spin-realizations-three-neighbor-obstructions-and-masked-routing-circuits/verify.py) — `3,064,743` checks)
- [Six-Site $\mathrm{CAT}(0)$ Subspace Cones, Root-Entropy Plücker Laws, Non-Fano Symplectic Bounds, and Octagon Chord Obstructions](27-six-site-cat0-subspace-cones-root-entropy-plucker-laws-and-octagon-chord-obstructions/paper.pdf) ([`verify.py`](27-six-site-cat0-subspace-cones-root-entropy-plucker-laws-and-octagon-chord-obstructions/verify.py) — `576,026` checks)
- [Unit-Supply Polynomial-Chain Obstructions, Octahedral Matching Rates, and Ternary Cayley $\mathrm{CAT}(0)$ Cones](28-unit-supply-polynomial-chain-obstructions-octahedral-matching-rates-and-ternary-cayley-cat0-cones/paper.pdf) ([`verify.py`](28-unit-supply-polynomial-chain-obstructions-octahedral-matching-rates-and-ternary-cayley-cat0-cones/verify.py) — `81,230` checks)
- [Ordinary Cube Gaussian-Width Decay, Beyond-Hilbert-Tree Coset Separations, and Shared-Wire Circuit Fibers](29-ordinary-cube-gaussian-width-decay-beyond-hilbert-tree-cosets-and-shared-wire-circuit-fibers/paper.pdf) ([`verify.py`](29-ordinary-cube-gaussian-width-decay-beyond-hilbert-tree-cosets-and-shared-wire-circuit-fibers/verify.py) — `21,230` checks)
- [Partial-Transpose Rank Dichotomies, Unrestricted Ternary Matrix Bounds, and Multi-Hop Lookup Circuit Entropy](30-partial-transpose-rank-dichotomies-unrestricted-ternary-matrix-bounds-and-multi-hop-lookup-entropy/paper.pdf) ([`verify.py`](30-partial-transpose-rank-dichotomies-unrestricted-ternary-matrix-bounds-and-multi-hop-lookup-entropy/verify.py) — `17,809` checks)
- [Tangent versus Lipschitz Gaussian Widths, Sparse Ternary Matrix Pinches, and Thirty-Four-Label Flag Obstructions](31-tangent-versus-lipschitz-gaussian-widths-sparse-matrix-pinches-and-thirty-four-label-flag-obstructions/paper.pdf) ([`verify.py`](31-tangent-versus-lipschitz-gaussian-widths-sparse-matrix-pinches-and-thirty-four-label-flag-obstructions/verify.py) — `21,788` checks)
- [Symplectic Spin Majority Ceilings, All-Range Abelian-Category Matrix Bounds, and Uniform Twenty-Three-Label Subspace-Cone Gaps](32-symplectic-majority-ceilings-all-range-abelian-category-bounds-and-uniform-subspace-cone-gaps/paper.pdf) ([`verify.py`](32-symplectic-majority-ceilings-all-range-abelian-category-bounds-and-uniform-subspace-cone-gaps/verify.py) — `15,679` checks)

### *Kernel-star Fano designs, multi-center projectors, and all-depth affine bounds on ternary projections* ([Family 06](CONTENTS.md#family-06))

Two new manuscripts ([`22`](22-kernel-star-fano-designs-and-distributed-control-network-bounds/) and [`23`](23-kernel-star-ceilings-and-all-depth-affine-bounds-on-ternary-projections/)), paired with Parts I–III of [`25`](25-multistar-maschke-ceilings-entropy-comparison-dichotomy-and-projection-bridges/), quantify how close characteristic-2 subspace filtrations can come to simulating characteristic-3 matrix geometry on $M_3(\mathbb{F}_3)$ and on the 26 projections of $\mathbb{F}_3^3$.

- **Why this is useful and what it changes:** Linear programming, semidefinite programming, and Shannon/Ingleton polymatroid inequalities are completely blind to field characteristic—in characteristic $3$, an exact isometric flag achieves shell ratio $M_3 / M_1 = 3$ with zero defect. These papers build genuine characteristic-2 Fano subobject calculus (`14`-object $\mathcal{N}_2$ frame, `13`-face kernel stars, and Maschke multi-center rank-1 projectors) proving universal ceilings ($\Lambda_1^{\mathrm{add}} \le 32/11$ single-star, sharpened to $48/17$ multi-center; range-2 $356/119$; all-range defect $\Delta \ge \frac{63}{3856m^2+29}M_1$), while establishing an all-architecture affine lower bound $\ge 3762 + 2442\sqrt{2} \approx 7215.51 \gg \mathrm{pr}(D') \approx 5298.45$ on the 26 ternary projections that separates affine network coding from nonlinear coding at **every** circuit depth and topology.

- [Kernel-Star Fano Designs on $M_3(\mathbb{F}_3)$, Incompatible Rectangle Flags, and Distributed-Control Network Bounds](22-kernel-star-fano-designs-and-distributed-control-network-bounds/paper.pdf) ([`verify.py`](22-kernel-star-fano-designs-and-distributed-control-network-bounds/verify.py) — `1,200,153` checks)
- [Kernel-Star Parity Obstructions and Duality Ceilings on $M_3(\mathbb{F}_3)$, and All-Architecture Affine Bounds on 26 Ternary Projections](23-kernel-star-ceilings-and-all-depth-affine-bounds-on-ternary-projections/paper.pdf) ([`verify.py`](23-kernel-star-ceilings-and-all-depth-affine-bounds-on-ternary-projections/verify.py) — `1,230,451` checks)

### *Multiplicative complexity of shifts and non-convolution indirect addressing* ([Family 03](CONTENTS.md#family-03))

Two new manuscripts ([`20`](20-characteristic-barriers-two-level-flags-and-multiplicative-complexity-of-shifts/) and [`21`](21-exact-regrading-lps-fano-laws-and-nonconvolution-indirect-addressing/)) resolve the sharp contrast between cyclic shift routing (convolution) and arbitrary indirect addressing (RAM lookup) in Boolean and algebraic circuits.

- **Why this is useful and what it changes:** In fully homomorphic encryption (`FHE`), secure multiparty computation (`MPC`), and zero-knowledge proof circuits (`ZK`), `XOR` gates are essentially free while `AND` (multiplicative) gates dominate runtime and ciphertext noise. Paper 20 gives an elementary bilinear polynomial-multiplication construction $R(n) \le 28 \cdot 16^{\log^* n} n$ showing that cyclic shift verification requires only $D \cdot 2^{O(\log^* D)}$ `AND` gates—nearly linear! In stark contrast, Paper 21 proves an operator-span theorem ($\dim\operatorname{span}\{S_A\} = k(D-1)+1$) forcing $\ge \frac{N^2}{16\log_2 N}$ product length for one-layer indirect addressing and constructs exact sort-and-scan $B_2$ circuits of size $\Theta(N\log_2 N)$, pinpointing the structural chasm between shift-equivariant data movement and general pointer dereferencing.

- [Characteristic Barriers, Two-Level Flag Extremals, Two-Level Affine Network Tests, and Multiplicative Complexity of Shifts](20-characteristic-barriers-two-level-flags-and-multiplicative-complexity-of-shifts/paper.pdf) ([`verify.py`](20-characteristic-barriers-two-level-flags-and-multiplicative-complexity-of-shifts/verify.py) — `136,458` checks)
- [Exact Regrading LPs and Fano Laws on $M_3(\mathbb{F}_3)$, 50-Gadget Plücker Packing, and Non-Convolution Indirect Addressing](21-exact-regrading-lps-fano-laws-and-nonconvolution-indirect-addressing/paper.pdf) ([`verify.py`](21-exact-regrading-lps-fano-laws-and-nonconvolution-indirect-addressing/verify.py) — `2,551,139` checks)

### *Arbitrary-depth `#SAT` and full-$B_2$ `CircuitSAT` past $3.157n$* ([Family 01](CONTENTS.md#family-01))

- **Why this is useful and what it changes:** Prior exact `#SAT` improvements over $2^n$ required bounded depth, bounded treewidth, or linear-size bounds counting *every* gate equally. Paper 17 gives a **depth-free** deterministic polynomial-space exact `#SAT` algorithm running in $2^{\min(n,\, bM)}\operatorname{poly}(s+n)$ time where $M$ counts **only non-affine (`AND`) gates** and arbitrary-depth `XOR` subcircuits of any size are completely free ($1/b > 1.406678995$, $\rho^3 = \rho^2 + 1$). It simultaneously pushes unrestricted full-$B_2$ `CircuitSAT` to $c < 1291/416 \approx 3.10337\,n$ (deterministic poly-time fixed-wire compilation) and $c < 3.15713\,n$ (deterministic poly-space decision)—directly accelerating exact verification and model counting on `XOR`-heavy cryptographic and arithmetic circuits.

- [Arbitrary-Depth Polynomial-Space Exact `#SAT` and Full-$B_2$ `CircuitSAT` Past $3.103n$ and $3.157n$](17-arbitrary-depth-sharpsat-and-circuitsat-beyond-3157n/paper.pdf) ([`verify.py`](17-arbitrary-depth-sharpsat-and-circuitsat-beyond-3157n/verify.py) — `20,874` checks)

### *Expanding signed cubic graphs and refutation of residual-chain rank uniqueness over $\mathbb{F}_2[\Gamma]$* ([Family 04](CONTENTS.md#family-04))

- **Why this is useful and what it changes:** Over $\mathbb{Q}$, Lück's approximation theorem guarantees that normalized Betti numbers / matrix ranks over group rings converge to a unique von Neumann rank independent of the residual normal chain. Over $\mathbb{F}_p$, whether normalized ranks along nested residual normal chains of free groups always converge to a chain-independent limit was a prominent open conjecture (**Jaikin-Zapirain & Souza, Conjecture 2(2)–(3)**). Paper 14 **disproves this conjecture** by constructing a single explicit binary matrix ($\ell = 36$) over a free group ring $\mathbb{F}_2[\Gamma]$ whose normalized $\mathbb{F}_2$-ranks converge to strictly different limits (separated by $\ge 2^{-36}$) along two genuinely nested descending normal chains, while also constructing simple cubic bipartite expanders with optimal logarithmic signed girth and linear pure 2-torsion rank excess $\Delta_{\mathbb{F}_2} = \Omega(N)$ (solving Paper 11's open problem).

- [Expanding Signed Cubic Graphs and Residual-Chain Rank Non-Uniqueness over $\mathbb{F}_2[\Gamma]$](14-expanding-signed-cubic-graphs-and-residual-chain-rank-limits/paper.pdf) ([`verify.py`](14-expanding-signed-cubic-graphs-and-residual-chain-rank-limits/verify.py) — `186` checks)

### *Breaking $10/3$ on $\mathrm{PG}(2,3)$, exponential Sylvester fittings, and irrational extreme Sylvester ranks* ([Family 05](CONTENTS.md#family-05))

- **Why this is useful and what it changes:** Paper 15 breaks the $10/3$ characteristic-2 projective fitting barrier on $\mathrm{PG}(2,3)$ across **all** block sizes and **all** characteristic-2 Sylvester rank functions ($\ge 25277/7583 = 10/3 + 1/22749$) and proves supermultiplicativity $c(P \times Q) \ge c(P)c(Q)$, turning a small single-copy characteristic mismatch into an **exponential** rank blowup $(1309/1000)^D$. Paper 16 establishes exact additive positive-primitive (`pp`) functor dimension calculus $d(\ker C) = k - \sigma(C)$ and discovers that extremal faithful Sylvester rank functions on finite-dimensional algebras ($\mathcal{T}_3$) can take **irrational values** ($\sigma(c) = (\sqrt{2}-1)/2 \notin \mathbb{Q}$), overturning the expectation that finite-algebra extremal Sylvester ranks are always rational.

- [Breaking $10/3$ on $\mathrm{PG}(2,3)$ and Exponential $(1309/1000)^D$ Characteristic-2 Sylvester Projective Fittings](15-char2-sylvester-projective-fittings-beyond-ten-thirds-and-exponential/paper.pdf) ([`verify.py`](15-char2-sylvester-projective-fittings-beyond-ten-thirds-and-exponential/verify.py))
- [Abelian Functor Dimensions, Irrational Extreme Sylvester Ranks on $\mathcal{T}_3$, and $O(m^{-2})$ Flag Rigidity](16-abelian-functor-dimensions-irrational-sylvester-ranks-and-flag-rigidity/paper.pdf) ([`verify.py`](16-abelian-functor-dimensions-irrational-sylvester-ranks-and-flag-rigidity/verify.py) — `28,180` checks)

### *Smooth signed-Fourier potentials and exact $\Theta(N^2)$ affine-leaf formula bounds* ([Family 02](CONTENTS.md#family-02))

- **Why this is useful and what it changes:** Earlier formula lower bounds for De Morgan formulas over arbitrary affine parities ($\mathrm{DM}\circ\oplus$, Paper 05) lost $2^{-O(\log^* N)}$ factors from discrete multiscale induction. Paper 13 introduces a single smooth potential $F(\alpha,\beta) = \sum_\gamma \alpha_\gamma \beta_\gamma \ln(\alpha_\gamma^2 + \beta_\gamma^2)$ ($\Lambda < 4.2019$) bounding arbitrary Boolean leaves of spectral norm $B_i$, closing $\mathrm{IP}_m$ to the **exact quadratic order** $N^2/148 < L_{\mathrm{DM}\circ\oplus}(\mathrm{IP}_m) < N^2/2$ with zero iterated-log loss.

- [Smooth Signed-Fourier Potentials and Exact $\Theta(N^2)$ Affine-Leaf Formula Bounds](13-smooth-fourier-potentials-and-quadratic-affine-leaf-formulas/paper.pdf) ([`verify.py`](13-smooth-fourier-potentials-and-quadratic-affine-leaf-formulas/verify.py) — `41` check suites)

---

## December 17, 2026

**Initial Release (12 Manuscripts across 6 Result Families)**

Initial public release of twelve self-contained manuscripts ([`01`](01-real-threshold-formulas/) through [`12`](12-kummer-inversion-schmidt-rank-and-causal-barriers/)) with compiled PDFs and standalone zero-float verification scripts.

### *Full-$B_2$ `CircuitSAT` past $3n$, `AND`-depth `#SAT`, and oblivious 3-CNF compilation* ([Family 01](CONTENTS.md#family-01))

- **Why this is useful and what it changes:** Breaks the $S = 3n$ gate-elimination barrier for unrestricted full-$B_2$ `CircuitSAT` ($3.04167\,n$ deterministic fixed-wire, $3.09313\,n$ deterministic decision, $19/6 \approx 3.16667\,n$ randomized; superseded by Paper 17's $3.15713\,n$ deterministic bound), proves deterministic polynomial-space `#SAT` in $O^*(2^{\frac{2^d-2}{2^d-1}M})$ for growing `AND`-depth $d \le c\log_2\log_2 M$, and gives a deterministic linear-size fixed-wire 3-CNF compiler at $\lfloor 0.25949\,k \rfloor$ (`< 1.1971^k`, beating Peng–Xiao's $1.20387^k$).

- [Full-$B_2$ `CircuitSAT` Beyond $3n$ and Bounded/Growing `AND`-Depth `#SAT`](02-circuitsat-beyond-3n-and-and-depth-sharpsat/paper.pdf) ([`verify.py`](02-circuitsat-beyond-3n-and-and-depth-sharpsat/verify.py) — `142,262` checks)
- [Oblivious Fixed-Wire 3-CNF and General CNF Compilation](03-3cnf-fixed-wire-compiler/paper.pdf) ([`verify.py`](03-3cnf-fixed-wire-compiler/verify.py))

### *Real-threshold formulas, mixed depth-4 circuits, affine-leaf formulas, and square-zero cubics* ([Family 02](CONTENTS.md#family-02))

- **Why this is useful and what it changes:** Proves all-depth influence shrinkage and superquadratic $\Omega(N^2 \cdot 2^{\sqrt{(4/5)\log_2 N}}/\log^6 N)$ average-case lower bounds for arbitrary-depth real-threshold formulas (a clean analog of Andreev's method for real linear-threshold leaves); establishes $\Omega(N(\log N/\log\log N)^2)$ wire bounds and exponential correlation bounds against depth-4 PTF/abelian-group-equality circuits while constructing an explicit **$O(N)$-wire non-abelian Heisenberg equality circuit** proving abelianness is sharp; and proves cubic $\Omega_\varepsilon(N^{3-\varepsilon}/w^{2-\varepsilon/2})$ bounds for formulas over bounded-width parities.

- [All-Depth Real-Threshold Formulas](01-real-threshold-formulas/paper.pdf) ([`verify.py`](01-real-threshold-formulas/verify.py) — `233,055` checks)
- [Depth-3 and Depth-4 Mixed-Basis Circuits](04-depth4-mixed-circuits/paper.pdf) ([`verify.py`](04-depth4-mixed-circuits/verify.py) — `1,661,943` checks)
- [De Morgan Formulas over Affine Parities ($\mathrm{DM}\circ\oplus$)](05-demorgan-xor-formulas/paper.pdf) ([`verify.py`](05-demorgan-xor-formulas/verify.py) — `21,523` checks)
- [Square-Zero Bilinear Systems, Depth-Free Cubics, and Formulas over Small Parities](08-square-zero-polynomials-and-cubics/paper.pdf) ([`verify.py`](08-square-zero-polynomials-and-cubics/verify.py) — `599,085` checks)

### *Characteristic-2 projective block ranks, Gaussian crossing readers, and Cartier flag contraction* ([Family 05](CONTENTS.md#family-05)) & *Weighted flags on $M_3(\mathbb{F}_3)$* ([Family 06](CONTENTS.md#family-06))

- **Why this is useful and what it changes:** Establishes exact characteristic-2 block-rank bounds on $\mathrm{PG}(2,3)$ (`10738/3231`, later lifted past $10/3$ in Paper 15), exact minimum binary left-inverse weight $W_{\min}(B_3 \bmod 2) = 21$ and strict $M_3 < 3M_1$ rigidity on $M_3(\mathbb{F}_3)$, exhaustive closure of `897/898` six-matching Gaussian reader orbits (breaking binary Fano $8/3$ to $\frac{11}{4}N$), and linear finite-flag dimension $d/a^{5/3}$ over $\overline{\mathbb{F}}_2$ via Frobenius residues and Cartier contraction.

- [Characteristic-2 Block-Rank Lower Bounds for $\mathrm{PG}(2,3)$](06-char2-pg23-block-rank/paper.pdf) ([`verify.py`](06-char2-pg23-block-rank/verify.py))
- [Characteristic-2 Weighted Flags on $M_3(\mathbb{F}_3)$, Exact $W_{\min}(B_3 \bmod 2) = 21$, and PAV Rigidity](07-char2-flags-m3f3-and-exact-left-inverse/paper.pdf) ([`verify.py`](07-char2-flags-m3f3-and-exact-left-inverse/verify.py) — `157` checks)
- [3-Bit Gaussian Crossing Readers and 6-Matching Partition Closures](09-gaussian-crossing-readers-and-partition-closures/paper.pdf) ([`verify.py`](09-gaussian-crossing-readers-and-partition-closures/verify.py))
- [Multi-Pencil Determinant Sums, Cartier Contraction, and Finite-Flag Dimension](10-free-determinants-and-finite-flag-dimension/paper.pdf) ([`verify.py`](10-free-determinants-and-finite-flag-dimension/verify.py) — `75` checks)

### *Signed sparse matrix 2-torsion rigidity* ([Family 04](CONTENTS.md#family-04)) & *Kummer inversion, operator-Schmidt rank, and causal compilation barriers* ([Family 03](CONTENTS.md#family-03))

- **Why this is useful and what it changes:** Paper 11 proves that signed sparse matrices collapse to $O(\ln(D+1)/\ln g_{\mathrm{sign}})$ rank excess in characteristic $0$ while exhibiting pure 2-torsion homological rigidity over $\mathbb{F}_2$ (Heawood $\mathrm{PG}(2,2)$ and 2-group covers). Paper 12 establishes $O(N\log N)$ Kummer cubic-tower finite-field inversion circuits, the characteristic-2 Hua equivalence between inversion and multiplication circuit complexity, exponential operator-Schmidt rank (`60..63/64`), and the 4-Wall White-Box Causal Compilation Barrier showing why local gate-by-gate algebraic compilers cannot beat linear wire bounds without global non-causal entanglement.

- [Signed Sparse Matrix Rank Asymmetry, Pure 2-Torsion Rigidity, and 2-Group Covers](11-signed-sparse-matrices-and-2torsion-rigidity/paper.pdf) ([`verify.py`](11-signed-sparse-matrices-and-2torsion-rigidity/verify.py) — `80` checks)
- [Kummer Inversion, Operator-Schmidt Rank, Level-2 Bounds, and Causal Barriers](12-kummer-inversion-schmidt-rank-and-causal-barriers/paper.pdf) ([`verify.py`](12-kummer-inversion-schmidt-rank-and-causal-barriers/verify.py) — `178,119` checks)

---

## Adversarial Verification & Proof Audit Protocol

Unlike raw unverified model outputs, every manuscript in this repository undergoes a strict two-layer verification protocol before publication:

1. **Cold-start cross-model adversarial refereeing:** Draft proofs and intermediate lemmas produced by one frontier model family are audited without shared Chain-of-Thought by independent models (**GPT-6.3-Astra**, **Gemini 4 Neon**, **Gemini 4 Helium**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5**) instructed specifically to construct finite counterexamples (e.g., repairing the $\tau := 1$ Ingleton scaling across `459,236` checks in Paper 06, isolating the sole surviving `Case 6` seventh-matching orbit in Paper 09, refuting `wave`-stage candidate duals $C_{10}, C_{10}^*$ via explicit $\mathbb{F}_4^9$ core configurations in Paper 25, and proving global-parity sharpness of unpaired circuit sparsity in Paper 24).
2. **100% zero-float exact-arithmetic verification (`verify_all.py`):** Every finite enumeration, LP/Farkas dual certificate, double-description ray census (`MET_4/5/6`), matrix rank over $\mathbb{F}_2/\mathbb{F}_3/\mathbb{F}_4/\mathbb{F}_{16}$, and gate-by-gate Boolean circuit evaluation is verified in pure Python 3 standard library (`python3 -B -W error verify_all.py`) using **zero floating-point literals or operations** (self-audited via Python `ast` inspection in recent papers).

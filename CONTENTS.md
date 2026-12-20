# Mathematics & Circuit Complexity Manuscript Collection

**Author:** Gajesh Naik  
**26 manuscripts covering 7 result families** · **`> 13.68 million` exact zero-float verification checks**

- [**Read the compiled Research Catalog (`overview.pdf`)**](overview.pdf) ([LaTeX source](overview.tex))
- [**Read the chronological Release History & Impact Guide (`history.md`)**](history.md)
- [**Run all 26 exact zero-float verification suites (`verify_all.py`)**](verify_all.py)

---

## Quick Family Index

1. [**Family 01 — Exact Satisfiability, `#SAT`, and Oblivious CNF Compilation**](#family-01) (`Papers 02, 03, 17`)
2. [**Family 02 — Boolean Formulas, Mixed Threshold Circuits, and Smooth Fourier Potentials**](#family-02) (`Papers 01, 04, 05, 08, 13`)
3. [**Family 03 — Algebraic Circuit Complexity, Indirect Addressing, and Shift Multiplicative Complexity**](#family-03) (`Papers 12, 20, 21`)
4. [**Family 04 — Signed Graph Covers, 2-Torsion Rigidity, and Group-Ring Rank Non-Uniqueness**](#family-04) (`Papers 11, 14`)
5. [**Family 05 — Characteristic-2 Projective Fittings, Sylvester Ranks, and Abelian Functor Dimensions**](#family-05) (`Papers 06, 09, 10, 15, 16`)
6. [**Family 06 — Kernel-Star Fano Designs, Multi-Center Projectors, and Characteristic-2 Flags on $M_3(\mathbb{F}_3)$**](#family-06) (`Papers 07, 22, 23`)
7. [**Family 07 — Nonlinear Parity Wire Networks, Jordan–Wigner $\mathrm{CAT}(0)$ Collapse, and Circuit Dichotomies**](#family-07) (`Papers 18, 19, 24, 25, 26`)

---

## Manuscript Map

Each result family summarizes what is proved, **why it is useful and what it changes**, and lists its constituent manuscripts with direct links to compiled PDFs, LaTeX sources, and standalone zero-float Python verifiers.

<a id="family-01"></a>
### 001. Exact Satisfiability, `#SAT`, and Oblivious CNF Compilation

**What it proves:** Breaks the $S = 3n$ linear-size barrier for unrestricted full-$B_2$ `CircuitSAT` up to $c < \frac{52534693789}{16640000000} \approx 3.15713\,n$ (deterministic polynomial-space decision) and $c < \frac{1291}{416} \approx 3.10337\,n$ (deterministic polynomial-time fixed-wire compilation); gives an **arbitrary-depth** deterministic polynomial-space exact `#SAT` algorithm in $2^{\min(n,\, bM)}\operatorname{poly}(s+n)$ time parameterized solely by the number $M$ of non-affine (`AND`) gates with unlimited free `XOR`s ($1/b > 1.406678995$, where $\rho^3 = \rho^2 + 1$); and compiles $k$-clause 3-CNF formulas into linear-size fixed-wire $B_2$ circuits of branching index $\lfloor 0.25949\,k \rfloor$ (`< 1.1971^k`, beating Peng–Xiao's $1.20387^k$).

**Why it is useful & what it changes:** Separates nonlinear `AND` complexity completely from linear `XOR` fan-out and circuit depth in exact satisfiability and model counting. For `XOR`-dense arithmetic, algebraic, and cryptographic verification circuits (`AES`/linear-layer S-box models, parity-check constraints), exact `#SAT` exponential cost now scales strictly with multiplicative (`AND`) gates rather than total circuit size or depth.

- **[02. Full-$B_2$ `CircuitSAT` Beyond $3n$ and Bounded/Growing `AND`-Depth `#SAT`](02-circuitsat-beyond-3n-and-and-depth-sharpsat/paper.pdf)** · [`paper.tex`](02-circuitsat-beyond-3n-and-and-depth-sharpsat/paper.tex) · [`verify.py`](02-circuitsat-beyond-3n-and-and-depth-sharpsat/verify.py) (`142,262` checks)  
  Establishes direct unrestricted full-$B_2$ `CircuitSAT` algorithms past $3n$, exact deterministic polynomial-space `#SAT` in $O^*(2^{\frac{2^d-2}{2^d-1}M})$ for every fixed and growing `AND`-depth $d \le c\log_2\log_2 M$ with unlimited `XOR`s, sharp mod-$2^t$ `#SAT` thresholds ($h_D < 1 - \frac{1}{2D}$), and a `SETH` barrier at depth $\log_2 n + O(1)$.
- **[03. Oblivious Fixed-Wire 3-CNF and General CNF Compilation](03-3cnf-fixed-wire-compiler/paper.pdf)** · [`paper.tex`](03-3cnf-fixed-wire-compiler/paper.tex) · [`verify.py`](03-3cnf-fixed-wire-compiler/verify.py) (`197`+`57` vectors, `160` live formulas)  
  Constructs deterministic polynomial-time linear-size fixed-wire $B_2$ compilers for 3-CNF at $\lfloor 0.25949\,k \rfloor$ (`< 1.1971^k` via a 197-vector tilted LP system) and unbounded-width CNF length compilation at $\frac{703}{8040}L$ (`< 1.06248^L`).
- **[17. Arbitrary-Depth Polynomial-Space Exact `#SAT` and Full-$B_2$ `CircuitSAT` Past $3.103n$ and $3.157n$](17-arbitrary-depth-sharpsat-and-circuitsat-beyond-3157n/paper.pdf)** · [`paper.tex`](17-arbitrary-depth-sharpsat-and-circuitsat-beyond-3157n/paper.tex) · [`verify.py`](17-arbitrary-depth-sharpsat-and-circuitsat-beyond-3157n/verify.py) (`20,874` checks)  
  Removes all depth restrictions on non-affine `#SAT` ($1/b > 1.406678995$ deterministic poly-space) and pushes unrestricted full-$B_2$ `CircuitSAT` to $3.10337\,n$ (fixed-wire compilation) and $3.15713\,n$ (decision) via exact integer tilted measure $(361, 251, 55, 1236)$.

---

<a id="family-02"></a>
### 002. Boolean Formulas, Mixed Threshold Circuits, and Smooth Fourier Potentials

**What it proves:** Establishes all-depth influence shrinkage $O((1+\log_2 S)^2 S \cdot 2^{-\sqrt{(4/5)\log_2 S}})$ and superquadratic $\Omega(N^2 \cdot 2^{\sqrt{(4/5)\log_2 N}}/\log^6 N)$ average-case bounds in `LOGSPACE` against arbitrary-depth real-threshold formulas; $\Omega(N(\log N/\log\log N)^2)$ wire bounds and $2^{-\Omega(N^{\delta/12})}$ correlation bounds against mixed depth-3/depth-4 PTF and abelian-equality circuits (matched by an explicit $O(N)$-wire non-abelian Heisenberg equality circuit!); exact $\Theta(N^2)$ bounds $N^2/148 < L_{\mathrm{DM}\circ\oplus}(\mathrm{IP}_m) < N^2/2$ for De Morgan formulas over arbitrary affine parities via a smooth signed-Fourier potential; and $\Omega_\varepsilon(N^{3-\varepsilon}/w^{2-\varepsilon/2})$ bounds for formulas over width-$w$ parities.

**Why it is useful & what it changes:** Pinpoints the exact algebraic and analytic boundaries of subquadratic and linear-wire formula computation. In particular, Paper 04 demonstrates that **commutativity** is the true bottleneck of depth-4 equality/threshold circuits (non-abelian Heisenberg group circuits compute equality in $O(N)$ wires where every abelian group requires superlinear wires), while Paper 13 eliminates iterated-logarithmic losses in affine-leaf formula lower bounds using smooth convex Fourier analysis.

- **[01. All-Depth Real-Threshold Formulas](01-real-threshold-formulas/paper.pdf)** · [`paper.tex`](01-real-threshold-formulas/paper.tex) · [`verify.py`](01-real-threshold-formulas/verify.py) (`233,055` checks)  
  Proves all-depth total-influence decay for formulas over arbitrary real linear-threshold leaves, yielding superlinear bounds for `PARITY` and superquadratic average-case bounds in `LOGSPACE`.
- **[04. Depth-3 and Depth-4 Mixed-Basis Circuits](04-depth4-mixed-circuits/paper.pdf)** · [`paper.tex`](04-depth4-mixed-circuits/paper.tex) · [`verify.py`](04-depth4-mixed-circuits/verify.py) (`1,661,943` checks)  
  Proves superlinear wire and exponential correlation lower bounds for mixed depth-3 and depth-4 `SYM`/`THR`/abelian-`EQ` circuits, paired with an exact $O(N)$-wire non-abelian Heisenberg `EQ` upper bound.
- **[05. De Morgan Formulas over Affine Parities ($\mathrm{DM}\circ\oplus$)](05-demorgan-xor-formulas/paper.pdf)** · [`paper.tex`](05-demorgan-xor-formulas/paper.tex) · [`verify.py`](05-demorgan-xor-formulas/verify.py) (`21,523` checks)  
  Proves $N^2 \cdot 2^{-O(1+\log^* N)}$ lower bounds via conjugate reflection walks, constructs record `6`-, `12`-, and `23`-leaf formulas for $\mathrm{IP}_{2,3,4}$ ($\frac{4}{3}m^2$ asymptotically), certifies $10 \le L_{\mathrm{DM}\circ\oplus}(\mathrm{IP}_3) \le 12$, and identifies `EXACTLY_1` as the unique Parity-KW root winner.
- **[08. Square-Zero Bilinear Systems, Depth-Free Cubics, and Formulas over Small Parities](08-square-zero-polynomials-and-cubics/paper.pdf)** · [`paper.tex`](08-square-zero-polynomials-and-cubics/paper.tex) · [`verify.py`](08-square-zero-polynomials-and-cubics/verify.py) (`599,085` checks)  
  Establishes tight bounded-`AND`-depth $\Theta(N^{3/2})$ bounds, depth-free $\Omega(N^{4/3})$ and $\Omega(N^2)$ bounds absorbing unbounded-degree data multipliers, and $\Omega_\varepsilon(N^{3-\varepsilon}/w^{2-\varepsilon/2})$ bounds for $\mathrm{DM}\circ\mathrm{XOR}_{\le w}$.
- **[13. Smooth Signed-Fourier Potentials and Exact $\Theta(N^2)$ Affine-Leaf Formula Bounds](13-smooth-fourier-potentials-and-quadratic-affine-leaf-formulas/paper.pdf)** · [`paper.tex`](13-smooth-fourier-potentials-and-quadratic-affine-leaf-formulas/paper.tex) · [`verify.py`](13-smooth-fourier-potentials-and-quadratic-affine-leaf-formulas/verify.py) (`41` check suites)  
  Introduces $F(\alpha,\beta) = \sum_\gamma \alpha_\gamma\beta_\gamma\ln(\alpha_\gamma^2+\beta_\gamma^2)$ ($\Lambda < 4.2019$) to prove $\sum_i (1+\ln B_i)^2 \ge c^4 b^2 / 15376$ for arbitrary leaves of spectral norm $B_i$ and exact $\Theta(N^2)$ bounds $N^2/148 < L_{\mathrm{DM}\circ\oplus}(\mathrm{IP}_m) < N^2/2$.

---

<a id="family-03"></a>
### 003. Algebraic Circuit Complexity, Indirect Addressing, and Shift Multiplicative Complexity

**What it proves:** Establishes $O(N\log N)$ Kummer cubic-tower finite-field inversion circuits and the characteristic-2 Hua equivalence $C_{B_2}(J_{K_n}) = \Theta(M_{\mathbb{F}_2}(n))$; proves elementary $R(n) \le 28\cdot 16^{\log^* n} n$ bilinear polynomial multiplication over $\mathbb{F}_2$ and $D + k - 1 \le M_\wedge(\mathrm{ShiftEq}_D) \le D \cdot 2^{O(\log^* D)}$; proves the operator-span theorem ($\ge \frac{N^2}{16\log_2 N}$ product length) and $(\frac{1}{4}-o(1))N\log_2 N$ switching bounds for non-convolution indirect addressing; and establishes the 4-Wall White-Box Causal Compilation Barrier.

**Why it is useful & what it changes:** Dramatically lowers the multiplicative (`AND`-gate) complexity of cyclic shift and polynomial operations—critical for `FHE`, `MPC`, and `ZK` circuit synthesis—while proving mathematically why general RAM/pointer indirect addressing cannot enjoy the same convolution shortcut.

- **[12. Kummer Inversion, Operator-Schmidt Rank, Level-2 Bounds, and Causal Barriers](12-kummer-inversion-schmidt-rank-and-causal-barriers/paper.pdf)** · [`paper.tex`](12-kummer-inversion-schmidt-rank-and-causal-barriers/paper.tex) · [`verify.py`](12-kummer-inversion-schmidt-rank-and-causal-barriers/verify.py) (`178,119` checks)  
  Proves Kummer cubic-tower inversion bounds, char-2 Hua equivalence between inversion and multiplication circuits, exponential operator-Schmidt rank (`60..63/64`), refutation of $\mathrm{GL}_n$-invariant formula potentials, and the 4-Wall White-Box Causal Compilation Barrier.
- **[20. Characteristic Barriers, Two-Level Flag Extremals, Two-Level Affine Network Tests, and Multiplicative Complexity of Shifts](20-characteristic-barriers-two-level-flags-and-multiplicative-complexity-of-shifts/paper.pdf)** · [`paper.tex`](20-characteristic-barriers-two-level-flags-and-multiplicative-complexity-of-shifts/paper.tex) · [`verify.py`](20-characteristic-barriers-two-level-flags-and-multiplicative-complexity-of-shifts/verify.py) (`136,458` checks)  
  Proves $M_\wedge(\mathrm{ShiftEq}_D) \le D \cdot 2^{O(\log^* D)}$ via elementary $28\cdot 16^{\log^* n}n$ bilinear polynomial multiplication, $(k-1)D+1$ switching bounds, char-3 isometric vs. char-2 two-level flag bounds ($26/9$), and two-level affine exclusion of the $2^{25}$-cut-feasible 26-projection instance.
- **[21. Exact Regrading LPs and Fano Laws on $M_3(\mathbb{F}_3)$, 50-Gadget Plücker Packing, and Non-Convolution Indirect Addressing](21-exact-regrading-lps-fano-laws-and-nonconvolution-indirect-addressing/paper.pdf)** · [`paper.tex`](21-exact-regrading-lps-fano-laws-and-nonconvolution-indirect-addressing/paper.tex) · [`verify.py`](21-exact-regrading-lps-fano-laws-and-nonconvolution-indirect-addressing/verify.py) (`2,551,139` checks)  
  Solves the all-regrading shell LP ($3 - \frac{1}{134m^2}$), constructs a 50-gadget nonlinear Plücker network beating $\mathrm{SP}(D')$ on 26 ternary projections, and proves exact sort-and-scan $B_2$ circuits, operator-span quadratic product bounds, and zero-address-crossing protocols for indirect addressing.

---

<a id="family-04"></a>
### 004. Signed Graph Covers, 2-Torsion Rigidity, and Group-Ring Rank Non-Uniqueness

**What it proves:** Proves unconditional characteristic-$0$ rank collapse ($O(\ln(D+1)/\ln g_{\mathrm{sign}})$) vs. characteristic-$2$ linear pure 2-torsion rank excess $\Delta_{\mathbb{F}_2} = \Omega(N)$ on simple cubic bipartite expanders with optimal logarithmic signed girth $g_{\mathrm{sign}} = \Theta(\log N)$; and constructs a single binary matrix over a free group ring $\mathbb{F}_2[\Gamma]$ ($\ell = 36$) whose normalized $\mathbb{F}_2$-ranks converge to **distinct limits** (gap $\ge 2^{-36}$) along two genuinely nested descending residual normal chains, **refuting Conjecture 2(2)–(3) of Jaikin-Zapirain and Souza**.

**Why it is useful & what it changes:** Resolves a central open question in characteristic-$p$ Lück approximation and profinite group-ring theory—proving that mod-2 asymptotic Betti/rank invariants of free groups are genuinely filtration-dependent rather than intrinsic to the matrix alone, and establishing explicit expanding signed cubic graphs with macroscopic pure 2-torsion homology.

- **[11. Signed Sparse Matrix Rank Asymmetry, Pure 2-Torsion Rigidity, and 2-Group Covers](11-signed-sparse-matrices-and-2torsion-rigidity/paper.pdf)** · [`paper.tex`](11-signed-sparse-matrices-and-2torsion-rigidity/paper.tex) · [`verify.py`](11-signed-sparse-matrices-and-2torsion-rigidity/verify.py) (`80` checks)  
  Proves char-0 collapse, 4-line amenable all-characteristic collapse, Heawood $\mathrm{PG}(2,2)$ pure 2-torsion rigidity, $\mathbb{Z}_2$-homology–cohomology pairing, and exact local-ring $\mathbb{F}_2[G]$ master identities for 2-group covers.
- **[14. Expanding Signed Cubic Graphs and Residual-Chain Rank Non-Uniqueness over $\mathbb{F}_2[\Gamma]$](14-expanding-signed-cubic-graphs-and-residual-chain-rank-limits/paper.pdf)** · [`paper.tex`](14-expanding-signed-cubic-graphs-and-residual-chain-rank-limits/paper.tex) · [`verify.py`](14-expanding-signed-cubic-graphs-and-residual-chain-rank-limits/verify.py) (`186` checks)  
  Constructs expanding signed cubic graphs with exact 2-adic Smith lists $0^{2N-k}2^k$ ($\Delta_{\mathbb{Q}} = 0$, $\Delta_{\mathbb{F}_2} = \Omega(N)$) and refutes Jaikin-Zapirain & Souza Conjecture 2(2)–(3) over $\mathbb{F}_2[\Gamma]$ with gap $\ge 2^{-36}$.

---

<a id="family-05"></a>
### 005. Characteristic-2 Projective Fittings, Sylvester Ranks, and Abelian Functor Dimensions

**What it proves:** Breaks the $10/3$ projective fitting ceiling on $\mathrm{PG}(2,3)$ across all block sizes and all characteristic-2 Sylvester rank functions ($\rho(M)/r \ge 25277/7583 = 10/3 + 1/22749$) and achieves **exponential** projective rank blowup $(1309/1000)^D$ via rectangular supermultiplicativity; proves exact additive functor dimension $d(\ker C) = k - \sigma(C)$ and discovers faithful **irrational** extreme Sylvester ranks $\sigma(c) = (\sqrt{2}-1)/2 \notin \mathbb{Q}$ on $\mathcal{T}_3$; classifies all `898` six-matching Gaussian reader orbits (`897/898` closed to $3\dim X$, breaking binary Fano $8/3$ to $\frac{11}{4}N$); and lifts finite-flag dimension over $\overline{\mathbb{F}}_2$ to linear $d/a^{5/3}$ via Cartier contraction.

**Why it is useful & what it changes:** Introduces positive-primitive (`pp`) abelian functor calculus into matroid and projective-geometry coding lower bounds—turning tiny finite characteristic mismatches ($1/22749$ past $10/3$) into exponential $(1.309)^D$ dimension separations and revealing irrational extremal points in the Sylvester rank simplex of finite algebras.

- **[06. Characteristic-2 Block-Rank Lower Bounds for $\mathrm{PG}(2,3)$](06-char2-pg23-block-rank/paper.pdf)** · [`paper.tex`](06-char2-pg23-block-rank/paper.tex) · [`verify.py`](06-char2-pg23-block-rank/verify.py) (`44` check suites)  
  Proves size-3 rank-10 impossibility over every char-2 field (with explicit $\mathbb{F}_{16}$ rank-11 witness), $10738/3231$ arbitrary-block-size bound, and repaired $\tau:=1$ Shannon+Ingleton barrier across `459,236` checks.
- **[09. 3-Bit Gaussian Crossing Readers and 6-Matching Partition Closures](09-gaussian-crossing-readers-and-partition-closures/paper.pdf)** · [`paper.tex`](09-gaussian-crossing-readers-and-partition-closures/paper.tex) · [`verify.py`](09-gaussian-crossing-readers-and-partition-closures/verify.py) (`25` check groups)  
  Proves exact $3\dim X$ bounds for all 5-generator systems, closes `897/898` six-matching orbits, breaks binary Fano $8/3$ to $\frac{11}{4}N$, and isolates the unique surviving seventh-matching orbit (`Case 6`).
- **[10. Multi-Pencil Determinant Sums, Cartier Contraction, and Finite-Flag Dimension](10-free-determinants-and-finite-flag-dimension/paper.pdf)** · [`paper.tex`](10-free-determinants-and-finite-flag-dimension/paper.tex) · [`verify.py`](10-free-determinants-and-finite-flag-dimension/verify.py) (`75` checks)  
  Proves Cartier contraction to $2^{\lfloor a^{1/5}\rfloor}$, universal `3t - 3` determinant families, and linear finite-flag dimension $d/a^{5/3}$ over $\overline{\mathbb{F}}_2$ ($d/a$ over $\mathbb{F}_2$).
- **[15. Breaking $10/3$ on $\mathrm{PG}(2,3)$ and Exponential $(1309/1000)^D$ Characteristic-2 Sylvester Projective Fittings](15-char2-sylvester-projective-fittings-beyond-ten-thirds-and-exponential/paper.pdf)** · [`paper.tex`](15-char2-sylvester-projective-fittings-beyond-ten-thirds-and-exponential/paper.tex) · [`verify.py`](15-char2-sylvester-projective-fittings-beyond-ten-thirds-and-exponential/verify.py) (`4,095`-dim + `86` intervals)  
  Establishes $\rho(M)/r \ge 25277/7583 > 10/3$ unconditionally for all char-2 Sylvester ranks, $d_{\min}(6) = 21$ over $\overline{\mathbb{F}}_2$, $\mathrm{PG}(3,3) \ge 16004/3265$, and universal exponential $(1309/1000)^D$ growth.
- **[16. Abelian Functor Dimensions, Irrational Extreme Sylvester Ranks on $\mathcal{T}_3$, and $O(m^{-2})$ Flag Rigidity](16-abelian-functor-dimensions-irrational-sylvester-ranks-and-flag-rigidity/paper.pdf)** · [`paper.tex`](16-abelian-functor-dimensions-irrational-sylvester-ranks-and-flag-rigidity/paper.tex) · [`verify.py`](16-abelian-functor-dimensions-irrational-sylvester-ranks-and-flag-rigidity/verify.py) (`28,180` checks)  
  Proves $d(\ker C) = k - \sigma(C)$, constructs faithful extreme rank $\sigma(c) = (\sqrt{2}-1)/2 \notin \mathbb{Q}$ on $\mathcal{T}_3$, and proves universal $M_3 \le (3 - \frac{2}{268m^2})M_1$ flag rigidity in all $\mathbb{F}_2$-linear abelian categories.

---

<a id="family-06"></a>
### 006. Kernel-Star Fano Designs, Multi-Center Projectors, and Characteristic-2 Flags on $M_3(\mathbb{F}_3)$

**What it proves:** Determines the exact minimum binary left-inverse weight $W_{\min}(B_3 \bmod 2) = 21$ and universal $3 - \Theta(m^{-2})$ characteristic-2 flag ceiling on $M_3(\mathbb{F}_3)$; constructs the 14-subobject Fano inequality $\mathcal{N}_2$ and 13-face kernel-star design ($\Lambda_1^{\mathrm{add}} \le 32/11$, $H_3 \le 32\Delta$); proves the collineation/parity obstruction ($4 \nmid 26$) excluding full 13-point two-pair designs and establishes single-star duality ceilings; and establishes an **all-architecture affine lower bound** $\ge 3762 + 2442\sqrt{2} \approx 7215.51 \gg \mathrm{pr}(D')$ on 26 ternary projections via $G_{216}$-symmetrized self-orthogonal $\mathbb{F}_4^3/\mathbb{F}_4^4$ placements.

**Why it is useful & what it changes:** Gives the first characteristic-sensitive subobject and network-coding lower bounds on $M_3(\mathbb{F}_3)$ and ternary projective spaces that hold simultaneously across **every** circuit depth and DAG topology—proving unconditionally that no affine binary network of any architecture can meet the 26-projection demand budget, even though $2^{25}-1$ cut inequalities all pass with positive slack.

- **[07. Characteristic-2 Weighted Flags on $M_3(\mathbb{F}_3)$, Exact $W_{\min}(B_3 \bmod 2) = 21$, and PAV Rigidity](07-char2-flags-m3f3-and-exact-left-inverse/paper.pdf)** · [`paper.tex`](07-char2-flags-m3f3-and-exact-left-inverse/paper.tex) · [`verify.py`](07-char2-flags-m3f3-and-exact-left-inverse/verify.py) (`157` checks)  
  Proves closed-form 6-eigenvalue char-0 exclusion, strict $M_3 < 3M_1$ for all char-2 flags, exact $W_{\min}(B_3 \bmod 2) = 21$, polynomial $\Omega(k^{-17})$ equal-weight gap, and KKT-certified PAV 1-step rigidity.
- **[22. Kernel-Star Fano Designs on $M_3(\mathbb{F}_3)$, Incompatible Rectangle Flags, and Distributed-Control Network Bounds](22-kernel-star-fano-designs-and-distributed-control-network-bounds/paper.pdf)** · [`paper.tex`](22-kernel-star-fano-designs-and-distributed-control-network-bounds/paper.tex) · [`verify.py`](22-kernel-star-fano-designs-and-distributed-control-network-bounds/verify.py) (`1,200,153` checks)  
  Proves $24M_1 - 8M_2 - 3M_3 \ge 0$, $\Lambda_1^{\mathrm{add}} \le 32/11$, and $H_3 \le 32\Delta$ via the 14-object char-2 Fano inequality $\mathcal{N}_2$, $M_3 \le \frac{13}{6}M_1$ for all incompatible tensor-nested rectangle flags, and port-weighted $\Omega(N\sqrt{\log N})$ network bounds.
- **[23. Kernel-Star Parity Obstructions and Duality Ceilings on $M_3(\mathbb{F}_3)$, and All-Architecture Affine Bounds on 26 Ternary Projections](23-kernel-star-ceilings-and-all-depth-affine-bounds-on-ternary-projections/paper.pdf)** · [`paper.tex`](23-kernel-star-ceilings-and-all-depth-affine-bounds-on-ternary-projections/paper.tex) · [`verify.py`](23-kernel-star-ceilings-and-all-depth-affine-bounds-on-ternary-projections/verify.py) (`1,230,451` checks)  
  Proves the $4 \nmid 26$ parity obstruction, parallelogram identity $c_b \le c_f$, exact single-cut LP $3648+1158\sqrt{2}$, all-architecture affine lower bound $\ge 3762+2442\sqrt{2} \gg \mathrm{pr}(D')$ (solving Paper 21 Open Problem 3), and merged-gadget lower bound $\ge 3426 + \frac{36445}{18}\sqrt{2} > \mathrm{pr}(D')$.

---

<a id="family-07"></a>
### 007. Nonlinear Parity Wire Networks, Jordan–Wigner $\mathrm{CAT}(0)$ Collapse, and Circuit Dichotomies

**What it proves:** Constructs nonlinear parity-cancelling $\mathbb{F}_2$ wire networks strictly beating affine floors (`478 < 480` on $K_{4,4}$; `2086`-bit network on 26 projections); proves unimodular ($\det C = 1$) Jordan–Wigner $\mathbb{Z}$-CAR collapse of $\mathbb{C}, \mathbb{R}, \mathbb{Q}, \mathbb{Z}$, and all odd $\mathbb{F}_p$ into $\mathrm{CAT}(0)$ alongside Boolean-semiring $\mathbb{B}$ cut collapse and full `MET_4`/`MET_5`/`MET_6` (`7`/`25`/`296` rays) classification; proves the $\mathbb{F}_2$ Coupled Monogamy Inequality refuting $\theta^+$ and establishing the $S'$ slack-$\ge 1$ wall; proves unconditional full-$B_2$ unpaired-sparsity circuit bounds $s\cdot\mu_{\mathrm{unp}} \ge (\frac{1}{2}-o(1))N\log_2 N$; defeats single-star $K^*$ ceilings on $M_3(\mathbb{F}_3)$ via multi-center projectors ($48/17$, range-2 $356/119$); and proves the **`{0} \cup [1/2, 1]` Entropy-Comparison Dichotomy** and constructive odd-prime $\sqrt{\operatorname{rank}_{\mathbb{F}_p}}$ & dense-ball bridges to superlinear Boolean circuit lower bounds.

**Why it is useful & what it changes:** Establishes a unified geometric-algebraic bridge between tensor-network wire admissibility and unrestricted fan-in-2 Boolean circuit complexity—explaining why characteristic-$2$ parity interference is uniquely capable of escaping $\ell_1$ cuts without $\mathrm{CAT}(0)$ sign obstructions, and reducing superlinear full-$B_2$ circuit lower bounds to sharp, finite, zero-gap threshold crossings.

- **[18. Nonlinear Parity-Cancelling $K_{4,4}$ Networks, Plücker Lower Bounds, and Quadratic Syzygy Barriers](18-nonlinear-parity-wire-networks-k44-plucker-bounds-and-syzygy-barriers/paper.pdf)** · [`paper.tex`](18-nonlinear-parity-wire-networks-k44-plucker-bounds-and-syzygy-barriers/paper.tex) · [`verify.py`](18-nonlinear-parity-wire-networks-k44-plucker-bounds-and-syzygy-barriers/verify.py) (`20,160`-basis + `2^25`-cut suites)  
  Constructs `478 < 480` single-term and `473 < 480` two-term nonlinear parity-cancelling $K_{4,4}$ wire networks, sequential copying selector $6-2\sqrt{2}$, coupled Plücker word-space lower bounds, and the 26-projection strict cut-slack gap $2868\sqrt{3}-924\sqrt{2}-3657 > 3$.
- **[19. Geodesic Branching, Rectangle-Cascade and Markov-Type Wire-Price Ceilings, and Minimum-Size Shape-Blindness](19-geodesic-branching-cascade-barriers-and-markov-type-wire-price-ceilings/paper.pdf)** · [`paper.tex`](19-geodesic-branching-cascade-barriers-and-markov-type-wire-price-ceilings/paper.tex) · [`verify.py`](19-geodesic-branching-cascade-barriers-and-markov-type-wire-price-ceilings/verify.py) (`623,130` checks)  
  Proves branching geodesics of $T_8 \in \mathcal{H}$, sharp rectangle-cascade threshold $C^* = 2\sqrt{2}-2$, $M \le 2^{36}$ bootstrap freezing barrier, sharp $M_3 \le \frac{13}{9}M_1$ negative-type ceiling, $\mathrm{CAT}(0)$ Markov-type-2 $O(\log M)$ walk-comparison ceilings, and minimum-size ($2D-1$) read-once shape-blindness.
- **[24. Jordan–Wigner $\mathrm{CAT}(0)$ Collapse, Boolean-Semiring Metric Cones, Coupled Tight-Cut Monogamy on 26 Ternary Projections, and Unpaired-Sparsity Circuit Bounds](24-jordan-wigner-cat0-collapse-coupled-monogamy-and-unpaired-circuit-sparsity/paper.pdf)** · [`paper.tex`](24-jordan-wigner-cat0-collapse-coupled-monogamy-and-unpaired-circuit-sparsity/paper.tex) · [`verify.py`](24-jordan-wigner-cat0-collapse-coupled-monogamy-and-unpaired-circuit-sparsity/verify.py) (`1,960,638` checks)  
  Proves unimodular Jordan–Wigner $\mathrm{CAT}(0)$ collapse of char $0$ and odd $\mathbb{F}_p$, 4-lock uniqueness of $p=2$, `MET_4/5/6` ray classification (`90` non-polymatroid $K_{3,3}-e$ rays), $\mathbb{F}_2$ Coupled Monogamy refuting $\theta^+$ and proving $\ge \frac{2856675}{782} + \frac{452380}{391}\sqrt{2}$, Mask-Robust Rank-Hybrid Lemma, and unconditional full-$B_2$ unpaired-sparsity bounds.
- **[25. Kernel-Star Ceilings, Multi-Center Bounds on $M_3(\mathbb{F}_3)$, the Entropy-Comparison Dichotomy, and Ternary-Projection Bridges](25-multistar-maschke-ceilings-entropy-comparison-dichotomy-and-projection-bridges/paper.pdf)** · [`paper.tex`](25-multistar-maschke-ceilings-entropy-comparison-dichotomy-and-projection-bridges/paper.tex) · [`verify.py`](25-multistar-maschke-ceilings-entropy-comparison-dichotomy-and-projection-bridges/verify.py) (`23,048` checks)  
  Proves single-star $\mathcal{N}_2$ ceilings ($c_b \ge 3, c_f \ge 10$, cone optimum $11$) and Hesse $\mathbb{F}_{16}^3$ realizations, multi-center $M_3(\mathbb{F}_3)$ bounds ($\Lambda_1^{\mathrm{add}} \le 48/17$, range-2 $356/119$, all-range $\frac{63}{3856m^2+29}M_1$), 26-projection $\mathrm{CAT}(0)$ vs. Hilbert optima and char-2 weighted-flag exclusions, the `{0} \cup [1/2, 1]` entropy-comparison dichotomy, arc-width equivalence, and constructive bridges to superlinear Boolean circuit bounds.
- **[26. Symplectic Spin Realizations, Three-Neighbor Obstructions, Minimal Non-$\ell_1$ Facets, and Masked Routing Circuits](26-symplectic-spin-realizations-three-neighbor-obstructions-and-masked-routing-circuits/paper.pdf)** · [`paper.tex`](26-symplectic-spin-realizations-three-neighbor-obstructions-and-masked-routing-circuits/paper.tex) · [`verify.py`](26-symplectic-spin-realizations-three-neighbor-obstructions-and-masked-routing-circuits/verify.py) (`3,064,743` checks)  
  Breaks single-star $c_b = 3$ on $\mathrm{PG}(2,3)$ via `N23` ($c_b = 56/19$, proving four records on $M_3(\mathbb{F}_3)$ including $\Lambda_1^{\mathrm{add}} \le 149/56$ at $f=0$), constructs 40D $\mathbb{F}_4$ symplectic & $2^{21}$-dim Clifford spin realizations on $H_{81}$ ($M_3/M_1 = 8/3$ at $b=0$) blocked by a single non-Fano matrix, establishes Ratio-2 projective collapse vs. middle-levels escape, reduces odd-prime $\sqrt{\operatorname{rank}_{\mathbb{F}_p}}$ violations to single-network ($K=1$) $M_s(\mathbb{F}_p)$ contractions, proves the universal 3-neighbor 1-term tensor obstruction, $G_{64}$ non-negative-type parity & sharp 3-label ball bounds, minimal non-$\ell_1$ facet dichotomy of $P_{26}$, and linear/nonlinear $r$-bit mask-quotiented unpaired-sparsity bounds paired with extended-BCH, Bruhat–BCH, $(9+o(1))N$ randomized fingerprinting, and Gray-code 3-WI GMW-masked sorting circuits.

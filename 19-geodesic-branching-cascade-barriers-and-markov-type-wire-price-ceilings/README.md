# Geodesic Branching, Rectangle-Cascade and Markov-Type Wire-Price Ceilings, and Shape-Blindness of Minimum-Size Boolean Circuits

**Author:** Gajesh Naik
**Date:** December 2026
**Folder:** `19-geodesic-branching-cascade-barriers-and-markov-type-wire-price-ceilings/`

## Overview

Several approaches to circuit lower bounds replace a circuit by a geometric or combinatorial object and then argue that this object is expensive. Each replacement has a ceiling: a limit on what the method can prove, whatever the circuit. This monograph proves such ceilings, and the structure theorems behind them, for four related methods:

1. homogeneous binary wire prices on the eight sites of $K_{4,4}$;
2. flag placements on the matrix space $M_3(\mathbb F_3)$;
3. lower bounds obtained by comparing random walks in metric spaces;
4. thinning estimates for minimum-size Boolean circuits under paired restrictions.

The paper is self-contained. It defines the wire model, wire prices, CN (Bruhat–Tits) spaces, midpoint completions, copying plans, quadrangle spaces, flags, tensor prices, walk-comparison schemes, label relaxations and locally checked systems, and it proves every theorem. The few statements taken from earlier work are listed under "Imported statements" below. Every finite computation used in a proof is repeated in exact arithmetic by `verify.py`.

## Main results

### Part I: wire prices on eight and nine sites

$T_8$ is the table on the eight sites of $K_{4,4}$ with distance $1$ across the two sides and $\sqrt2$ within a side. It is the table of square roots of ranks of differences of eight matrices of $\mathbb F_9\subset M_3(\mathbb F_3)$. The demand of $2B$ bits on each of its $28$ pairs has price $P_B=(32+24\sqrt2)B$.

- **Multiplicity grouping in reverse.** Suppose a table satisfies the homogeneous inequality $d\cdot D\le\max_j d\cdot S_j+d(\tau)\log_2 k$ on all subsets, and let $L_0$ be a bound on all minimum spanning tree lengths. Then the table scaled by $1/L_0$ satisfies log-sum admissibility.
- **Forced center and branching geodesics.** Let $X$ be any metric space that satisfies the CN inequality and contains $T_8$.
  - All twelve within-side midpoints of $T_8$ coincide in a single point $o$, at distance $1/\sqrt2$ from every site.
  - If $X$ is complete, its geodesics branch at $o$.
  - $T_8$ is not $\ell_1$-embeddable: a hypermetric inequality fails by $9\sqrt2-12>0$.
  - $T_8$ is not Euclidean: Schoenberg's criterion fails by $8>0$.
  - $T_8$ is isometric to eight points of $\mathrm{Star}_4\times_2\mathrm{Star}_4$.
  - A robust version holds for $\varepsilon$-perturbed tables.
  - Assume the midpoint-completion hypothesis. If $T_8$ is homogeneous, then $T_9=T_8\cup\{o\}$ is homogeneous too.
- **The center gives no new eight-site test.** On $T_9$:
  - the one-term cut relaxation still has optimum exactly $64B$, and every optimal fractional supply uses cross pairs only (by complementary slackness);
  - routing through $o$ costs exactly $P_B$;
  - the minimum spanning tree drops from $7$ to $4\sqrt2$;
  - the least cost of a sequential copying plan is still $6-2\sqrt2$.

  On proper sub-configurations the center can lower the copying charge. For three sites on one side and one on the other, the charge drops from $3-\sqrt2/2$ to $3/2+\sqrt2/2$.
- **Rank-sum lemma and the cascade barrier.**
  - For every $n\ge1$ and every split of the $n$-fold Plücker rectangle, the group ranks satisfy $r_1+r_2\ge\Sigma(n)=\sum_s\binom ns2^{\min(s,n-s)}$.
  - Consequently, every parity-cancelling rectangle cascade passes the log-sum test at every selector charge $C\ge C^*=2\sqrt2-2$. This holds for tensor and adaptive cascades, any $n$, any splits, with or without absorption into single networks.
  - The one-bit cascade crosses the test exactly when $C<C^*$.
- **An order barrier for variance bootstrapping.** Take the constants $(A,a)=(1/16,2)$. Then the recursive bootstrap operator satisfies $F(\gamma)>\gamma$ for all $\gamma>0$ at every order $M\le2^{36}$. The proof reduces to the discriminant $(L-4)(L-36)\le0$.

### Part II: quadrangle ceilings on $M_3(\mathbb F_3)$

- **Negative type.** If the kernel of a placement is of negative type, then $M_3\le\frac{13}{9}M_1$, with an explicit equality case. This covers all apartment flag placements, at every range $m$.
- **Seven periods.** In characteristic three, every zero of the kernel is an additive period. If the period space has dimension at least $7$, then $M_3\le\frac{13}{9}M_1$. Both ceilings are attained.

### Part III: ceilings for metric walk comparison

- **Exterior cap.** Every tensor price of an array with legs at $x_1,\dots,x_k$ is at most $J_Y(x)=\inf_z\sum_i d(z,x_i)\le k\sqrt{v(x)}$.
- **Quadratic Poincaré ceiling.** Let a walk on $M$ points have scalar Poincaré constant $C$. In every metric space, $v\le V\le\lceil4C\ln(2M)\rceil^2E_K$.
- **Markov-type ceiling.** In every space of Markov type $2$ with constant $K_2$, $v\le V\le K_2^2\lceil4C\ln(2M)\rceil E_K$. Consequences:
  - metric walk-comparison lower bounds are capped at $O(N\log N)$;
  - they are capped at $O(N\sqrt{\log N})$ if the test spaces have uniform Markov type $2$;
  - any improvement by a factor $(\log\log N)^r$ forces a quantitative failure of uniform Markov type $2$ at time scale $\Theta(\log N)$.
- **Prefix-code neutrality.** Under square-root functionals, the Kraft floor and the Elias-$\delta$ ceiling agree to a factor $1+o(1)$.
- **Center-admitting relaxations are tight.** A single center gives every single-instance label relaxation cost at most $2pn\sqrt{1+\lceil\log_2(2n)\rceil/2}$.

### Part IV: minimum-size circuits under paired restrictions

- **Minimum size $n-1$.** Over the full binary basis, a circuit with $n-1$ gates for a function of all $n$ variables is a read-once formula, and conversely.
- **Split wires.** For every minimum circuit of the paired parity function and every paired restriction, the optimal cost of a locally checked system is half the number of split wires.
- **Shape-blindness.** The bank-ordered chain and the balanced formula are both minimum circuits of size $2D-1$ for the same function.
  - Their optimal costs are $K\ge D+\frac12-\frac3{2p}$ and $K=pD$, a separation by a factor $\Theta(1/p)$.
  - For $p\le\frac12$ and $pD\ge3$, the first exceeds the thinning estimate $C(pD+p^2s)\log_2(2/p)$ by a factor of at least $1/(4Cp\log_2(2/p))$.
  - A variant sampling law, uniform on the accepted set, gives a separation of order $1/(p\log(2/p))$.
- **Dense XOR-fed AND gates.** In minimum circuits these gates survive a $p$-restriction in expected number more than $\frac{25}{64}a$, a factor $\Omega(1/p)$ above $p^2s$.
- **Exact scope.**
  - Degree-one masks trivialize parity.
  - A block candidate has a restricted accepted set of high $\mathbb F_2$-degree, and under the unit mask its cost exceeds $D(1-\frac{3}{2\kappa})$.
  - Under all-or-nothing retention laws, the thinning estimate holds for every circuit of size $O(D\log(2/p))$.

## Imported statements

Everything is proved in the paper except the following, each stated in full where it is used:

1. **The midpoint-completion hypothesis:** every finite admissible table embeds in a complete CN space all of whose finite configurations are homogeneous.
   - It is used only to place the forced center inside a completion.
   - The forced-center theorem itself is unconditional.
2. **The sequential copying selector theorem** from the earlier monograph on nonlinear parity-cancelling networks on $K_{4,4}$.
   - It explains why the copying charge is the relevant charge.
   - The cascade barrier does not depend on it.
3. **Context bounds, not used in any proof:**
   - $\frac{13}{6}\le\Lambda_m\le3-\frac{2}{268m^2}$;
   - the period bound $\frac{65}{28}$ for flag placements;
   - the literature on Markov type $2$.
4. **The edge-site walk construction.** It is described only to fix ideas.
   - The comparison inequality $\sqrt{v}\le a(s)\sqrt{E_H}$ is not proved in the paper. It is part of the definition of a walk-comparison scheme.
   - The ceilings hold for every scheme that satisfies it.

## Files

| File | Content |
|---|---|
| `paper.tex` | LaTeX source. Standard packages only, inline bibliography. |
| `paper.pdf` | Compiled paper. |
| `verify.py` | Exact verification script, standard library only. |
| `README.md` | This file. |

## Building the paper

```
tectonic -X compile paper.tex
```

The source compiles without warnings.

## Running the verification

```
python3 -B -W error verify.py
```

The script uses only the Python standard library. Every number in it is one of:

- an `int`;
- a `fractions.Fraction`;
- an exact element $a+b\sqrt2$ of $\mathbb Q(\sqrt2)$, stored as a pair of rationals with an exact sign test.

Before any check runs, the script parses its own syntax tree. It refuses to run if it finds any of the following:

- floating-point or complex literals;
- division or power operators;
- calls or attributes that could produce floating-point values;
- imports outside a short allow-list;
- a slash character anywhere in its text.

It performs **623,130 exact checks** in about seven seconds and exits with status `0`. Its sections are:

| Tag | Content | Checks |
|---|---|---:|
| `[wire-8]` | difference ranks over $\mathbb F_3$, non-embeddings, star model, robust bounds, CN algebra | 112 |
| `[wire-9]` | cut relaxation, routing, spanning trees, exact copying-plan minima on all subsets, caps | 1,240 |
| `[cascade]` | Plücker relation, block formula vs. flattening ranks, rank-sum lemma, savings, barrier constants | 67,369 |
| `[bootstrap]` | discriminants and entropy bounds of the order barrier | 1,539 |
| `[quadrangle]` | the flag quadrangle identity on small exhaustive instances | 217,774 |
| `[characters]` | shell sizes and the character table of $M_3(\mathbb F_3)$ | 62 |
| `[negtype]` | the negative-type ceiling, its equality case and example | 21 |
| `[periods]` | zeros are periods, pencil lemma, Fourier formula, extreme rays, all ray and rank-pattern cases | 114,139 |
| `[poincare]` | the Poincaré ceiling on the lazy walk of the 3-cube | 78,772 |
| `[constants]` | branch entropy of four permutation branches | 1 |
| `[prefix]` | Elias-$\delta$ lengths and the Kraft floor | 8,967 |
| `[center]` | the center-admitting relaxation bound | 12,288 |
| `[read-once]` | exhaustive check of the read-once characterization on small circuits | 19,202 |
| `[shape]` | split and straddled wires, decoding systems, exact expectations, hand bounds | 78,310 |
| `[dense-and]` | survival probabilities and the ratio bound | 302 |
| `[scope]` | degree-one masks, block candidate, all-or-nothing laws | 23,032 |
| | **Total** | **623,130** |

## Acknowledgments and provenance

- **Claude Opus 5.5** discovered and proved the main results, and verified them exactly with zero floating-point arithmetic:
  - the forced-center and branching theorem for $T_8$ and $T_9$;
  - the rank-sum lemma $r_1+r_2\ge\Sigma(n)$ and the sharp rectangle-cascade barrier $C^*=2\sqrt2-2$;
  - the $\frac{13}{9}$ negative-type and seven-period ceilings;
  - the Poincaré and CAT(0) Markov-type-2 ceilings;
  - the shape-blindness and dense-XOR AND-survival theorems for minimum-size circuits.
- **GPT-6.3-Astra** contributed the upstream frameworks:
  - the parity-cancelling rectangle networks on $K_{4,4}$;
  - the sequential copying selector;
  - the quadrangle flag framework;
  - the paired-restriction survivor inequality.
- **Gemini 4 Neon** contributed architectural synthesis and cross-verification.

The author is responsible for the final text.

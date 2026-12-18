# Exact $3\dim X$ Lower Bounds, 6-Matching Orbit Classification, and Binary Fano Refutation for 3-Bit Gaussian Crossing Readers

**Gajesh Naik** · December 2026

This folder contains a self-contained paper on the exact linear-algebraic crossing complexity of three-bit Gaussian crossing readers. It also contains an exact, float-free script that checks every finite statement in the paper.

| File | Contents |
|---|---|
| `paper.tex` | The paper: LaTeX source, standard packages only, inline bibliography |
| `verify.py` | Standalone verifier: Python 3.10+, standard library only, exact arithmetic |
| `README.md` | This file |

## The model

There are eight hidden states $\Omega=\mathbb F_2^3$.

- $W$ is the 7-dimensional space of functions $\Omega\to\mathbb F_2$ modulo constants.
- $L\le W$ is the span of the three coordinate bits.

A reader keeps a subspace $P\le W\otimes X$ with $X=\mathbb F_2^N$, starting from $P=0$. It can do two things:

- **Pay** for any subspace, at a charge of at least the rank increment.
- **Close for free:** whenever $B\otimes U\subseteq P$ for an allowed mask $U\le X$, add $\mathrm{cl}(B)\otimes U$. Here $\mathrm{cl}(B)$ is the algebra of all functions of the partition of $\Omega$ cut out by $B$.

The **reader law** is $\dim\bigl(P\cap(L\otimes X)\bigr)\le C$, where $C$ is the total charge. In particular, full recovery ($L\otimes X\subseteq P$) costs at least $3\dim X$, and this is tight.

The law fails for arbitrary masks. In the binary Fano configuration, full recovery costs only $\tfrac83\dim X$.

## Main results

- **Theorem A (five arbitrary generators).** Suppose the closure masks are sums of any five subspaces $U_1,\dots,U_5\le X$. Then the reader law holds, so full recovery costs at least $3\dim X$. More generally, the law holds whenever each proper closure premise contains one of at most five fixed four-cell anchors.
- **Theorem B (universal bounds).** With arbitrary masks and payments:
  - full recovery costs at least $\tfrac{1120}{437}\dim X>\tfrac52\dim X$;
  - every history satisfies $\dim D-C\le\tfrac{191}{437}\dim X_D$.

  On $n$ hidden states, complete recovery costs at least $q(n)\dim X$. Here $q(16)=\tfrac{4804800}{1698173}$, $q(n)>3$ for $n\ge 243$, and $q(n)>\tfrac{30003}{10000}$ for $n\ge 255$.
- **Theorem C (breaking the binary Fano value).** Take six generators with $\dim U_i\ge\tfrac12\dim(U_1+\dots+U_6)$. Then full recovery costs at least $\tfrac{11}{4}\dim X>\tfrac83\dim X$. No single joint projection can certify a constant above $\tfrac83$. The proof of that ceiling uses $n=u\times v$ and $\sum_{n\ne0}n_in_j\equiv0\pmod 2$ over the seven normals.
- **Theorem D (three-closure triple potential).** This concerns a six-generator history in the extremal configuration. Its first two proper closures are on masks $A$ and $B$, and $U_*$ is the mask of the first later proper closure that leaves $A+B$. Suppose some triple of states meets at most two cells of each of the three anchor partitions. Then, with arbitrary intermediate payments, $C\ge 2N+\dim(A+B+U_*)$. This triple condition holds for all $1{,}701$ third partitions in the second extremal shape. In the first shape it holds for $1{,}677/1{,}701$; the $24$ exceptions are exactly the bijections $F_0\leftrightarrow F_1$.
- **Theorem E (six perfect-matching anchors).** Six-matching configurations fall into exactly $898$ orbits.
  - For $892$ of them, the reader law holds with arbitrary masks. One- and two-copy projection certificates over $\mathbb F_2$ and $\mathbb F_{16}$ prove this.
  - In the half-mass six-generator model, $897/898$ orbits reach the $3\dim X$ bound.
  - Cases 12 and 14 are closed by the restricted anchor-fiber potential $\Psi_{F_0}(P)=\dim P|_{F_0}-\dim\bigl(J_{F_0}(P)\cap(A+B)\bigr)$. This potential is valid in the six-generator pooled-record anchor model. An explicit boundary example shows that it can increase at a mask outside $A+B$.
- **Theorem F (anatomy of Case 6).** Case 6 is the surviving orbit, made of the matchings $01|23|45|67$, $01|24|36|57$, $01|27|34|56$, $02|17|36|45$, $03|16|24|57$ and $05|14|27|36$.
  - Its endomorphism algebra is $\mathbb F_2I\oplus R$ with $R^2=0$.
  - The radical $R$ picks out a hidden seventh matching $T_3=01|27|36|45$, the unique subspace of maximal King slope $\tfrac{11}{3}$.
  - This slope separates the four orbits with a three-dimensional endomorphism algebra (slope at least $\tfrac72$) from the two-copy orbits (at most $\tfrac{10}{3}$) and from Cases 12 and 14 (exactly $3$).
  - An explicit map $J_0:W\to\mathbb F_{16}^3$ is exact on five of the six anchors. Its failure is confined to the coset $45+M_4$.

**Open problems:**

- Case 6 in the half-mass model.
- Six generators with non-matching anchors beyond Theorem C.
- The exact three-bit coefficient for arbitrary masks, which lies in $[\tfrac{1120}{437},\tfrac83]$.

## Compiling the paper

```sh
tectonic -X compile paper.tex
```

## Running the verifier

```sh
python3 -B -W error verify.py            # parallel worker processes, about 8 s
python3 -B -W error verify.py --serial   # single process, about 20 s
```

The exit status is `0` if and only if all 25 check groups pass. The script uses only integers, `fractions.Fraction`, and arithmetic in GF(2), GF(16) and GF(256).

At startup, a self-check of the script's own syntax tree rejects:

- floating-point literals;
- `float` and `complex` references;
- true division;
- non-literal or negative exponents;
- imports of `math`, `cmath`, `decimal`, `random`, `statistics` or `numpy`.

The script covers:

- the five-generator search and its 533 certificates;
- the 898-orbit classification and its 877 one-copy and 15 two-copy certificates;
- the affine-plane block over GF(256) and the compression recursion;
- the Fano histories and the projection ceiling;
- the shape and coverage counts;
- the anchor-fiber boundary example;
- the Case 6 anatomy.

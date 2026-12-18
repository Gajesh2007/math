# Signed Sparse Matrix Rank Asymmetry, Pure 2-Torsion Rigidity, Amenable Collapse, and Local-Ring 2-Group Covers

**Author:** Gajesh Naik (December 2026)

A *signed sparse matrix* is a pair $(A_0, A_1)$ of sparse matrices with disjoint supports. Its
*doubled matrix* $L_B = \begin{pmatrix} A_0 & A_1 \\ A_1 & A_0 \end{pmatrix}$ is the coefficient
matrix of the associated signed double cover. The paper studies the **rank asymmetry**

$$\Delta_K(A_0,A_1) = \operatorname{rk}_K L_B - 2\operatorname{rk}_K(A_0+A_1),$$

which equals $\operatorname{rk}_K(A_0-A_1)-\operatorname{rk}_K(A_0+A_1)$ when $\operatorname{char}K\neq 2$.
Equivalently $\Delta_K = 2\dim\ker(A_0+A_1) - \dim\ker L_B$, so over a finite field it measures
how far the solution space of the double cover falls short of the square of the base solution
space; over $\mathbb F_2$ it is nonnegative. The motivating question is whether
bounded-degree families with odd-sign girth $g_{\mathrm{sign}}\to\infty$ can have
$|\Delta_K| = \Omega(n)$.

## Main results

- **A. Characteristic-zero collapse; pure 2-torsion equivalence.** This needs no group structure
  or equivariance. If every row and column of $|A_0|+|A_1|$ has $\ell_1$-norm at most $D$, then
  $|\Delta_{\mathbb Q}| \le 32\, n \ln(D+1)/\ln g_{\mathrm{sign}}$. The proof uses trace-moment
  matching, Lück/Cauchy–Binet integrality and a Bernoulli bound. A unimodular identity then shows
  that linear $\Delta_{\mathbb F_2}$ at growing $g_{\mathrm{sign}}$ is equivalent to linear pure
  2-torsion asymmetry $2\tau_2(A_0+A_1)-\tau_2(L_B) = \Omega(n)$.
- **B. Hyperfinite collapse in every characteristic.** For disjoint supports, deleting edges that
  leave a balanced graph bounds $|\Delta_K|$, so $|\Delta_K|/n \to 0$ on hyperfinite families.
  These include planar, minor-free and separator classes, and bounded-load realizations over
  amenable Cayley graphs. The disjoint-support hypothesis cannot be dropped.
- **C. Group hosts.**
  - Location-dependent systems on odd abelian reflection hosts satisfy an
    $n^{1-1/(d-1)}$ bound, provided the shift differences generate the group (this hypothesis is
    necessary).
  - Equivariant odd abelian systems satisfy the sharp bound $\min(m_0,b)$ in non-modular
    characteristic and $2\min(m_0,b)h(P)$ in modular characteristic.
  - Involution hosts with $\operatorname{char}K\nmid|G|$ satisfy the Parseval bound
    $\min(m_0,b)\,n/\sqrt{|\mathrm{cl}(t)|}$.
  - $S_3^r$ in characteristic 2 has the sharp ceiling $\min(m_0,b)\,2^r$.
  - $\mathrm{Dih}(\mathbb Z_3^m)$ over $\mathbb F_3$ carries an explicit system with asymmetry
    $1+T_m \ge 3^m/(2m+1)$. So modular non-abelian hosts escape the $n^{1-\beta/2}$ rate.
- **D. Local kernels and Heawood rigidity.**
  - A binary local-kernel ceiling, assuming disjoint supports.
  - A frustration–rank chain.
  - A $4\times 6$ example showing the ceiling fails in characteristic 3 but is attained in
    characteristic 2.
  - Pure 2-torsion rigidity of the Fano/Heawood pair: $\det A_+ = 24$, $\det A_- = 8$,
    $\tau_2(A_+) = \tau_2(L_B) = 3$ and $\Delta_{\mathbb F_2} = 3 = \dim\ker A$.
- **E. Homology–cohomology pairing.** The cycles $E(w,v)_{ij} = w_i v_j$ satisfy
  $w^T A_1 v = \langle S, E(w,v)\rangle$. Hence $\Delta_{\mathbb F_2}$ depends only on the
  cohomology class of the signing, and an exact random-signing formula follows. For example, a
  random signing is rigid with probability $5/16$ on the Heawood graph and $459/2048$ on the
  Tutte–Coxeter graph.
- **F. Local-ring master identity.** For covers of a rigid binary base by a finite 2-group $G$,
  unit-pivot elimination over the local ring $\mathbb F_2[G]$ gives
  $\Delta_{\mathbb F_2} = k|G| - 2\operatorname{rk}E + \operatorname{rk}(E\tilde B_{22}^{-1}E)$.
- **G. Involution obstructions.**
  - Cycle parity: consider permutation lifts of a base whose even part $A_0$ is invertible and
    whose odd entries $(i_b,j_b)$ satisfy $A_0^{-1}[j_a,i_b] = [a=b]$. For these,
    $\Delta_{\mathbb F_2}$ is the number of odd cycles of the lifting permutations. This gives
    $\Delta_{\mathbb F_2} = O(N/g_{\mathrm{sign}})$ for a fixed base, where $N$ is the size of
    the lift.
  - Smith–Gysin collapse: let $\phi$ be a free involution of a connected graph with no fixed or
    inverted edges. Then $\Delta_{\mathbb F_2}(I,\phi_*) = 1$, while
    $\dim\ker(I+\phi_*) = (b_1+1)/2$.

All proofs are complete and self-contained in `paper.tex`.

## Files

| File | Contents |
| --- | --- |
| `paper.tex` | The paper (single file, inline bibliography). |
| `verify.py` | Exact verification of every finite claim, identity and instance in the paper. |
| `README.md` | This file. |

## Build the paper

```sh
tectonic -X compile paper.tex
```

## Run the verification

```sh
python3 -B -W error verify.py
```

The script uses only the Python 3 standard library and exact arithmetic: integers,
`fractions.Fraction`, modular arithmetic and bit-vector linear algebra over $\mathbb F_2$. At
start-up it inspects its own source and refuses to run if it contains floating-point literals,
`float`/`complex`, true division or negative exponents. It runs 80 checks, finishes in about
one second, prints `ALL 80 CHECKS PASSED`, and exits with status 0. Any failure gives a nonzero
exit status.

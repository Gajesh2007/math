# math

**Author:** Gajesh Naik

Self-contained LaTeX preprints, compiled PDFs, and exact zero-float Python verification scripts for new lower bounds, upper bounds, and exact algorithms in circuit complexity, Boolean formulas, and satisfiability.

Every paper in this repository is self-contained (relying only on cited classical literature and zero external 2026 preprints) and ships with a standalone pure-Python verifier tested under `python3 -B -W error` using exact rational/integer arithmetic only (zero floating-point operations, zero warnings).

## Papers

| # | Directory | Main Results | PDF | Source | Verifier |
|---|---|---|---|---|---|
| 1 | [`01-real-threshold-formulas`](01-real-threshold-formulas/) | **All-Depth Real-Threshold Formulas:** $I(F) \le \frac{13}{4} S \cdot 2^{-\sqrt{(5/26)\log_2 S}}$ and $O((1+\log_2 S)^2 S \cdot 2^{-\sqrt{(4/5)\log_2 S}})$; superlinear `PARITY` and superquadratic $\Omega(N^2 \cdot 2^{\sqrt{(4/5)\log_2 N}}/\log^6 N)$ average-case lower bound in `LOGSPACE` (with mixed-pin extension). | [`paper.pdf`](01-real-threshold-formulas/paper.pdf) | [`paper.tex`](01-real-threshold-formulas/paper.tex) | [`verify.py`](01-real-threshold-formulas/verify.py) (`233,055` checks) |
| 2 | [`02-circuitsat-beyond-3n-and-and-depth-sharpsat`](02-circuitsat-beyond-3n-and-and-depth-sharpsat/) | **Full-$B_2$ `CircuitSAT` Past $3n$ & Bounded/Growing `AND`-Depth `#SAT`:** Direct unrestricted full-$B_2$ `CircuitSAT` breaking $S = 3n$ to $c < 73/24 \approx 3.04167\,n$ (det. poly-space fixed-wire), $3.09313\,n$ (det.), and $19/6 \approx 3.16667\,n$ (rand.); exact det. poly-space `#SAT` in $O^*(2^{\frac{2^d-2}{2^d-1}M})$ for every fixed and growing `AND`-depth $d \le c\log_2\log_2 M$ with unlimited XORs; sharp mod-$2^t$ `#SAT` ($h_D < 1 - \frac{1}{2D}$) and `SETH` barrier at depth $\log_2 n + O(1)$. | [`paper.pdf`](02-circuitsat-beyond-3n-and-and-depth-sharpsat/paper.pdf) | [`paper.tex`](02-circuitsat-beyond-3n-and-and-depth-sharpsat/paper.tex) | [`verify.py`](02-circuitsat-beyond-3n-and-and-depth-sharpsat/verify.py) (`142,262` checks) |
| 3 | [`03-3cnf-fixed-wire-compiler`](03-3cnf-fixed-wire-compiler/) | **Oblivious Fixed-Wire 3-CNF & General CNF Compilation:** Deterministic poly-time linear-size fixed-wire $B_2$ compiler for 3-CNF at $\lfloor 0.26118\,k \rfloor$ (`< 1.1985^k`, beating Peng–Xiao `1.20387^k`) and sharpened 197-vector system strictly below $0.26\,k$ at $\lfloor 0.25949\,k \rfloor$ (`< 1.1971^k`), plus unbounded-width CNF length compiler at $\frac{703}{8040}L$ (`< 1.06248^L`). | [`paper.pdf`](03-3cnf-fixed-wire-compiler/paper.pdf) | [`paper.tex`](03-3cnf-fixed-wire-compiler/paper.tex) | [`verify.py`](03-3cnf-fixed-wire-compiler/verify.py) (`197`+`57` vectors, `160` live formulas) |
| 4 | [`04-depth4-mixed-circuits`](04-depth4-mixed-circuits/) | **Depth-3 & Depth-4 Mixed-Basis Circuits:** $\Omega(N(\log N/\log\log N)^2)$ wire lower bounds for fully mixed shared depth-3 circuits and depth-4 PTF/abelian-equality circuits; $2^{-\Omega(N^{\delta/12})}$ correlation in `LOGSPACE` against unrestricted `SYM` / `THR` / abelian-group `EQ` depth-4 circuits; plus an exact $O(N)$-wire non-abelian Heisenberg `EQ` upper bound proving abelianness is sharp. | [`paper.pdf`](04-depth4-mixed-circuits/paper.pdf) | [`paper.tex`](04-depth4-mixed-circuits/paper.tex) | [`verify.py`](04-depth4-mixed-circuits/verify.py) (`1,661,943` checks) |
| 5 | [`05-demorgan-xor-formulas`](05-demorgan-xor-formulas/) | **De Morgan Formulas over Affine Parities ($\mathrm{DM}\circ\oplus$):** Explicit `LOGSPACE` lower bound $N^2 \cdot 2^{-O(1+\log^* N)}$ via conjugate reflection walks; record explicit formulas (`6`-leaf $\mathrm{IP}_2$, `12`-leaf $\mathrm{IP}_3$, `23`-leaf $\mathrm{IP}_4$, $\frac{4}{3}m^2$); computer-certified $10 \le L_{\mathrm{DM}\circ\oplus}(\mathrm{IP}_3) \le 12$ across all `106` binary topologies; and exhaustive $254 \times 4{,}095$ FWHT discovery of `EXACTLY_1` as the unique cross-gadget Parity-KW root winner. | [`paper.pdf`](05-demorgan-xor-formulas/paper.pdf) | [`paper.tex`](05-demorgan-xor-formulas/paper.tex) | [`verify.py`](05-demorgan-xor-formulas/verify.py) (`21,523` checks) |
| 6 | [`06-char2-pg23-block-rank`](06-char2-pg23-block-rank/) | **Char-2 Block-Rank Lower Bounds for $\mathrm{PG}(2,3)$:** Exact size-3 rank-10 impossibility over every char-2 field + explicit rank-11 witness over $\mathbb{F}_{16}$; affine triangle-injection duality, $63/19$ (with repaired $\tau:=1$ Shannon+Ingleton barrier across `459,236` Ingleton checks), and $10738/3231$ arbitrary block size; canonical $W(13,9)$ weighing matrix ($S^T S = 9 I_{13}$), $2^{26}$ pointed-4-cap TV bound, and certified $m=0$ Farkas records `50117/15024` ($f=0$) and `105715/31738` (arbitrary $f \ge 0$). | [`paper.pdf`](06-char2-pg23-block-rank/paper.pdf) | [`paper.tex`](06-char2-pg23-block-rank/paper.tex) | [`verify.py`](06-char2-pg23-block-rank/verify.py) (`44` check suites) |
| 7 | [`07-char2-flags-m3f3-and-exact-left-inverse`](07-char2-flags-m3f3-and-exact-left-inverse/) | **Char-2 Weighted Flags on $M_3(\mathbb{F}_3)$, Exact $W_{\min}(B_3 \bmod 2) = 21$, & PAV Rigidity:** Closed-form 6-eigenvalue $B_q^T B_q$ char-0 exclusion for all $q \ge 2$ & strict $M_3 < 3 M_1$ for all char-2 flags; exact minimum binary left-inverse weight $W_{\min}(B_3 \bmod 2) = 21$; polynomial $\Omega(k^{-17})$ equal-weight gap (collapsing $27379^{-k^3}$); KKT-certified PAV 1-step rigidity (`0/26` across `2,730` flags), Veronese $F_7^-$ minor, macroscopic bulk violations, and three atomless barriers. | [`paper.pdf`](07-char2-flags-m3f3-and-exact-left-inverse/paper.pdf) | [`paper.tex`](07-char2-flags-m3f3-and-exact-left-inverse/paper.tex) | [`verify.py`](07-char2-flags-m3f3-and-exact-left-inverse/verify.py) (`157` checks) |
| 8 | [`08-square-zero-polynomials-and-cubics`](08-square-zero-polynomials-and-cubics/) | **Square-Zero Bilinear Systems, Depth-Free Cubics & Formulas over Small Parities:** Tight bounded-`AND`-depth $\Theta(N^{3/2})$ / $\Theta(N^{1+1/96})$ / $\Theta(N\log^6 N)$ bounds & exact depth-$\lfloor\log_2 N\rfloor+1$ / $O(N^2/D)$ universal barriers; depth-free $\Omega(N^{4/3})$ and $\Omega(N^2)$ lower bounds absorbing unbounded-degree data multipliers; $\Omega_\varepsilon(N^{3-\varepsilon}/w^{2-\varepsilon/2})$ for $\mathrm{DM}\circ\mathrm{XOR}_{\le w}$, bounded-`XOR`-depth full-$B_2$ formulas past $N^2$, and all-depth `THR` $\circ\mathrm{XOR}_{\le w}$ ($\Omega(N^2/(w\log^2 N))$). | [`paper.pdf`](08-square-zero-polynomials-and-cubics/paper.pdf) | [`paper.tex`](08-square-zero-polynomials-and-cubics/paper.tex) | [`verify.py`](08-square-zero-polynomials-and-cubics/verify.py) (`599,085` checks) |
| 9 | [`09-gaussian-crossing-readers-and-partition-closures`](09-gaussian-crossing-readers-and-partition-closures/) | **3-Bit Gaussian Crossing Readers & 6-Matching Orbit Classification:** Exact $3\dim X$ bound for all 5-generator systems (`533` residual tuples) and universal crossing bounds (`1120/437 > 5/2`, `> 3.0003` at `255+` states); exhaustive classification of all `898` six-matching orbits (`897/898` closed to $3\dim X$); breaking the binary Fano `8/3` barrier to $\frac{11}{4}N$; `1,701`-partition triple potential $C \ge 2N + \dim(A+B+U_*)$; and anatomy of the sole surviving orbit `Case 6` (hidden 7th matching $T_3$, King slope `11/3`). | [`paper.pdf`](09-gaussian-crossing-readers-and-partition-closures/paper.pdf) | [`paper.tex`](09-gaussian-crossing-readers-and-partition-closures/paper.tex) | [`verify.py`](09-gaussian-crossing-readers-and-partition-closures/verify.py) (`25` check groups) |

### Related Repository
- [`Gajesh2007/superlinear-circuit-bounds`](https://github.com/Gajesh2007/superlinear-circuit-bounds) — Sharp 2D-grid superlinear circuit lower bounds in `SPACE[O(n)]` / `ATIME[O(n)]` and an elementary spectrum-free lower bound in `P`.

## Verify Everything Locally

Run all five exact zero-float verification suites (`> 2.05 million` checks, pure Python 3 stdlib, `< 10 seconds` total):

```bash
python3 -B -W error verify_all.py
```

Compile any paper's PDF from LaTeX using [`tectonic`](https://tectonic-typesetting.github.io/) (or `pdflatex`):

```bash
cd 01-real-threshold-formulas && tectonic -X compile paper.tex
```

## Methodology & Model Attribution

These papers were produced through an AI-assisted mathematical research and adversarial verification workflow directed by Gajesh Naik. Across the five papers, initial discoveries, tightenings, formalizations, and independent cold-start adversarial audits were carried out collaboratively by **GPT-6.3-Astra**, **Gemini 4 Neon**, **Gemini 4 Hydrogen**, and **Claude Opus 5.5**. Each paper includes a dedicated **Acknowledgments and Provenance** section recording the exact per-model contributions and audit repairs incorporated into the final proofs.

## License

MIT License — see [`LICENSE`](LICENSE).

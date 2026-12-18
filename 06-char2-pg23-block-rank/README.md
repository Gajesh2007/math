# Characteristic-2 Block-Rank Lower Bounds for the Projective Plane PG(2,3)

**Author:** Gajesh Naik, December 2026

A *fitting* of PG(2,3) of block size `r` is a 13 x 13 array of `r x r` blocks (rows = lines,
columns = points) that vanish on incident pairs and are invertible on non-incident pairs.
Over F_3 the rank can be `3r`. Over fields of characteristic two the plane is not representable,
and this paper studies how much larger the rank must be.

## Main results

**Proved unconditionally** (complete proofs in `paper.tex`):

- **Edge bound.** Every characteristic-2 fitting has `rank >= 13r/4`. The proof is an Edge Lemma
  in anti-flag charts that uses `1 + 1 = 0`.
- **Explicit fittings.** The paper gives a scalar fitting of rank 4 over F_4 and an explicit fitting
  of block size 2 and rank 7 over F_16, so `13/4 <= c_2 <= 7/2`. Their direct sum is an explicit
  fitting of block size 3 and rank 11 over F_16.
- **Affine triangle injection.** `dim(P_{R1} + P_{R2} + P_{R3}) >= r - d` for every affine
  triangle. The characteristic-2 triangle identity reaches exactly the affine triangles
  (72/72 triangles, 0/36 concurrent triples, 0/112 triples with a parallel pair).
  A Ceva refinement gives `r - u <= q - alpha`.
- **Lattice inequalities** (T1), (T2), (R), (E), (W), (G), the face relations, and the bounds
  `beta >= r - 3q + 2 alpha` and `b <= w`.
- **Size three.** Rank 11 is attained (above). The star lemma (every point has at most two
  deficient stars) and the global counting / forbidden-4-cycle combinatorics are proved. The
  perspectivity parity of an opposite 4-cycle equals its quadratic-character sign.
- **The chart frustration matrix is W(13,9).** The signed opposite matrix `S` of the F_4 Hesse
  charts equals `D Q D` with `Q = chi(x . L)`. Hence:
  - `S S^T = S^T S = 9 I`;
  - the 4-cycle sign law: 468 cycles with sign +1 and 702 with sign -1;
  - every sign assignment frustrates at least 39 of the 117 opposite pairs (288 minimisers);
  - the point marginal is within total variation `1/sqrt(32) < 8/45` of uniform (`2025 < 2048`);
  - Hesse configurations are PGL_3(F_4) centre-independent (234/234).
- **Barriers.** These are exact LP-optimality points.
  - The 51-orbit AG(2,3) polymatroid barrier at 63/19 with `tau := 1` satisfies all 67,596
    elemental Shannon inequalities and 459,236 checked Ingleton instances (259,236 structured
    instances plus 200,000 deterministic pseudo-random block instances; a sample, not the full family).
  - The tight point at 10738/3231 shows that bound is optimal for the inequalities it uses.

**Conditional records** (exact integer certificates). Each is proved as an implication from
explicitly stated local hypotheses, (L1), (L2), (C), (Pair) and the chart inequalities
(Ch1)-(Ch4). Those hypotheses are *not* proved in this paper.

| bound on rank/r | value | hypotheses used |
|---|---|---|
| 63/19 | 3.31578... | (L1), (L2) |
| 10738/3231 | 3.32342... | (L1), (L2), (C), (Pair) |
| 105715/31738 (when m = 0, any f) | 3.33086... | (L1), (C), (Ch1), (Ch2), (Ch4) |
| 50117/15024 > 10/3 (when m = f_1 = 0) | 3.33579... | (L1), (C), (Ch1), (Ch2), (Ch3) |

For block size three, rank 10 is excluded under the local classification hypothesis stated in
Section 7 of the paper. Rank 11 is attained unconditionally, so the least rank for block size
three is 10 or 11, and it is 11 under that hypothesis. Section 11 of the paper tabulates exactly
what is proved and what is assumed.

## Files

- `paper.tex` is the paper (standard LaTeX packages; bibliography inline).
- `verify.py` is a standalone exact verifier (Python 3 standard library only, zero floats).

## Build and verify

```sh
tectonic -X compile paper.tex
python3 -B -W error verify.py
```

`verify.py` runs 44 checks in about one second and exits with status 0. It covers the incidence
and triangle censuses, the Ceva census, the ordering lemma, the explicit fittings over F_4 and
F_16 (block sizes 1, 2 and 3; ranks 4, 7 and 11), every integer
certificate, the barrier vectors (orbits, Shannon, Ingleton), the F_4 pairing and the weighing
matrix, the 4-cycle law, the frustration minimum, the TV algebra, the pointed 4-caps, the Hesse
facts and the size-three combinatorics. At start-up an AST self-check asserts that the script has
no float literals, no `float` calls, no true division `/`, and no `math`/`random` imports.

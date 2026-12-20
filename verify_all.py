#!/usr/bin/env python3
"""Run all standalone zero-float verification scripts in Gajesh2007/math."""
from pathlib import Path
import subprocess
import sys
import time

PAPERS = [
    "01-real-threshold-formulas",
    "02-circuitsat-beyond-3n-and-and-depth-sharpsat",
    "03-3cnf-fixed-wire-compiler",
    "04-depth4-mixed-circuits",
    "05-demorgan-xor-formulas",
    "06-char2-pg23-block-rank",
    "07-char2-flags-m3f3-and-exact-left-inverse",
    "08-square-zero-polynomials-and-cubics",
    "09-gaussian-crossing-readers-and-partition-closures",
    "10-free-determinants-and-finite-flag-dimension",
    "11-signed-sparse-matrices-and-2torsion-rigidity",
    "12-kummer-inversion-schmidt-rank-and-causal-barriers",
    "13-smooth-fourier-potentials-and-quadratic-affine-leaf-formulas",
    "14-expanding-signed-cubic-graphs-and-residual-chain-rank-limits",
    "15-char2-sylvester-projective-fittings-beyond-ten-thirds-and-exponential",
    "16-abelian-functor-dimensions-irrational-sylvester-ranks-and-flag-rigidity",
    "17-arbitrary-depth-sharpsat-and-circuitsat-beyond-3157n",
    "18-nonlinear-parity-wire-networks-k44-plucker-bounds-and-syzygy-barriers",
    "19-geodesic-branching-cascade-barriers-and-markov-type-wire-price-ceilings",
    "20-characteristic-barriers-two-level-flags-and-multiplicative-complexity-of-shifts",
    "21-exact-regrading-lps-fano-laws-and-nonconvolution-indirect-addressing",
    "22-kernel-star-fano-designs-and-distributed-control-network-bounds",
    "23-kernel-star-ceilings-and-all-depth-affine-bounds-on-ternary-projections",
    "24-jordan-wigner-cat0-collapse-coupled-monogamy-and-unpaired-circuit-sparsity",
    "25-multistar-maschke-ceilings-entropy-comparison-dichotomy-and-projection-bridges",
    "26-symplectic-spin-realizations-three-neighbor-obstructions-and-masked-routing-circuits",
    "27-six-site-cat0-subspace-cones-root-entropy-plucker-laws-and-octagon-chord-obstructions",
    "28-unit-supply-polynomial-chain-obstructions-octahedral-matching-rates-and-ternary-cayley-cat0-cones",
    "29-ordinary-cube-gaussian-width-decay-beyond-hilbert-tree-cosets-and-shared-wire-circuit-fibers",
    "30-partial-transpose-rank-dichotomies-unrestricted-ternary-matrix-bounds-and-multi-hop-lookup-entropy",
    "31-tangent-versus-lipschitz-gaussian-widths-sparse-matrix-pinches-and-thirty-four-label-flag-obstructions",
    "32-symplectic-majority-ceilings-all-range-abelian-category-bounds-and-uniform-subspace-cone-gaps",
    "33-quintic-autotopism-rigidity-seven-site-enlargement-impossibility-and-diffuse-flag-mass-bounds",
    "34-unconditional-symplectic-spin-tensorization-exterior-f4-flag-hierarchies-and-walk-duality-barriers",
    "35-partial-transpose-exterior-bounds-off-geodesic-ternary-contacts-and-eight-site-defect-ceilings",
    "36-dual-annihilator-gaussianization-seven-site-column-rigidity-and-index-coding-circuit-anatomy",
    "37-shifted-exterior-spin-ceilings-spike-free-gaussianization-and-catalan-lookup-circuit-rank",
    "38-seven-site-global-syzygies-ternary-three-cycle-ceilings-and-five-site-kernel-restriction-bounds",
    "39-projective-three-space-non-embeddability-symplectic-sliver-closures-and-partial-transpose-rank-floors",
    "40-super-pi-over-two-projective-ranks-four-row-centralizer-impossibility-and-symplectic-mixture-closures",
    "41-intrinsic-projective-plane-flag-obstructions-five-site-balanced-concavity-and-quadratic-ram-circuit-bounds",
    "42-universal-double-centralizer-rigidity-lagrangian-sliver-parity-closures-and-ternary-triad-defect-ceilings",
    "43-partial-transpose-complement-duality-noncommutative-projective-plane-groups-and-symplectic-cocycle-rigidity",
    "44-idempotent-superoperator-transpose-ranks-laurent-border-rank-phase-transitions-and-boolean-baur-strassen-dichotomies",
    "45-noncommutative-projective-plane-group-anatomy-master-kernel-cancellation-ceilings-and-geodesic-non-fano-sliver-closures",
    "46-rank-three-partial-transpose-closures-five-site-fold-breakers-and-universal-single-site-nonaffinity",
    "47-harder-narasimhan-partial-transpose-theorems-f64-projective-plane-distortions-and-all-odd-order-group-collapses",
    "48-boolean-baur-strassen-separations-coupled-three-threshold-rigidity-and-symplectic-lagrangian-barriers",
    "49-eight-site-cube-duals-past-edge-potentials-surjective-gl7-reductions-and-garland-wire-cone-dichotomies",
    "50-bipartite-star-laurent-separations-sub-ten-ternary-ray-ceilings-and-infinite-dihedral-group-closures",
    "51-four-relator-projective-plane-closures-eight-site-cube-cascades-and-squared-tree-metric-cones",
    "52-graph-quadratic-multiplicative-laws-stationary-tangent-hulls-and-lagrangian-witness-barriers",
    "53-group-ring-nullstellensatz-stability-five-point-tree-product-separations-and-symplectic-family-closures",
    "54-nonconstant-pole-flag-closures-eight-site-cube-collapses-and-metric-wedge-phase-transitions",
    "55-bipartite-star-intersection-rigidity-cut-feasible-cube-closures-and-segment-wedge-equivalences",
    "56-unrestricted-clique-quadratics-four-level-flag-closures-and-lagrangian-extension-witnesses",
    "57-nonlinear-star-separations-four-level-topological-closures-and-unrestricted-envelope-pairs",
    "58-projective-plane-garland-gaps-multilayout-rademacher-floors-and-multicopy-symplectic-closures",
    "59-four-row-wire-collapses-tangent-cone-garland-upgrades-and-all-invertible-cube-closures",
    "60-unrestricted-tau-two-quadratics-six-level-projective-plane-closures-and-zerosum-symplectic-cancellations",
    "61-koszul-hurwitz-transpose-splittings-rank-delta-graph-quadratics-and-symplectic-holonomy-closures",
    "62-all-finite-level-projective-plane-closures-equivariant-garland-gaps-and-positive-slack-star-collapses",
    "63-generalized-polygon-flag-cones-unrestricted-cube-closures-and-pure-split-sliver-normal-forms",
    "64-all-finite-level-topological-flag-closures-exact-square-transpose-separations-and-triangular-fixed-space-bounds",
    "65-three-block-sliver-barriers-boolean-cycle-quadratic-reductions-and-staircase-transpose-multiplicities",
    "66-four-level-morita-rigidity-three-dimensional-cube-spillage-and-zorn-octonion-transpose-splittings",
    "67-all-graph-quadratic-complexity-closures-symplectic-fourteen-profile-kills-and-nonantipodal-garland-gaps",
    "68-octahedral-multiplicity-floors-symplectic-thirteen-profile-closures-and-symmetry-free-masking-compilers",
    "69-triangular-unit-diagonal-splittings-twisted-morita-rigidity-and-exact-octonion-transpose-ranks",
]


def main() -> int:
    root = Path(__file__).resolve().parent
    t0 = time.monotonic()
    for name in PAPERS:
        paper_dir = root / name
        script = paper_dir / "verify.py"
        if not script.is_file():
            print(f"[MISSING] {script}", file=sys.stderr)
            return 1
        print(f"\n==================== {name} ====================")
        s0 = time.monotonic()
        res = subprocess.run(
            [sys.executable, "-B", "-W", "error", "verify.py"],
            cwd=str(paper_dir),
            check=False,
        )
        dt = time.monotonic() - s0
        if res.returncode != 0:
            print(f"[FAIL] {name} exited with {res.returncode} ({dt:.2f}s)", file=sys.stderr)
            return res.returncode
        print(f"[PASS] {name} ({dt:.2f}s)")
    total = time.monotonic() - t0
    print(f"\nALL {len(PAPERS)}/{len(PAPERS)} VERIFICATION SUITES PASSED ({total:.2f}s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

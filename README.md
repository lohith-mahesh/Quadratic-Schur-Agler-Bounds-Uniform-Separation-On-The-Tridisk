# Tridisk Schur–Agler Formalization

**All numbered results (2.1–10.2) are kernel-checked in Lean `v4.19.0`, with zero `sorry`s and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The unrestricted equality $C_2(3)=\gamma$ remains open.**

Lean 4 formalization of the results in *Quadratic Schur–Agler bounds and uniform separation on the tridisk*. This repository contains the formal development and its documentation.

## Build

With Elan installed, use the pinned versions in `lean-toolchain` and `lake-manifest.json`:

```sh
lake exe cache get
lake build
lake env lean Tridisk/Verification/Axioms.lean
```

The cache is optional; without it, Lake builds the dependencies from source. The development uses kernel-checked proofs. Computational checks prove the specified acceptance predicates; a numerical check does not substitute for the proof that its predicate implies the corresponding analytic conclusion.

## Scope

See the [Theorem Index](Documentation/Theorem%20Index.md) for each manuscript statement, its dependencies, and its current status. The homogeneous problem, the real graded family, and the free fourth-coordinate relaxation are separate statements.

## Credits

The theorem index tracks the cited ingredients used by the manuscript. The joint-range convexity theorem is due to L. Brickman, [On the field of values of a matrix](https://doi.org/10.1090/S0002-9939-1961-0122827-1). The three-digit rank construction used in the nilpotent witness argument is due to S. K. Ray, [arXiv:2612.33651v1](https://arxiv.org/abs/2612.33651v1). The equilateral witness and its symmetric-family value are due to A. Grinshpan, D. S. Kaliuzhnyi-Verbovetskyi, and H. J. Woerdeman, [Remark 6.2](https://doi.org/10.1007/s11785-012-0262-6).

The triangle construction for the bilinear moments in Section 6 follows Continuable Intelligence, [The quadratic von Neumann constant of triples of real Varopoulos operators](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/2185e6dfbf6b2d7a5f1c774fdcbbd717f4c3d009/problems/varopoulos-quadratic-constant). The Hermitian covariance bounds and the matrix-level compression are proved separately.

# Tridisk Schur–Agler Formalization

The Lean development uses the pinned `v4.19.0` toolchain. For the unrestricted quadratic tridisk constant, the checked bounds are $\gamma \le C_2(3) \le 1.23798$; the exact value remains open.

Lean 4 formalization of the results in *Quadratic Schur–Agler bounds and uniform separation on the tridisk*. This repository contains the formal development, [manuscript v10](Quadratic%20Schur%E2%80%93Agler%20Bounds%20%26%20Uniform%20Separation%20On%20The%20Tridisk%20Research%20Manuscript.pdf), and its documentation.

## Build

With Elan installed, use the pinned versions in `lean-toolchain` and `lake-manifest.json`:

```sh
lake exe cache get
lake build
lake env lean Tridisk/Verification/Axioms.lean
```

The cache is optional; without it, Lake builds the dependencies from source. The final command audits the axiom dependencies of the project theorems exposed by `import Tridisk`. The Lean build checks proofs of the certificate acceptance predicates and the implications from those predicates to the stated bounds. The independent Python replays below check the finite data, not those implications.

## Scope

See the [Theorem Index](Documentation/Theorem%20Index.md) for the correspondence between manuscript statements and Lean declarations, including intermediate results and qualifications where the formal statement differs from the printed one. The main `Tridisk` import exposes the v10 additions, including full permutation symmetry and the explicit pinned rigidity radius `1/4000`. The homogeneous problem, the real graded family, and the free fourth-coordinate relaxation are separate statements.

## Replay the manuscript certificates

The manuscript PDF embeds `certificates.zip`. Download the PDF, then extract the attachment with a PDF viewer that supports embedded files, or run the following from the repository root with Poppler's `pdfdetach`, `unzip`, and Python 3 (with `venv` and `pip`) installed:

```sh
pdfdetach -savefile certificates.zip -o certificates.zip \
  'Quadratic Schur–Agler Bounds & Uniform Separation On The Tridisk Research Manuscript.pdf'
unzip certificates.zip -d certificate-replay
cd certificate-replay
python3 -m venv .venv
.venv/bin/python -m pip install numpy sympy
.venv/bin/python verify_slice.py
.venv/bin/python verify_symmetry.py
.venv/bin/python verify_pinned.py
```

Do not use `python -O`: the checkers use assertions. Once the dependencies are installed, the checks run offline. Expected results:

| Replay | What it checks |
| --- | --- |
| `verify_slice.py` | Excess over one of `11899/50000`, giving the certified bound `61899/50000 = 1.23798`. |
| `verify_symmetry.py` | A large-parameter certificate with 329 vertices and 212 rectangles, giving a cap strictly below `49/40`. The small-parameter argument is analytic. |
| `verify_pinned.py` | The scalar contact and level-four dual squared value `448/3`, and the level-three primal squared value `15128787/100000`. |

The archive's own README lists further diagnostics. The replays are independent of the Lean build.

## Literature comparison

For the real Varopoulos subclass on the tridisk, Gupta and Ray in [arXiv v2, Remark 3.5](https://arxiv.org/pdf/1611.06726v2#page=11) report the earlier Holbrook–Schoch value as `1.2313`; [arXiv v3, Remark 3.6](https://arxiv.org/pdf/1611.06726v3#page=17) and the [published Remark 3.6](https://www.numdam.org/article/AIF_2018__68_6_2613_0.pdf#page=18) report `1.2323`. At the literal mixed-monomial coefficient `−2.5959` mentioned in those remarks (with square coefficients one), Proposition 2.3 and equation (2) of the manuscript give a ratio of approximately `1.231274`. This calculation is for the stated coefficient, not a verification of the unpublished result. Neither reported decimal is an input to the manuscript's bounds or the Lean development.

## Credits

The theorem index tracks the cited ingredients used by the manuscript. The joint-range convexity theorem is due to L. Brickman, [On the field of values of a matrix](https://doi.org/10.1090/S0002-9939-1961-0122827-1). The three-digit rank construction used in the nilpotent witness argument is due to S. K. Ray, [arXiv:2612.33651v1](https://arxiv.org/abs/2612.33651v1). The equilateral witness and its symmetric-family value are due to A. Grinshpan, D. S. Kaliuzhnyi-Verbovetskyi, and H. J. Woerdeman, [Remark 6.2](https://doi.org/10.1007/s11785-012-0262-6).

The triangle construction for the bilinear moments in Section 6 follows Continuable Intelligence, [The quadratic von Neumann constant of triples of real Varopoulos operators](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/2185e6dfbf6b2d7a5f1c774fdcbbd717f4c3d009/problems/varopoulos-quadratic-constant). The Hermitian covariance bounds and the matrix-level compression are proved separately.

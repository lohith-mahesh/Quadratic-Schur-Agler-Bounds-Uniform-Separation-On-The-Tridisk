import Tridisk.ContactGeometry.OrdinaryRawNeighborhood
import Tridisk.Homogeneous.CertifiedSharpBound

/-! # The small-positive-linear corollary (§7.2)

The homogeneous sharp theorem identifies the limiting orbit, and the
strict orbit-neighborhood theorem supplies uniform strictness off that face.
-/

namespace Tridisk.ContactGeometry

open MvPolynomial FiniteMoments
open scoped ENNReal

theorem homogeneousSharpIngredients : HomogeneousSharpIngredients :=
  ⟨homogeneousPolynomial_schurAgler_upper, fun q hq hq0 he =>
    (homogeneousPolynomial_equality_iff_equilateral_orbit q hq hq0).mp he⟩

/-- Scalar-normalized quadratics with a sufficiently small, nonzero linear
part have Schur–Agler to scalar norm ratio strictly below the sharp
homogeneous value. -/
theorem smallPositiveLinear_strict :
    ∃ η > 0, ∀ p : Polynomial 3, p.totalDegree ≤ 2 → polydiskNorm p = 1 →
      0 < (polydiskNorm (homogeneousComponent 1 p)).toReal →
      (polydiskNorm (homogeneousComponent 1 p)).toReal ≤ η →
      pinnedNorm 2 p < ENNReal.ofReal gamma :=
  smallLinear_of_homogeneousSharp homogeneousSharpIngredients

end Tridisk.ContactGeometry

import Tridisk.FreeCoordinate.FourContactOrbitCovariance
import Tridisk.FreeCoordinate.FourContactAngularBound

/-! The certified canonical curvature applies to each symmetry image,
with the same squared angular speed. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex Certificates.PinnedDual
open scoped BigOperators

theorem angularSecond_canonical_orbit_strict (s : Fin 4) (u v : Fin 3 → ℝ)
    (hu : CanonicalBox u) :
    angularSecond exactCoefficient (orbitAction s (canonicalPoint u)) (orbitDirection s v) ≤
      -(1 / 2000 : ℝ) * ∑ j, (v j)^2 := by
  let p := canonicalPoint u
  have hp (j : Fin 3) : ‖p j‖ = 1 := chart_norm _ _
  have h := angularSecond_perturbation (orbitAction s p) (orbitDirection s v) (orbitAction_unit s p hp)
  rw [angularSecond_scaled_base, angularSecond_base_orbit, angularSecond_base, orbitDirection_sq_sum] at h
  have hbase : qform (angularMatrix p) v ≤ -(1 / 1000 : ℝ) * ∑ j, (v j)^2 :=
    angularMatrix_peak_strict 2 u v hu
  have hprod := mul_le_mul_of_nonneg_left hbase (sq_nonneg baselineScale)
  have hconst : baselineScale ^ 2 * (-(1 / 1000 : ℝ)) + 64 / 10 ^ 15 ≤ -(1 / 2000 : ℝ) := by
    norm_num [baselineScale, transferNumerator, transferScale]
  have hs0 : 0 ≤ (∑ j, (v j)^2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlast := mul_le_mul_of_nonneg_right hconst hs0
  refine h.trans (le_trans (add_le_add_right hprod _) ?_)
  rw [show baselineScale ^ 2 * (-(1 / 1000 : ℝ) * ∑ j, (v j)^2) +
      (64 / 10 ^ 15 : ℝ) * ∑ j, (v j)^2 =
      (baselineScale ^ 2 * -(1 / 1000 : ℝ) + 64 / 10 ^ 15) * ∑ j, (v j)^2 by ring]
  exact hlast

end Tridisk.FreeCoordinate.FourContact

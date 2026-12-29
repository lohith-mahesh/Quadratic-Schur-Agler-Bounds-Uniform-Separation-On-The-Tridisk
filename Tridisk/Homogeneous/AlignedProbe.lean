import Tridisk.Homogeneous.RealLeadingTorus
import Tridisk.Homogeneous.TrianglePerturbation

/-! A phase-aligned distinguished-side torus point gives the exact
scalar probe lower bound. -/

namespace Tridisk

open scoped Matrix ENNReal
open Certificates.TriangleDerivativeChecks

theorem probeF_le_of_distinguished_side
    (p : Polynomial 3) (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : Wᴴ * W = 1)
    (d : Fin 3 → ℝ) (hd : ∀ i, 0 ≤ d i) (hD : ∑ i, d i = 1)
    (t : ℝ) (S : ℝ)
    (hq : ∀ v : Torus 3, let Y := weightedUnitaryCoordinates W d v.val
      MvPolynomial.eval v.val p = Y 0 ^ 2 + Y 1 ^ 2 + (t : ℂ) * Y 2 ^ 2)
    (hS : ∀ v : Torus 3, ‖MvPolynomial.eval v.val p‖ ≤ S)
    (j : Fin 3) (z : Torus 3) {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 < ‖weightedTriangleMatrix W d 2 j‖)
    (hz : leadingPairTest (weightedTriangleMatrix W d) z.val = 0)
    (hA : weightedTriangleMatrix W d 2 j * z.val j = -(‖weightedTriangleMatrix W d 2 j‖ : ℂ))
    (hY : (weightedTriangleMatrix W d *ᵥ z.val) 2 = (h : ℂ)) :
    probeF h ‖weightedTriangleMatrix W d 2 j‖ (d j) ≤ S := by
  let R := weightedTriangleMatrix W d
  let a := ‖R 2 j‖
  obtain ⟨v,u,x,y,hu,hv,hx,hy⟩ := exists_realLeading_torus_rotation R z hz
  have hR (w : Torus 3) : R *ᵥ w.val = weightedUnitaryCoordinates W d w.val :=
    weightedTriangleMatrix_mulVec W d w.val
  have hY' : weightedUnitaryCoordinates W d v.val 2 = -(h : ℂ) * (-u) := by
    rw [← hR v, hv, Matrix.mulVec_smul]
    change u * (R *ᵥ z.val) 2 = _
    have H : (R *ᵥ z.val) 2 = (h : ℂ) := hY
    rw [H]
    ring
  have hA' : R 2 j * z.val j = -(a : ℂ) := hA
  have hC : weightedUnitaryColumn W d v.val j 2 = (a : ℂ) * (-u) := by
    rw [weightedUnitaryColumn_apply, hv]
    change W 2 j * ((Real.sqrt (d j) : ℂ) * (u * z.val j)) = _
    calc
      _ = u * (R 2 j * z.val j) := by unfold R weightedTriangleMatrix; ring
      _ = _ := by rw [hA']; ring
  rw [hR v] at hx hy
  exact triangle_probe_of_aligned_torus p W hW d hd hD v j x y h a t S (-u)
    (by simpa using hu) hh ha hx hy hY' hC hq hS

end Tridisk

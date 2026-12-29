import Tridisk.Homogeneous.DistinguishedSide
import Tridisk.Homogeneous.TriangleHeight

/-! Rotate a torus test point into the real-leading gauge and derive the
coarse norm estimate. This only uses the vanishing of the test. -/

namespace Tridisk

open scoped Matrix ENNReal

noncomputable def weightedTriangleMatrix (W : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ := fun i j => W i j * (Real.sqrt (d j) : ℂ)

theorem weightedTriangleMatrix_mulVec (W : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℝ)
    (z : Fin 3 → ℂ) :
    weightedTriangleMatrix W d *ᵥ z = weightedUnitaryCoordinates W d z := by
  ext i
  simp only [weightedTriangleMatrix, weightedUnitaryCoordinates, Matrix.mulVec, dotProduct, mul_assoc]

theorem exists_realLeading_torus_rotation (R : Matrix (Fin 3) (Fin 3) ℂ)
    (z : Torus 3) (h : leadingPairTest R z.val = 0) :
    ∃ (v : Torus 3) (u : ℂ) (x y : ℝ), ‖u‖ = 1 ∧ v.val = u • z.val ∧
      (R *ᵥ v.val) 0 = (x : ℂ) ∧ (R *ᵥ v.val) 1 = (y : ℂ) := by
  obtain ⟨u,hu,hx,hy⟩ := exists_phase_real_pair _ _ h
  let v : Torus 3 := ⟨u • z.val, fun j => by
    change ‖u * z.val j‖ = 1
    rw [norm_mul, hu, z.property j, one_mul]⟩
  have e0 : (R *ᵥ v.val) 0 = u * (R *ᵥ z.val) 0 := by
    change (R *ᵥ (u • z.val)) 0 = _
    rw [Matrix.mulVec_smul]
    rfl
  have e1 : (R *ᵥ v.val) 1 = u * (R *ᵥ z.val) 1 := by
    change (R *ᵥ (u • z.val)) 1 = _
    rw [Matrix.mulVec_smul]
    rfl
  refine ⟨v,u,(u*(R *ᵥ z.val) 0).re,(u*(R *ᵥ z.val) 1).re,hu,rfl,?_,?_⟩
  · rw [e0]
    exact Complex.ext (by simp) (by simpa using hx)
  · rw [e1]
    exact Complex.ext (by simp) (by simpa using hy)

theorem polydiskNorm_coarse_of_triangle_zero
    (p : Polynomial 3) (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : Wᴴ * W = 1)
    (d : Fin 3 → ℝ) (hd : ∀ i, 0 ≤ d i) (hD : ∑ i, d i = 1)
    (t : ℝ) (ht : 0 ≤ t)
    (hq : ∀ v : Torus 3, let Y := weightedUnitaryCoordinates W d v.val
      MvPolynomial.eval v.val p = Y 0 ^ 2 + Y 1 ^ 2 + (t : ℂ) * Y 2 ^ 2)
    (z : Torus 3) (hz : leadingPairTest (weightedTriangleMatrix W d) z.val = 0) :
    ENNReal.ofReal (1 - (1+t) * ‖weightedUnitaryCoordinates W d z.val 2‖ ^ 2) ≤ polydiskNorm p := by
  let R := weightedTriangleMatrix W d
  obtain ⟨v,u,x,y,hu,hv,hx,hy⟩ := exists_realLeading_torus_rotation R z hz
  have hR (w : Torus 3) : R *ᵥ w.val = weightedUnitaryCoordinates W d w.val :=
    weightedTriangleMatrix_mulVec W d w.val
  have hrot : weightedUnitaryCoordinates W d v.val 2 =
      u * weightedUnitaryCoordinates W d z.val 2 := by
    rw [← hR v, ← hR z, hv, Matrix.mulVec_smul]
    rfl
  have hn : ‖weightedUnitaryCoordinates W d v.val 2‖ =
      ‖weightedUnitaryCoordinates W d z.val 2‖ := by rw [hrot, norm_mul, hu, one_mul]
  rw [hR v] at hx hy
  have hunit := weightedUnitaryCoordinates_energy W hW d hd v
  rw [Fin.sum_univ_three, hD, hx, hy] at hunit
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hunit
  have he := hq v
  dsimp only at he
  rw [hx,hy] at he
  rw [← hn]
  exact polydiskNorm_coarse_of_realLeading p v x y t _ ht hunit he

end Tridisk

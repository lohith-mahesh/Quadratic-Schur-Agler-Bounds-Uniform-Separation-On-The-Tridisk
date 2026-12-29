import Tridisk.Homogeneous.RealLeadingTorus
import Tridisk.Homogeneous.TorusClosures

/-! The upper estimate for the rank-two coefficient case in normalized
weighted coordinates. The passage from the optimal Gram is separate. -/

namespace Tridisk

open scoped ENNReal Matrix

theorem weighted_row_norms_sum (W : Matrix (Fin 3) (Fin 3) ℂ)
    (hW : W * Wᴴ = 1) (d : Fin 3 → ℝ) (hd : ∀ i, 0 ≤ d i) (hD : ∑ i, d i = 1) :
    (∑ i, ‖weightedTriangleMatrix W d 2 i‖) ≤ 1 := by
  let e (i : Fin 3) := ‖W 2 i‖
  have he : ∑ i, e i ^ 2 = 1 := by
    have H := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => (A 2 2).re) hW
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.star_def, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
      ← Complex.sq_norm, e] at H ⊢
    exact H
  have h : (∑ i, e i * Real.sqrt (d i)) ^ 2 ≤ 1 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) e
      (fun i => Real.sqrt (d i))
    simp_rw [Real.sq_sqrt (hd _)] at hh
    simpa [he,hD] using hh
  have z : (∑ i, e i * Real.sqrt (d i)) ≤ 1 :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by dsimp [e]; positivity) zero_le_one).mp (by simpa using h)
  simpa [weightedTriangleMatrix, e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] using z

/-- The normalized rank-at-most-two form has scalar norm at least ((8/9)).
This combines the opposite-sign closures with both types of torus path. -/
theorem rankTwo_upper_of_weighted_normalForm
    (p : Polynomial 3) (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : W * Wᴴ = 1)
    (hW' : Wᴴ * W = 1) (d : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hdpos : ∀ j, 0 < d j) (hD : ∑ i, d i = 1)
    (hd : ∀ j, d j = r * ‖W 0 j‖ ^ 2 + (1 - r) * ‖W 1 j‖ ^ 2)
    (hq : ∀ v : Torus 3, let Y := weightedUnitaryCoordinates W d v.val
      MvPolynomial.eval v.val p = Y 0 ^ 2 + Y 1 ^ 2) :
    ENNReal.ofReal ((8/9)) ≤ polydiskNorm p := by
  let R := weightedTriangleMatrix W d
  have hR (v : Torus 3) : R *ᵥ v.val = weightedUnitaryCoordinates W d v.val :=
    weightedTriangleMatrix_mulVec W d v.val
  obtain ⟨z₁,z₂,h₁,h₂,hm,hp⟩ := exists_weighted_torus_closures W hW d r hr hr' hdpos hd
  change (R *ᵥ z₁.val) 2 = 0 at h₁
  change (R *ᵥ z₂.val) 2 = 0 at h₂
  change leadingPairTest R z₁.val ≤ 0 at hm
  change 0 ≤ leadingPairTest R z₂.val at hp
  have hnz : ∃ k, R 2 k ≠ 0 := by
    by_contra! h
    have hrow : ∀ k, W 2 k = 0 := by
      intro k
      exact (mul_eq_zero.mp (h k)).resolve_right
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hdpos k)).ne')
    have H := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A 2 2) hW
    simp [Matrix.mul_apply, hrow] at H
  have hc : ∃ v : Torus 3, leadingPairTest R v.val = 0 ∧ ‖(R *ᵥ v.val) 2‖ ≤ 1/3 := by
    by_cases hz : ∃ k, R 2 k = 0
    · obtain ⟨j,hj⟩ := hz
      obtain ⟨v,hv,hv'⟩ := exists_degenerate_side_point R j hj hnz z₁ z₂ h₁ h₂ hm hp
      exact ⟨v,hv,by rw [hv', norm_zero]; norm_num⟩
    · push_neg at hz
      have hsum : ∑ i, ‖R 2 i‖ ≤ 1 := weighted_row_norms_sum W hW d (fun i => (hdpos i).le) hD
      obtain ⟨j,hj⟩ := exists_tridisk_small_residual (fun i => ‖R 2 i‖) hsum
      obtain ⟨v,h,hn,hh,hv,_,hY⟩ := exists_distinguished_side_point R j hz z₁ z₂ h₁ h₂ hm hp
      refine ⟨v,hv,?_⟩
      rw [hY, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      exact hh.trans hj
  obtain ⟨v,hv,hv'⟩ := hc
  rw [hR v] at hv'
  have hq' (z : Torus 3) : let Y := weightedUnitaryCoordinates W d z.val
      MvPolynomial.eval z.val p = Y 0 ^ 2 + Y 1 ^ 2 + (0 : ℂ) * Y 2 ^ 2 := by
    simpa using hq z
  have hC := polydiskNorm_coarse_of_triangle_zero p W hW' d (fun j => (hdpos j).le) hD 0
    le_rfl hq' v hv
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/3)).mpr hv'
  exact (ENNReal.ofReal_le_ofReal (by nlinarith only [hsq])).trans hC

end Tridisk

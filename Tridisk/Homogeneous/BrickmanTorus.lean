import Tridisk.Homogeneous.Brickman
import Tridisk.Homogeneous.TriangleCoordinates
import Tridisk.Foundations.TorusMaximum

/-! The torus point that bounds the third Takagi singular value. -/

namespace Tridisk

open scoped Matrix ENNReal

theorem brickman_unitary_mass
    (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : W * Wᴴ = 1)
    (d : Fin 3 → ℝ) (r : ℝ) (hr : r ∈ Set.Icc 0 1) (hD : ∑ j, d j = 1)
    (hd : ∀ j, d j = r * ‖W 0 j‖ ^ 2 + (1 - r) * ‖W 1 j‖ ^ 2) :
    ∃ x : BrickmanVector, brickmanMass x = 1 ∧
      ∀ j, ‖(Wᴴ *ᵥ fun i => (x i : ℂ)) j‖ ^ 2 = d j := by
  obtain ⟨x, hx, h0, h1⟩ := brickman_squared_moduli_basis_mixture (Wᴴ 0) (Wᴴ 1) r hr
  let y : Fin 3 → ℂ := Wᴴ *ᵥ fun i => (x i : ℂ)
  have hy0 : ‖y 0‖ ^ 2 = d 0 := by
    rw [hd]
    simpa [y, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def] using h0
  have hy1 : ‖y 1‖ ^ 2 = d 1 := by
    rw [hd]
    simpa [y, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def] using h1
  have hsum : (∑ j, ‖y j‖ ^ 2) = 1 := by
    have H := sum_normSq_unitary_mulVec Wᴴ (by simpa using hW) (fun i => (x i : ℂ))
    rw [← hx]
    simpa [y, Complex.norm_real, Real.norm_eq_abs, sq_abs, brickmanMass] using H
  have hy2 : ‖y 2‖ ^ 2 = d 2 := by
    rw [Fin.sum_univ_three, hy0, hy1] at hsum
    rw [Fin.sum_univ_three] at hD
    linarith
  refine ⟨x, hx, ?_⟩
  intro j
  fin_cases j <;> assumption

theorem polydiskNorm_ge_third_takagi
    (p : Polynomial 3) (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : W * Wᴴ = 1)
    (d : Fin 3 → ℝ) (r t : ℝ) (hr : r ∈ Set.Icc 0 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hD : ∑ j, d j = 1) (hdpos : ∀ j, 0 < d j)
    (hd : ∀ j, d j = r * ‖W 0 j‖ ^ 2 + (1 - r) * ‖W 1 j‖ ^ 2)
    (hq : ∀ v : Torus 3, let Y := weightedUnitaryCoordinates W d v.val
      MvPolynomial.eval v.val p = Y 0 ^ 2 + Y 1 ^ 2 + (t : ℂ) * Y 2 ^ 2) :
    ENNReal.ofReal t ≤ polydiskNorm p := by
  obtain ⟨x, hx, hmass⟩ := brickman_unitary_mass W hW d r hr hD hd
  let X : Fin 3 → ℂ := fun i => (x i : ℂ)
  let y := Wᴴ *ᵥ X
  have hnorm (j : Fin 3) : ‖y j‖ = Real.sqrt (d j) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (hdpos j).le]
    exact hmass j
  let z : Torus 3 := ⟨fun j => y j / (Real.sqrt (d j) : ℂ), fun j => by
    rw [norm_div, hnorm j, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_self (Real.sqrt_pos.mpr (hdpos j)).ne'⟩
  have hY : weightedUnitaryCoordinates W d z.val = X := by
    have h' : (fun j => (Real.sqrt (d j) : ℂ) * z.val j) = y := by
      funext j
      change (Real.sqrt (d j) : ℂ) * (y j / (Real.sqrt (d j) : ℂ)) = y j
      rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hdpos j)).ne')]
    rw [weightedUnitaryCoordinates, h']
    change W *ᵥ (Wᴴ *ᵥ X) = X
    rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  have hEval := hq z
  dsimp only at hEval
  rw [hY] at hEval
  have hreal : MvPolynomial.eval z.val p = ((x 0 ^ 2 + x 1 ^ 2 + t * x 2 ^ 2 : ℝ) : ℂ) := by
    rw [hEval]
    simp [X]
  have hs : t ≤ x 0 ^ 2 + x 1 ^ 2 + t * x 2 ^ 2 := by
    have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
      simpa [brickmanMass, Fin.sum_univ_three] using hx
    have he : x 0 ^ 2 + x 1 ^ 2 + t * x 2 ^ 2 - t = (1 - t) * (x 0 ^ 2 + x 1 ^ 2) := by
      linear_combination t * hx'
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr ht') (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
  rw [polydiskNorm_eq_torusNorm]
  refine (ENNReal.ofReal_le_ofReal (show t ≤ ‖MvPolynomial.eval z.val p‖ from ?_)).trans
    (le_iSup (fun u : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval u.val p‖) z)
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht.trans hs)]
  exact hs

end Tridisk

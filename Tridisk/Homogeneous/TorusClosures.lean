import Tridisk.Homogeneous.TriangleDensity
import Tridisk.Homogeneous.DistinguishedSide

/-! The two opposite-sign torus closures of the normalized third row. -/

namespace Tridisk

open scoped Matrix
open ComplexConjugate

theorem exists_weighted_torus_closures
    (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : W * Wᴴ = 1)
    (d : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hdpos : ∀ j, 0 < d j)
    (hd : ∀ j, d j = r * ‖W 0 j‖ ^ 2 + (1 - r) * ‖W 1 j‖ ^ 2) :
    let R : Matrix (Fin 3) (Fin 3) ℂ := fun i j => W i j * (Real.sqrt (d j) : ℂ)
    ∃ z₁ z₂ : Torus 3, (R *ᵥ z₁.val) 2 = 0 ∧ (R *ᵥ z₂.val) 2 = 0 ∧
      leadingPairTest R z₁.val ≤ 0 ∧ 0 ≤ leadingPairTest R z₂.val := by
  let v : Fin 3 → ℂ := fun j => Wᴴ j 0
  let w : Fin 3 → ℂ := fun j => Wᴴ j 1
  have rowMass (i : Fin 3) : (∑ j, Complex.normSq (Wᴴ j i)) = 1 := by
    have H := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A i i) hW
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply, Complex.star_def] at H
    simpa [Complex.mul_conj, Complex.ofReal_sum] using congrArg Complex.re H
  have horth : ∑ j, v j * conj (w j) = 0 := by
    have H := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A 1 0) hW
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply_ne
      (by decide : (1 : Fin 3) ≠ 0)] at H
    simpa [v,w,Matrix.conjTranspose_apply,Complex.star_def, mul_comm] using H
  obtain ⟨u₁,y₁,u₂,y₂,_,_,hm1,hm2,hs⟩ :=
    exists_two_pure_masses v w r hr hr' (rowMass 0) (rowMass 1) horth
  let R : Matrix (Fin 3) (Fin 3) ℂ := fun i j => W i j * (Real.sqrt (d j) : ℂ)
  have lift (u y : ℂ) (hm : ∀ j, Complex.normSq (v j*u+w j*y) =
        r*Complex.normSq (v j) + (1-r)*Complex.normSq (w j)) :
      ∃ z : Torus 3, (R *ᵥ z.val) 2 = 0 ∧ leadingPairTest R z.val = (u * conj y).im := by
    let X : Fin 3 → ℂ := ![u,y,0]
    let Y : Fin 3 → ℂ := Wᴴ *ᵥ X
    have hY (j : Fin 3) : Y j = v j*u + w j*y := by
      simp [Y, X, Matrix.mulVec, dotProduct, v, w, Fin.sum_univ_three]
    have hnorm (j : Fin 3) : ‖Y j‖ = Real.sqrt (d j) := by
      apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (hdpos j).le, ← Complex.normSq_eq_norm_sq, hY, hm, hd]
      simp [v, w, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_eq_norm_sq]
    let z : Torus 3 := ⟨fun j => Y j / (Real.sqrt (d j) : ℂ), fun j => by
      rw [norm_div, hnorm j, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_self (Real.sqrt_pos.mpr (hdpos j)).ne'⟩
    have hc (j : Fin 3) : (Real.sqrt (d j) : ℂ) * z.val j = Y j := by
      change (Real.sqrt (d j) : ℂ) * (Y j / (Real.sqrt (d j) : ℂ)) = Y j
      rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hdpos j)).ne')]
    have he : R *ᵥ z.val = X := by
      calc
        _ = W *ᵥ Y := by
          funext j
          simp only [Matrix.mulVec, dotProduct, R, mul_assoc, hc]
        _ = _ := by
          change W *ᵥ (Wᴴ *ᵥ X) = X
          rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
    exact ⟨z, by simp [he, X], by simp [leadingPairTest, he, X]⟩
  obtain ⟨z₁,hz₁,hp₁⟩ := lift u₁ y₁ hm1
  obtain ⟨z₂,hz₂,hp₂⟩ := lift u₂ y₂ hm2
  rw [← hp₁, ← hp₂] at hs
  rcases mul_nonpos_iff.mp hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨z₂,z₁,hz₂,hz₁,h₂,h₁⟩
  · exact ⟨z₁,z₂,hz₁,hz₂,h₁,h₂⟩

end Tridisk

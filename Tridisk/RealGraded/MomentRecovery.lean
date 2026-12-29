import Tridisk.RealGraded.RecoveryPositive

/-! For an admissible covariance, two contractive column maps recover
the complete polynomial evaluation with the sharp common factor. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open Matrix

noncomputable section
variable {n s a : Type*} [Fintype n] [Fintype s] [Fintype a]
  [DecidableEq n] [DecidableEq s] [DecidableEq a]

theorem complete_bound_from_covariance (p : a → a → Polynomial 3)
    (v : Fin 3 → n → ℝ) (w : s → ℝ) (hw : ∑ t, w t ^ 2 = 1)
    (z : s → Fin 3 → ℂ) (hz : ∀ t, z t ∈ Torus 3)
    {M : ℝ} (hM : 1 ≤ M) (hMγ : M ≤ gamma)
    (F : Matrix s n ℂ) (X : Matrix n n ℝ)
    (h₀ : (1-X).PosSemidef) (h₁ : (X-X*X).PosSemidef)
    (hₗ : (X-(7/10 : ℝ) • 1).PosSemidef)
    (hF : Fᴴ * F = realMatrix (M • X))
    (hFt : Fᵀ * F = realMatrix (M • (X*X)))
    (hlin : ∀ i j, ∑ t, star (F t j) * (w t * z t i) = (v i j : ℂ))
    (hquad : ∀ i j, (M : ℂ) * ∑ t, (w t : ℂ)^2 * (z t i * z t j) =
      ∑ k, (v i k : ℂ) * (v j k : ℂ))
    {r : ℝ} (hr : 0 ≤ r) (hp : ∀ x ∈ ClosedPolydisk 3, ‖scalarEval p x‖ ≤ r) :
    ‖gradedEval p (fun i k => (v i k : ℂ)) (fun i k => (v i k : ℂ))‖ ≤ gamma * r := by
  let f : Fin 3 → n → ℂ := fun i k => v i k
  let G₀ := recovery_complement_psd X h₀ h₁
  let G : Matrix n n ℝ := G₀.sqrt
  have hG : (realMatrix G)ᴴ * realMatrix G = realMatrix (gamma⁻¹ • (1 - X*X)) := by
    have h : Gᵀ = G := by simpa using G₀.posSemidef_sqrt.1
    rw [realMatrix_conjTranspose, ← realMatrix_mul, h]
    exact congrArg realMatrix G₀.sqrt_mul_self
  let S := Real.sqrt (1/(gamma*M))
  let T := Real.sqrt (M/gamma)
  have hg := gamma_pos.ne'
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hT₀ : 0 ≤ T := Real.sqrt_nonneg _
  have hS : S ^ 2 = 1/(gamma*M) := Real.sq_sqrt (div_nonneg zero_le_one (mul_nonneg gamma_pos.le hm.le))
  have hT : T ^ 2 = M/gamma := Real.sq_sqrt (div_nonneg hm.le gamma_pos.le)
  have hST : S*T = gamma⁻¹ := by
    apply (sq_eq_sq₀ (mul_nonneg hS₀ hT₀) (inv_nonneg.mpr gamma_pos.le)).mp
    rw [mul_pow, hS, hT]
    field_simp [hg, hm.ne']
    ring
  have hSle : S ^ 2 ≤ 1 := by
    rw [hS, div_le_one (mul_pos gamma_pos hm)]
    have hγ1 : 1 ≤ gamma := by linarith only [gamma_bounds.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hγ1)]
  have hTle : T ^ 2 ≤ 1 := by rwa [hT, div_le_one gamma_pos]
  have hScoef : S^2*M = gamma⁻¹ := by
    rw [hS]
    field_simp [hg, hm.ne']
    ring
  have hTcoef : gamma*T^2 = M := by rw [hT]; field_simp [hg]
  have hScc : (S : ℂ)^2 * (M : ℂ) = (gamma : ℂ)⁻¹ := by exact_mod_cast hScoef
  have hTcc : (gamma : ℂ) * (T : ℂ)^2 = (M : ℂ) := by exact_mod_cast hTcoef
  have hSTcc : ((S*T : ℝ) : ℂ) = (gamma : ℂ)⁻¹ := by exact_mod_cast hST
  have h₀S : 0 ≤ (1 : ℂ) - (S : ℂ)^2 := by
    exact_mod_cast sub_nonneg.mpr hSle
  have h₀T : 0 ≤ (1 : ℂ) - (T : ℂ)^2 := by
    exact_mod_cast sub_nonneg.mpr hTle
  have hmiddle : (1 - ((S : ℂ)^2 • (Fᴴ * F) + (realMatrix G)ᴴ * realMatrix G)).PosSemidef := by
    have h := posSemidef_realMatrix (recovery_middle_psd X hₗ)
    rw [hF, hG]
    simp only [realMatrix_sub, realMatrix_one, realMatrix_add, realMatrix_smul,
      realMatrix_mul] at h ⊢
    simp only [Complex.ofReal_inv, smul_smul, hScc] at h ⊢
    convert h using 1
    module
  apply graded_bound_from_moments p f f (recoveryColumns w F G S T)
    (dualColumns w F G S T) (appendSamples z)
    (fun t => by
      cases t with
      | inl t => exact torus_subset_closedPolydisk 3 (hz t)
      | inr t => intro i; simp [appendSamples])
    gamma_pos.le hr hp _ _ _ _ _ _ gamma_pos
  · rw [recoveryColumns_gram w hw, ← threeDiagonal_one, threeDiagonal_sub]
    exact threeDiagonal_psd h₀S h₀T hmiddle
  · rw [dualColumns_gram w hw, hF, realMatrix_conj, ← hF, ← threeDiagonal_one, threeDiagonal_sub]
    exact threeDiagonal_psd h₀T h₀S hmiddle
  · rw [weightedDual_gram w hw, hFt, realMatrix_conj, hG, hSTcc, ← (threeDiagonal_one (n := n)),
      threeDiagonal_smul]
    simp only [mul_one]
    apply congrArg (fun A : Matrix n n ℂ => threeDiagonal (↑gamma)⁻¹ A (↑gamma)⁻¹)
    simp only [realMatrix_smul, smul_smul, hScc, realMatrix_sub, realMatrix_one,
      realMatrix_mul, Complex.ofReal_inv]
    module
  · intro i j
    rw [weightedDual_linear_in, hSTcc, hlin, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hg),
      one_mul]
  · intro i j
    rw [weightedDual_linear_out, hSTcc, hlin, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hg),
      one_mul]
  · intro i j
    rw [weightedDual_quadratic, ← mul_assoc, hTcc, hquad]

end
end Tridisk.RealGraded

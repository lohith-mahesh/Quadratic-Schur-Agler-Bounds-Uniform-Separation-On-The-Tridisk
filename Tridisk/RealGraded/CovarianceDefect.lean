import Tridisk.RealGraded.CovarianceFactor

/-! The recovered normalized covariance has a positive quadratic defect. -/

namespace Tridisk.RealGraded

open scoped Matrix

private theorem realForm_matrix_sub {r : Type} [Fintype r] (A B : Matrix r r ℝ) (x : r → ℝ) :
    realForm (A - B) x = realForm A x - realForm B x := by
  simp only [realForm, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem realForm_matrix_smul {r : Type} [Fintype r] (a : ℝ)
    (A : Matrix r r ℝ) (x : r → ℝ) :
    realForm (a • A) x = a * realForm A x := by
  exact realForm_smul a A x

private theorem posSemidef_real_smul {r : Type} [Fintype r] {A : Matrix r r ℝ}
    (hA : A.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (a • A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · change (a • A)ᴴ = a • A
    rw [Matrix.conjTranspose_smul, star_trivial, hA.1.eq]
  · simp only [star_trivial, ← realForm_eq_dot, realForm_matrix_smul]
    exact mul_nonneg ha (by simpa only [realForm_eq_dot, star_trivial] using hA.2 x)


private theorem realForm_one {r : Type} [Fintype r] [DecidableEq r] (x : r → ℝ) :
    realForm (1 : Matrix r r ℝ) x = x ⬝ᵥ x := by
  rw [realForm_eq_dot, Matrix.one_mulVec]

theorem TriangleMeasure.normalizedCovariance_bounds {Ω r : Type}
    [Fintype Ω] [Fintype r] [DecidableEq r]
    {C : Fin 3 → Fin 3 → ℝ} (μ : TriangleMeasure Ω C) (K : Matrix r (Fin 3) ℝ)
    (hlower : ∀ x, (7 / 10) * μ.mass * (x ⬝ᵥ x) ≤
      realForm (K * μ.covarianceMatrix * Kᵀ) x)
    (hupper : ∀ x, realForm (K * μ.covarianceMatrix * Kᵀ) x ≤ μ.mass * (x ⬝ᵥ x)) :
    let X := μ.mass⁻¹ • (K * μ.covarianceMatrix * Kᵀ)
    (X - (7 / 10 : ℝ) • (1 : Matrix r r ℝ)).PosSemidef ∧ (1 - X).PosSemidef := by
  let D := K * μ.covarianceMatrix * Kᵀ
  let X := μ.mass⁻¹ • D
  have hM : 0 < μ.mass := by linarith [μ.mass_lower]
  have hD : D.PosSemidef := by
    change (K * μ.covarianceMatrix * Kᵀ).PosSemidef
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact μ.covariance_posSemidef.mul_mul_conjTranspose_same K
  have hX := posSemidef_real_smul hD (inv_nonneg.mpr hM.le)
  change (X - (7 / 10 : ℝ) • (1 : Matrix r r ℝ)).PosSemidef ∧ (1 - X).PosSemidef
  constructor
  · refine ⟨?_, fun x => ?_⟩
    · change _ᴴ = _
      rw [Matrix.conjTranspose_sub, hX.1.eq, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_one]
    · simp only [star_trivial, ← realForm_eq_dot, realForm_matrix_sub, realForm_matrix_smul,
        realForm_one]
      apply sub_nonneg.mpr
      change (7 / 10) * (x ⬝ᵥ x) ≤ realForm X x
      rw [show realForm X x = μ.mass⁻¹ * realForm D x from realForm_matrix_smul ..]
      have h := mul_le_mul_of_nonneg_left (hlower x) (inv_nonneg.mpr hM.le)
      convert h using 1
      field_simp [hM.ne']
      ring
  · refine ⟨?_, fun x => ?_⟩
    · change _ᴴ = _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hX.1.eq]
    · simp only [star_trivial, ← realForm_eq_dot, realForm_matrix_sub, realForm_one]
      apply sub_nonneg.mpr
      rw [show realForm X x = μ.mass⁻¹ * realForm D x from realForm_matrix_smul ..]
      have h := mul_le_mul_of_nonneg_left (hupper x) (inv_nonneg.mpr hM.le)
      rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul] at h
      exact h

theorem TriangleMeasure.covarianceFactor_defect {Ω r : Type} [Fintype Ω] [Fintype r]
    (V K : Matrix r (Fin 3) ℝ) (μ : TriangleMeasure Ω (Vᵀ * V))
    (hK : K * μ.covarianceMatrix = V) :
    let X := μ.mass⁻¹ • (K * μ.covarianceMatrix * Kᵀ)
    (X - X * X).PosSemidef := by
  let M := μ.mass
  let N : Matrix (Fin 3) (Fin 3) ℝ := μ.covariance
  let D := K * N * Kᵀ
  change K * N = V at hK
  have hM : 0 < M := by dsimp [M]; linarith [μ.mass_lower]
  have hNt : Nᵀ = N := by
    ext i j
    exact μ.covariance_symm j i
  have hR : (M • N - Vᵀ * V).PosSemidef := by
    refine ⟨?_, fun h => ?_⟩
    · change (M • N - Vᵀ * V)ᴴ = M • N - Vᵀ * V
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_smul, hNt, Matrix.transpose_mul, Matrix.transpose_transpose]
    · simp only [star_trivial, ← realForm_eq_dot, realForm_matrix_sub, realForm_matrix_smul]
      exact sub_nonneg.mpr (μ.form_le_mass_covariance h)
  have hKD : D * D = K * (Vᵀ * V) * Kᵀ := by
    have hKt : N * Kᵀ = Vᵀ := by
      rw [← hK, Matrix.transpose_mul, hNt]
    calc
      D * D = K * ((N * Kᵀ) * (K * N)) * Kᵀ := by
        dsimp [D]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hKt, hK]
  have hres : M • D - D * D = K * (M • N - Vᵀ * V) * Kᵀ := by
    rw [hKD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hscaled :
      M⁻¹ • D - (M⁻¹ • D) * (M⁻¹ • D) = (M⁻¹ * M⁻¹) • (M • D - D * D) := by
    rw [smul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    rw [mul_assoc M⁻¹ M⁻¹ M, inv_mul_cancel₀ hM.ne', mul_one]
  dsimp only
  change (M⁻¹ • D - (M⁻¹ • D) * (M⁻¹ • D)).PosSemidef
  rw [hscaled, hres]
  apply posSemidef_real_smul _ (mul_self_nonneg _)
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hR.mul_mul_conjTranspose_same K

end Tridisk.RealGraded

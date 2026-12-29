import Tridisk.RealGraded.CovarianceFactor
import Tridisk.RealGraded.MomentRecovery

/-! Turn the two moments of the triangle measure into a complete bound. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open Matrix

noncomputable section

variable {a n Ω : Type} [Fintype a] [Fintype n] [Fintype Ω]
  [DecidableEq a] [DecidableEq n]

theorem complete_bound_from_triangle (p : a → a → Polynomial 3)
    (V : Matrix n (Fin 3) ℝ) (μ : TriangleMeasure Ω (Vᵀ * V))
    (K : Matrix n (Fin 3) ℝ) (hK : K * μ.covarianceMatrix = V)
    (hN : (μ.covarianceMatrix : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = μ.covarianceMatrix)
    (h₀ : (1 - μ.mass⁻¹ • (K * μ.covarianceMatrix * Kᵀ)).PosSemidef)
    (h₁ : let X := μ.mass⁻¹ • (K * μ.covarianceMatrix * Kᵀ); (X-X*X).PosSemidef)
    (hₗ : (μ.mass⁻¹ • (K * μ.covarianceMatrix * Kᵀ) - (7/10 : ℝ) • 1).PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) (hp : ∀ x ∈ ClosedPolydisk 3, ‖scalarEval p x‖ ≤ r) :
    ‖gradedEval p (fun i k => (V k i : ℂ)) (fun i k => (V k i : ℂ))‖ ≤ gamma * r := by
  classical
  let M := μ.mass
  let w := fun t => Real.sqrt (μ.weight t)
  let Z : Matrix Ω (Fin 3) ℂ := fun t i => (w t : ℂ) * μ.z t i
  let N : Matrix (Fin 3) (Fin 3) ℝ := μ.covarianceMatrix
  let F : Matrix Ω n ℂ := Z * (realMatrix K)ᵀ
  let D := K * N * Kᵀ
  let X := M⁻¹ • D
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one μ.mass_lower
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hw t : w t ^ 2 = μ.weight t := Real.sq_sqrt (μ.weight_nonneg t)
  have hwc t : (w t : ℂ)^2 = (μ.weight t : ℂ) := by exact_mod_cast hw t
  have hw1 : (∑ t, w t^2) = 1 := by simpa only [hw] using μ.weight_sum
  have hZt : Zᵀ * Z = realMatrix (M⁻¹ • (Vᵀ * V)) := by
    ext i j
    have he t : Zᵀ i t * Z t j = (μ.weight t : ℂ) * (μ.z t i * μ.z t j) := by
      rw [← hwc t]
      simp only [Z, Matrix.transpose_apply]
      ring
    simp only [Matrix.mul_apply, he]
    change _ = ((M⁻¹ • (Vᵀ * V)) i j : ℂ)
    rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      eq_inv_mul_iff_mul_eq₀ hMc]
    exact μ.bilinear i j
  have hZ : Zᴴ * Z = realMatrix N := by
    ext i j
    have he t : Zᴴ i t * Z t j = (μ.weight t : ℂ) * (μ.z t j * star (μ.z t i)) := by
      rw [← hwc t]
      simp only [Z, Matrix.conjTranspose_apply, map_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    simp only [Matrix.mul_apply, he]
    have hn : N j i = N i j := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) hN
    change _ = (N i j : ℂ)
    rw [← hn]
    exact μ.hermitian j i
  have hFZ : Fᴴ * Z = realMatrix V := by
    dsimp only [F]
    rw [conjTranspose_mul]
    -- The real transpose has conjugate transpose equal to the original map.
    rw [← realMatrix_transpose, realMatrix_conjTranspose, transpose_transpose]
    rw [Matrix.mul_assoc, hZ, ← realMatrix_mul, hK]
  have hF₀ : Fᴴ * F = realMatrix (M • X) := by
    have he : M • X = D := by simp [X, smul_smul, hM.ne']
    rw [he]
    change Fᴴ * (Z * (realMatrix K)ᵀ) = _
    rw [← Matrix.mul_assoc, hFZ, ← realMatrix_transpose, ← realMatrix_mul]
    apply congrArg realMatrix
    change V * Kᵀ = K * N * Kᵀ
    rw [hK]
  have hFt₀ : Fᵀ * F = realMatrix (M • (X*X)) := by
    have he : M • (X*X) = M⁻¹ • (D*D) := by
      simp [X, smul_mul_smul_comm, smul_smul, hM.ne', ← mul_assoc]
    rw [he]
    dsimp only [F]
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc (realMatrix K) Zᵀ, ← Matrix.mul_assoc Zᵀ,
      hZt, ← realMatrix_transpose, ← realMatrix_mul, ← realMatrix_mul]
    apply congrArg realMatrix
    have h₁' : K * Vᵀ = D := by rw [← hK, transpose_mul, hN, ← Matrix.mul_assoc]
    have h₂' : V * Kᵀ = D := by rw [← hK]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [← Matrix.mul_assoc K, ← Matrix.mul_assoc K Vᵀ V, Matrix.mul_assoc (K * Vᵀ), h₁', h₂']
  apply complete_bound_from_covariance p (fun i k => V k i) w hw1 μ.z μ.norm_z
    μ.mass_lower μ.mass_upper F X h₀ h₁ hₗ hF₀ hFt₀ _ _ hr hp
  · intro i j
    exact congrArg (fun A : Matrix n (Fin 3) ℂ => A j i) hFZ
  · intro i j
    simpa only [hwc, Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum,
      Complex.ofReal_mul] using μ.bilinear i j

end
end Tridisk.RealGraded

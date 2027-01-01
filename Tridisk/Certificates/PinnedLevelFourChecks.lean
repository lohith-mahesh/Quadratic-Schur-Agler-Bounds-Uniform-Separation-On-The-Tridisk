import Tridisk.Certificates.PinnedLevelFourPrimal
import Tridisk.Certificates.PinnedLevelFourDualPositive
import Tridisk.Certificates.PinnedLevelFourPrincipal
import Tridisk.Certificates.PinnedLevelFourLifting
import Tridisk.Certificates.PinnedLevelFourResidual

/-! Verification of the real certificate assembled from the exact integer
identities and positivity checks. -/

namespace Tridisk.Certificates.PinnedLevelFour

open Matrix Finset
open scoped Matrix

private theorem upperBlock_psd (k : Fin 3) : (realMatrix (upperBlock k)).PosSemidef := by
  fin_cases k
  · exact upper_block_0_psd
  · exact upper_block_1_psd
  · exact upper_block_2_psd

private theorem thirdDefect_psd (k : Fin 3) : (realMatrix (thirdDefect k)).PosSemidef := by
  fin_cases k
  · exact third_defect_0_psd
  · exact third_defect_1_psd
  · exact third_defect_2_psd

private theorem residual_psd : (realMatrix residual).PosSemidef := by
  have h := principal_residual_psd.mul_mul_conjTranspose_same (realMatrix lifting)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hr := congrArg realMatrix lifting_identity
  rw [realMatrix_smul, realMatrix_mul, realMatrix_mul, realMatrix_transpose] at hr
  have hd : 0 < ((liftingDen * liftingDen : ℤ) : ℝ) := by
    norm_num [liftingDen]
  exact realPSD_unscale hd (hr.symm ▸ h)



private theorem realMatrix_placement (f : Fin 20 → Fin 35) :
    realMatrix (placement ℤ f) = placement ℝ f := by
  ext i j
  by_cases h : i = f j <;> simp [realMatrix, placement, h]

private theorem realMatrix_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    realMatrix (A + B) = realMatrix A + realMatrix B := by
  ext i j
  simp [realMatrix]

private theorem realMatrix_sum {ι : Type*} [Fintype ι] {m n : ℕ}
    (A : ι → Matrix (Fin m) (Fin n) ℤ) :
    realMatrix (∑ i, A i) = ∑ i, realMatrix (A i) := by
  ext i j
  simp [realMatrix, Matrix.sum_apply]

private theorem realMatrix_unit :
    realMatrix (diagonal (Pi.single (0 : Fin 35) (1 : ℤ))) =
      diagonal (Pi.single (0 : Fin 35) (1 : ℝ)) := by
  ext i j
  by_cases h : i = j <;> by_cases h0 : j = 0 <;>
    simp [realMatrix, diagonal_apply, Pi.single_apply, h, h0]

private theorem realMatrix_coeff :
    realMatrix (vecMulVec coefficient coefficient) =
      vecMulVec (fun i => (coefficient i : ℝ)) (fun i => (coefficient i : ℝ)) := by
  ext i j
  simp [realMatrix, vecMulVec_apply]

private theorem upperDen_pos : 0 < (upperDen : ℝ) := by norm_num [upperDen]

private theorem upperDual_psd (k : Fin 3) : (upperDual k).PosSemidef :=
  realPSD_smul (upperBlock_psd k) (inv_nonneg.mpr upperDen_pos.le)

private theorem dual_residual_psd :
    ((448 / 3 : ℝ) • diagonal (Pi.single (0 : Fin 35) (1 : ℝ)) -
      vecMulVec (fun i => (coefficient i : ℝ)) (fun i => (coefficient i : ℝ)) +
      ∑ k : Fin 3, (placement ℝ (shift k) * upperDual k * (placement ℝ (shift k))ᵀ -
        placement ℝ initialIndex * upperDual k * (placement ℝ initialIndex)ᵀ)).PosSemidef := by
  have h := realPSD_smul residual_psd (inv_nonneg.mpr upperDen_pos.le)
  have he := congrArg realMatrix residual_identity
  simp only [realMatrix_add, realMatrix_sub, realMatrix_smul, realMatrix_unit, realMatrix_coeff,
    realMatrix_sum, realMatrix_mul, realMatrix_transpose, realMatrix_placement] at he
  rw [he] at h
  have hd : (upperDen : ℝ)⁻¹ * (448 * ((upperDen / 3 : ℤ) : ℝ)) = 448 / 3 := by
    norm_num [upperDen]
  simpa [smul_add, smul_sub, Finset.smul_sum, smul_smul, hd,
    inv_mul_cancel₀ upperDen_pos.ne', upperDual, Matrix.smul_mul, Matrix.mul_smul] using h

/-- The exact rational data satisfy all four semidefinite certificate fields. -/
theorem validCertificate : ValidCertificate :=
  ⟨level_three_psd, thirdDefect_psd, upperDual_psd, dual_residual_psd⟩

end Tridisk.Certificates.PinnedLevelFour

import Tridisk.Homogeneous.TriangleCoordinates
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic

/-! Exact reduction of a balanced weighted unitary to the explicit
real plane and a complex symmetric unitary of order two. -/

namespace Tridisk

open scoped Matrix
open ComplexConjugate

noncomputable def balancedPlaneRealBasis : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * Real.sqrt (1 / 6), -Real.sqrt (1 / 6), -Real.sqrt (1 / 6);
     0, Real.sqrt (1 / 2), -Real.sqrt (1 / 2);
     Real.sqrt (1 / 3), Real.sqrt (1 / 3), Real.sqrt (1 / 3)]

noncomputable def balancedPlaneBasis : Matrix (Fin 3) (Fin 3) ℂ :=
  balancedPlaneRealBasis.map Complex.ofReal

theorem balancedPlaneRealBasis_orthogonal :
    balancedPlaneRealBasis * balancedPlaneRealBasisᵀ = 1 := by
  have ha : (Real.sqrt 6)⁻¹ ^ 2 = (1 : ℝ) / 6 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), one_div]
  have hb : (Real.sqrt 2)⁻¹ ^ 2 = (1 : ℝ) / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hc : (Real.sqrt 3)⁻¹ ^ 2 = (1 : ℝ) / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [balancedPlaneRealBasis, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
    nlinarith only [ha, hb, hc]

theorem balancedPlaneBasis_unitary :
    balancedPlaneBasis * balancedPlaneBasisᴴ = 1 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M.map Complex.ofRealHom)
    balancedPlaneRealBasis_orthogonal
  change (balancedPlaneRealBasis * balancedPlaneRealBasisᵀ).map Complex.ofRealHom =
    (1 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofRealHom at h
  rw [Matrix.map_mul] at h
  have hstar : balancedPlaneRealBasisᵀ.map Complex.ofRealHom = balancedPlaneBasisᴴ := by
    ext i j
    simp [balancedPlaneBasis, Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def]
  rw [hstar] at h
  simpa [balancedPlaneBasis] using h

theorem balancedPlaneBasis_lastRow (j : Fin 3) :
    balancedPlaneBasis 2 j = (Real.sqrt (1 / 3) : ℂ) := by
  fin_cases j <;> simp [balancedPlaneBasis, balancedPlaneRealBasis]

private theorem balancedPlaneBasis_lastCoordinate (z : Fin 3 → ℂ) :
    (balancedPlaneBasis *ᵥ z) 2 = (Real.sqrt (1 / 3) : ℂ) * (z 0 + z 1 + z 2) := by
  simp only [Matrix.mulVec, dotProduct, balancedPlaneBasis_lastRow, Fin.sum_univ_three]
  ring

private noncomputable def balancedRephase (W : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) : ℂ :=
  conj (W 2 j) / (Real.sqrt (1 / 3) : ℂ)

private theorem balancedRephase_norm (W : Matrix (Fin 3) (Fin 3) ℂ)
    (hm : ∀ j, ‖W 2 j‖ ^ 2 = 1 / 3) (j : Fin 3) : ‖balancedRephase W j‖ = 1 := by
  have h : ‖W 2 j‖ = Real.sqrt (1 / 3) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [hm j, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)]
  rw [balancedRephase, norm_div, Complex.norm_conj, h, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1/3)).ne']

private theorem balancedRephase_diagonal_unitary (W : Matrix (Fin 3) (Fin 3) ℂ)
    (hm : ∀ j, ‖W 2 j‖ ^ 2 = 1 / 3) :
    Matrix.diagonal (balancedRephase W) * (Matrix.diagonal (balancedRephase W))ᴴ = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have h (j : Fin 3) : balancedRephase W j * star (balancedRephase W j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, balancedRephase_norm W hm j, one_pow]
    simp
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [Pi.star_apply] using h i
  · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]

private theorem balancedRephase_lastRow (W : Matrix (Fin 3) (Fin 3) ℂ)
    (hm : ∀ j, ‖W 2 j‖ ^ 2 = 1 / 3) (j : Fin 3) :
    (W * Matrix.diagonal (balancedRephase W)) 2 j = (Real.sqrt (1 / 3) : ℂ) := by
  have hc : (Real.sqrt (1 / 3) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1/3)).ne'
  rw [Matrix.mul_diagonal, balancedRephase, ← mul_div_assoc, Complex.mul_conj, ← Complex.sq_norm, hm j]
  apply (div_eq_iff hc).mpr
  rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)]

private def balancedPlaneIndex (i : Fin 2) : Fin 3 := i.castSucc

private theorem balanced_leading_block
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A * Aᴴ = 1)
    (hrow : ∀ j, A 2 j = (1 : Matrix (Fin 3) (Fin 3) ℂ) 2 j) :
    let B := A.submatrix balancedPlaneIndex balancedPlaneIndex
    B * Bᴴ = 1 ∧
    (∀ z : Fin 3 → ℂ, ∀ i : Fin 2,
      (A *ᵥ z) (balancedPlaneIndex i) = (B *ᵥ fun j => z (balancedPlaneIndex j)) i) ∧
    (∀ z : Fin 3 → ℂ, (A *ᵥ z) 2 = z 2) := by
  let B := A.submatrix balancedPlaneIndex balancedPlaneIndex
  have hcol (i : Fin 3) : A i 2 = (1 : Matrix (Fin 3) (Fin 3) ℂ) i 2 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i 2) hA
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, hrow] using h
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M (balancedPlaneIndex i) (balancedPlaneIndex j)) hA
    fin_cases i <;> fin_cases j <;>
      simpa [B, balancedPlaneIndex, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Fin.sum_univ_two, hcol] using h
  · intro z i
    fin_cases i <;>
      simp [B, balancedPlaneIndex, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hcol]
  · intro z
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hrow]

theorem balanced_symmetric_block_unitary
    (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B * Bᴴ = 1) :
    (Bᵀ * B).IsSymm ∧ (Bᵀ * B) * (Bᵀ * B)ᴴ = 1 := by
  have hB' : Bᴴ * B = 1 := Matrix.mul_eq_one_comm.mp hB
  have hT : Bᵀ * (Bᵀ)ᴴ = 1 := by
    have H := congrArg Matrix.transpose hB'
    have he : (Bᴴ)ᵀ = (Bᵀ)ᴴ := by ext i j; rfl
    simpa [Matrix.transpose_mul, he] using H
  refine ⟨?_, ?_⟩
  · show (Bᵀ * B)ᵀ = Bᵀ * B
    simp [Matrix.transpose_mul]
  · rw [Matrix.conjTranspose_mul]
    calc
      _ = Bᵀ * (B * Bᴴ) * (Bᵀ)ᴴ := by noncomm_ring
      _ = 1 := by simp [hB, hT]

/-- The first coordinate of the explicit plane basis. -/
theorem balancedPlaneBasis_firstCoordinate (z : Fin 3 → ℂ) :
    (balancedPlaneBasis *ᵥ z) 0 = (Real.sqrt (1 / 6) : ℂ) * (2 * z 0 - z 1 - z 2) := by
  simp [balancedPlaneBasis, balancedPlaneRealBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The second coordinate of the explicit plane basis. -/
theorem balancedPlaneBasis_secondCoordinate (z : Fin 3 → ℂ) :
    (balancedPlaneBasis *ᵥ z) 1 = (Real.sqrt (1 / 2) : ℂ) * (z 1 - z 2) := by
  simp [balancedPlaneBasis, balancedPlaneRealBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Extract the two-dimensional symmetric unitary after rephasing a
balanced weighted form. The output identity uses the same torus test
domain as the original polynomial. -/
theorem balanced_weightedForm_plane_reduction
    (p : Polynomial 3) (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : W * Wᴴ = 1)
    (d : Fin 3 → ℝ) (hd : ∀ j, d j = 1 / 3) (hm : ∀ j, ‖W 2 j‖ ^ 2 = 1 / 3)
    (t : ℝ) (hq : ∀ v : Torus 3, let Y := weightedUnitaryCoordinates W d v.val
      MvPolynomial.eval v.val p = Y 0 ^ 2 + Y 1 ^ 2 + (t : ℂ) * Y 2 ^ 2) :
    ∃ (phase : Fin 3 → ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j, ‖phase j‖ = 1) ∧ S.IsSymm ∧ S * Sᴴ = 1 ∧
      ∀ z : Torus 3, let Z := balancedPlaneBasis *ᵥ z.val
        MvPolynomial.eval (fun j => phase j * z.val j) p =
          (1 / 3 : ℂ) * MvPolynomial.eval (fun j : Fin 2 => Z j.castSucc) (quadraticPolynomial S) +
            ((t : ℂ) / 9) * (z.val 0 + z.val 1 + z.val 2) ^ 2 := by
  let phase := balancedRephase W
  let D := Matrix.diagonal phase
  let V := W * D
  let A := V * balancedPlaneBasisᴴ
  let B := A.submatrix balancedPlaneIndex balancedPlaneIndex
  let S := Bᵀ * B
  have hD : D * Dᴴ = 1 := balancedRephase_diagonal_unitary W hm
  have hp : balancedPlaneBasisᴴ * balancedPlaneBasis = 1 :=
    Matrix.mul_eq_one_comm.mp balancedPlaneBasis_unitary
  have hV : V * Vᴴ = 1 := by
    rw [show V = W * D from rfl, Matrix.conjTranspose_mul]
    calc
      _ = W * (D * Dᴴ) * Wᴴ := by noncomm_ring
      _ = 1 := by simp [hD, hW]
  have hA : A * Aᴴ = 1 := by
    rw [show A = V * balancedPlaneBasisᴴ from rfl, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc
      _ = V * (balancedPlaneBasisᴴ * balancedPlaneBasis) * Vᴴ := by noncomm_ring
      _ = 1 := by simp [hp, hV]
  have hrow (j : Fin 3) : A 2 j = (1 : Matrix (Fin 3) (Fin 3) ℂ) 2 j := by
    rw [← balancedPlaneBasis_unitary]
    change ((W * Matrix.diagonal (balancedRephase W)) * balancedPlaneBasisᴴ) 2 j = _
    simp only [Matrix.mul_apply, balancedRephase_lastRow W hm, balancedPlaneBasis_lastRow]
  obtain ⟨hB, hrows, hlast⟩ := balanced_leading_block A hA hrow
  obtain ⟨hSs, hSu⟩ := balanced_symmetric_block_unitary B hB
  refine ⟨phase, S, balancedRephase_norm W hm, hSs, hSu, ?_⟩
  intro z
  let Z := balancedPlaneBasis *ᵥ z.val
  let Z₂ (j : Fin 2) := Z (balancedPlaneIndex j)
  let v : Torus 3 := ⟨fun j => phase j * z.val j,
    fun j => by rw [norm_mul, balancedRephase_norm W hm j, z.property j, one_mul]⟩
  let c : ℂ := Real.sqrt (1 / 3)
  let Y := weightedUnitaryCoordinates W d v.val
  have hc : c ^ 2 = (1 / 3 : ℂ) := by
    rw [show c = (Real.sqrt (1 / 3) : ℂ) from rfl, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)]
    norm_num
  have hY : Y = c • (A *ᵥ Z) := by
    have hf : (fun j => (Real.sqrt (d j) : ℂ) * v.val j) = c • (D *ᵥ z.val) := by
      funext j
      rw [hd j]
      simp [D, c, v, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    unfold Y weightedUnitaryCoordinates
    rw [hf, Matrix.mulVec_smul, Matrix.mulVec_mulVec, show W * D = V from rfl]
    change _ = c • ((V * balancedPlaneBasisᴴ) *ᵥ (balancedPlaneBasis *ᵥ z.val))
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hp, Matrix.mul_one]
  have hY₀ : Y 0 = c * (B *ᵥ Z₂) 0 := by
    rw [hY, Pi.smul_apply, smul_eq_mul]
    exact congrArg (c * ·) (hrows Z 0)
  have hY₁ : Y 1 = c * (B *ᵥ Z₂) 1 := by
    rw [hY, Pi.smul_apply, smul_eq_mul]
    exact congrArg (c * ·) (hrows Z 1)
  have hY₂ : Y 2 = c * (c * (z.val 0 + z.val 1 + z.val 2)) := by
    rw [hY, Pi.smul_apply, smul_eq_mul, hlast]
    exact congrArg (c * ·) (balancedPlaneBasis_lastCoordinate z.val)
  have hqS : MvPolynomial.eval Z₂ (quadraticPolynomial S) =
      (B *ᵥ Z₂) 0 ^ 2 + (B *ᵥ Z₂) 1 ^ 2 := by
    simpa [S, Fin.sum_univ_two] using eval_quadratic_congruence B (fun _ => 1) Z₂
  change MvPolynomial.eval v.val p = (1 / 3 : ℂ) * MvPolynomial.eval Z₂
    (quadraticPolynomial S) + ((t : ℂ) / 9) * (z.val 0 + z.val 1 + z.val 2) ^ 2
  rw [hq v]
  change Y 0 ^ 2 + Y 1 ^ 2 + (t : ℂ) * Y 2 ^ 2 = _
  rw [hY₀, hY₁, hY₂, hqS]
  simp only [mul_pow, hc]
  ring

end Tridisk

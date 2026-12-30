import Tridisk.Homogeneous.TakagiNormalForm
import Tridisk.ContactGeometry.TakagiCorners
import Mathlib.Tactic

/-! The largest Takagi coefficient is the Hilbert operator norm, with an
explicit unit Takagi vector. -/

namespace Tridisk.ContactGeometry

open Complex Matrix
open scoped Matrix Matrix.L2OpNorm ComplexConjugate

private theorem matrix_unitary_norm_one {d : ℕ} [NeZero d] (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ‖U‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  have hU₁ : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  rw [hU₁, norm_one] at h
  nlinarith [norm_nonneg U]

private theorem matrix_diagonal_norm_le {d : ℕ} (s : Fin d → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ r) :
    ‖Matrix.diagonal (fun i => (s i : ℂ))‖ ≤ r := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖(Matrix.diagonal (fun i => (s i : ℂ)) *ᵥ (v : Fin d → ℂ)) i‖^2 ≤ r^2 * ‖v i‖^2
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hs i).1]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (hs i).1 hr).mpr (hs i).2) (sq_nonneg _)

/-- A complex symmetric matrix has a unit vector satisfying the Takagi
equation with its exact Hilbert operator norm. -/
theorem exists_takagiNorm_vector {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsSymm) :
    ∃ x : EuclideanSpace ℂ (Fin d), ‖x‖ = 1 ∧
      (A *ᵥ (x : Fin d → ℂ)) = (‖A‖ : ℂ) • pointwiseConj x := by
  obtain ⟨U,s,hU,hs,eA⟩ := exists_autonne_takagi A hA
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d)) s Finset.univ_nonempty
  let r := s j
  have hr : 0 ≤ r := hs j
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUt : Uᵀ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change Uᵀ * (Uᵀ)ᴴ = 1
    have hh : Uᵀ * (Uᵀ)ᴴ = (Uᴴ * U)ᵀ := by
      ext i j
      simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply,mul_comm]
    rw [hh,hUU',Matrix.transpose_one]
  have hnorm_le : ‖A‖ ≤ r := by
    rw [eA]
    calc
      _ ≤ ‖Uᵀ * Matrix.diagonal (fun i => (s i : ℂ))‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᵀ‖ * ‖Matrix.diagonal (fun i => (s i : ℂ))‖) * ‖U‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ r := by
        rw [matrix_unitary_norm_one U hU, matrix_unitary_norm_one Uᵀ hUt, one_mul, mul_one]
        exact matrix_diagonal_norm_le s r hr (fun i => ⟨hs i,hj i (Finset.mem_univ _)⟩)
  let e : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single j 1
  let x : EuclideanSpace ℂ (Fin d) := Uᴴ *ᵥ (e : Fin d → ℂ)
  have ex : U *ᵥ (x : Fin d → ℂ) = (e : Fin d → ℂ) := by
    change U *ᵥ (Uᴴ *ᵥ (e : Fin d → ℂ)) = _
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have he : ‖e‖ = 1 := by simp [e]
  have hnU : ‖U‖ = 1 := matrix_unitary_norm_one U hU
  have hnU' : ‖Uᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, hnU]
  have hx : ‖x‖ = 1 := by
    apply le_antisymm
    · simpa [x, hnU',he] using Matrix.l2_opNorm_mulVec Uᴴ e
    · have h := Matrix.l2_opNorm_mulVec U x
      simp only [ex, hnU, one_mul] at h
      change ‖e‖ ≤ ‖x‖ at h
      simpa only [he] using h
  have hD : Matrix.diagonal (fun i => (s i : ℂ)) *ᵥ (e : Fin d → ℂ) =
      (r : ℂ) • (e : Fin d → ℂ) := by
    ext i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, e,
      EuclideanSpace.single_apply]
    by_cases hi : i = j <;> simp [hi,r]
  have hstar : Uᵀ *ᵥ (e : Fin d → ℂ) = pointwiseConj x := by
    ext i
    simp [x, e, Matrix.mulVec, dotProduct, EuclideanSpace.single_apply,
      Finset.sum_ite_eq', Matrix.conjTranspose_apply, Matrix.transpose_apply,pointwiseConj]
  have hvec : A *ᵥ (x : Fin d → ℂ) = (r : ℂ) • pointwiseConj x := by
    rw [eA, ← Matrix.mulVec_mulVec, ex, ← Matrix.mulVec_mulVec, hD, Matrix.mulVec_smul, hstar]
  have hrnorm : r ≤ ‖A‖ := by
    have H := Matrix.l2_opNorm_mulVec A x
    rw [hvec,hx,mul_one] at H
    change ‖(r : ℂ) • ((WithLp.equiv 2 (Fin d → ℂ)).symm (pointwiseConj x))‖ ≤ ‖A‖ at H
    rw [norm_smul,norm_star_euclid,hx,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at H
    exact H
  exact ⟨x, hx, (le_antisymm hrnorm hnorm_le) ▸ hvec⟩

end Tridisk.ContactGeometry

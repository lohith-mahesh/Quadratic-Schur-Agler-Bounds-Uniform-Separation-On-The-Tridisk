import Tridisk.RealGraded.RecoveryColumns
import Tridisk.Foundations.Constants

/-! Positive middle-grade corrections and contraction estimates. -/

namespace Tridisk.RealGraded

open scoped Matrix ComplexOrder
open Matrix

noncomputable section
variable {n a b c : Type*} [Fintype n] [DecidableEq n]

@[simp] theorem realMatrix_mul [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) :
    realMatrix (A * B) = realMatrix A * realMatrix B :=
  Matrix.map_mul (f := Complex.ofRealHom)

@[simp] theorem realMatrix_transpose (A : Matrix a b ℝ) :
    realMatrix Aᵀ = (realMatrix A)ᵀ := rfl

@[simp] theorem realMatrix_conjTranspose (A : Matrix a b ℝ) :
    (realMatrix A)ᴴ = realMatrix Aᵀ := by
  ext i j
  simp [realMatrix, Matrix.conjTranspose_apply, Complex.star_def]

@[simp] theorem realMatrix_conj (A : Matrix a b ℝ) :
    (realMatrix A).map (starRingEnd ℂ) = realMatrix A := by
  ext i j
  simp [realMatrix, Complex.star_def]

@[simp] theorem realMatrix_add (A B : Matrix a b ℝ) :
    realMatrix (A + B) = realMatrix A + realMatrix B := by
  ext i j
  simp [realMatrix]

@[simp] theorem realMatrix_sub (A B : Matrix a b ℝ) :
    realMatrix (A - B) = realMatrix A - realMatrix B := by
  ext i j
  simp [realMatrix]

omit [Fintype n] in
@[simp] theorem realMatrix_one :
    realMatrix (1 : Matrix n n ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [realMatrix, Matrix.one_apply, h]

@[simp] theorem realMatrix_smul (k : ℝ) (A : Matrix a b ℝ) :
    realMatrix (k • A) = (k : ℂ) • realMatrix A := by
  ext i j
  simp [realMatrix]

theorem posSemidef_realMatrix {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (realMatrix A).PosSemidef := by
  let S := hA.sqrt
  have hS : Sᵀ = S := by simpa using hA.posSemidef_sqrt.1
  have he : realMatrix A = (realMatrix S)ᴴ * realMatrix S := by
    rw [realMatrix_conjTranspose, ← realMatrix_mul, hS, ← hA.sqrt_mul_self]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq n] in
theorem real_psd_smul {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {k : ℝ} (hk : 0 ≤ k) : (k • A).PosSemidef := by
  constructor
  · simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.1.eq]
  · intro x
    simpa only [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul] using mul_nonneg hk (hA.2 x)

theorem recovery_middle_psd (X : Matrix n n ℝ)
    (h : (X - (7/10 : ℝ) • 1).PosSemidef) :
    (1 - gamma⁻¹ • (1 + X - X*X)).PosSemidef := by
  let Y : Matrix n n ℝ := X - (7/10 : ℝ) • 1
  have hY : Y.PosSemidef := h
  have hscalar : ((gamma - 121/100) • (1 : Matrix n n ℝ)).PosSemidef :=
    real_psd_smul .one (sub_nonneg.mpr covarianceCap_lt_gamma.le)
  have he : 1 - gamma⁻¹ • (1 + X - X*X) =
      gamma⁻¹ • ((gamma - 121/100) • (1 : Matrix n n ℝ) + Y*Y + (2/5 : ℝ) • Y) := by
    have hI : (1 : Matrix n n ℝ) = gamma⁻¹ • (gamma • (1 : Matrix n n ℝ)) := by
      rw [smul_smul, inv_mul_cancel₀ gamma_pos.ne', one_smul]
    conv_lhs =>
      arg 1
      rw [hI]
    rw [← smul_sub]
    congr 1
    dsimp [Y]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [he]
  exact real_psd_smul ((hscalar.add (by simpa only [pow_two] using hY.pow 2)).add
    (real_psd_smul hY (by norm_num))) (inv_nonneg.mpr gamma_pos.le)

theorem recovery_complement_psd (X : Matrix n n ℝ) (h₀ : (1-X).PosSemidef)
    (h₁ : (X-X*X).PosSemidef) : (gamma⁻¹ • (1-X*X)).PosSemidef := by
  apply real_psd_smul _ (inv_nonneg.mpr gamma_pos.le)
  convert h₀.add h₁ using 1
  abel

end
end Tridisk.RealGraded

import Tridisk.RealGraded.Blocks

/-! Euclidean direct sums and products used to amplify finite scalar compression maps. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm
open Matrix

noncomputable section

variable {a b c s : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype s]
  [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq s]

omit [DecidableEq a] in
/-- Squared Euclidean norm, written in matrix coordinates. -/
theorem euc_sq (x : EuclideanSpace ℂ a) : ‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ x

omit [DecidableEq b] in
/-- Pointwise squared estimates imply an operator norm estimate. -/
theorem opNorm_le_of_sq (A : Matrix b a ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : a → ℂ, (∑ i, ‖(A *ᵥ x) i‖ ^ 2) ≤ r ^ 2 * ∑ i, ‖x i‖ ^ 2) :
    ‖A‖ ≤ r := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow, euc_sq, euc_sq]
  exact h x

omit [DecidableEq b] in
/-- An operator norm estimate bounds the squared norm of its action. -/
theorem sum_mulVec_sq_le (A : Matrix b a ℂ) (x : a → ℂ) {r : ℝ}
    (h : ‖A‖ ≤ r) : (∑ i, ‖(A *ᵥ x) i‖ ^ 2) ≤ r ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  let y : EuclideanSpace ℂ a := (EuclideanSpace.equiv a ℂ).symm x
  have ht := A.l2_opNorm_mulVec y
  have hn : 0 ≤ r := (norm_nonneg _).trans h
  have ht' := ht.trans (mul_le_mul_of_nonneg_right h (norm_nonneg y))
  have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hn (norm_nonneg _))).mpr ht'
  rwa [mul_pow, euc_sq, euc_sq] at hh

/-- Amplify a grade/sample map at every coefficient coordinate. -/
def amplify (A : Matrix b c ℂ) : Matrix (a × b) (a × c) ℂ :=
  fun i j => if i.1 = j.1 then A i.2 j.2 else 0

/-- Act on each sample independently by the corresponding coefficient matrix. -/
def bySample (A : s → Matrix b c ℂ) : Matrix (b × s) (c × s) ℂ :=
  fun i j => if i.2 = j.2 then A i.2 i.1 j.1 else 0

omit [Fintype b] [DecidableEq b] [DecidableEq c] in
@[simp] theorem amplify_mulVec (A : Matrix b c ℂ) (x : a × c → ℂ) (i : a × b) :
    (amplify A *ᵥ x) i = (A *ᵥ (fun k => x (i.1, k))) i.2 := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, amplify, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp

omit [Fintype b] [DecidableEq b] [DecidableEq c] in
@[simp] theorem bySample_mulVec (A : s → Matrix b c ℂ) (x : c × s → ℂ) (i : b × s) :
    (bySample A *ᵥ x) i = (A i.2 *ᵥ (fun k => x (k, i.2))) i.1 := by
  classical
  simp [mulVec, dotProduct, Fintype.sum_prod_type, bySample, ite_mul, Finset.sum_ite_eq]

omit [DecidableEq b] in
theorem amplify_norm_le (A : Matrix b c ℂ) : ‖(amplify A : Matrix (a × b) (a × c) ℂ)‖ ≤ ‖A‖ := by
  apply opNorm_le_of_sq _ (norm_nonneg _)
  intro x
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa using sum_mulVec_sq_le A (fun k => x (i,k)) le_rfl

omit [DecidableEq b] in
theorem bySample_norm_le (A : s → Matrix b c ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z, ‖A z‖ ≤ r) : ‖bySample A‖ ≤ r := by
  apply opNorm_le_of_sq _ hr
  intro x
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  simpa using sum_mulVec_sq_le (A z) (fun k => x (k,z)) (h z)

omit [Fintype a] [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c] in
@[simp] theorem amplify_star (A : Matrix b c ℂ) :
    (amplify A : Matrix (a × b) (a × c) ℂ)ᴴ = amplify Aᴴ := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [conjTranspose_apply, amplify, h, eq_comm]

omit [Fintype b] [DecidableEq b] in
/-- Entrywise formula for the amplified compression. -/
theorem compression_entry (U W : Matrix s b ℂ) (A : s → Matrix a a ℂ)
    (i j : a × b) :
    (amplify (a := a) Uᴴ * bySample A * amplify (a := a) W) i j =
      ∑ z, star (U z i.2) * A z i.1 j.1 * W z j.2 := by
  simp only [mul_apply, Fintype.sum_prod_type, amplify, bySample, conjTranspose_apply,
    ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq]

/-- A shared finite dilation preserves the same bound at every matrix level. -/
theorem compression_norm_le (U W : Matrix s b ℂ) (A : s → Matrix a a ℂ)
    (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hA : ∀ z, ‖A z‖ ≤ r) :
    ‖(amplify (a := a) Uᴴ * bySample A * amplify (a := a) W)‖ ≤ r := by
  have ha := (bySample_norm_le A hr hA)
  have hu : ‖(amplify Uᴴ : Matrix (a × b) (a × s) ℂ)‖ ≤ 1 := by
    refine amplify_norm_le _ |>.trans ?_
    rwa [Matrix.l2_opNorm_conjTranspose]
  have hw : ‖(amplify W : Matrix (a × s) (a × b) ℂ)‖ ≤ 1 :=
    (amplify_norm_le _).trans hW
  calc
    _ ≤ (‖(amplify Uᴴ : Matrix (a × b) (a × s) ℂ)‖ * ‖bySample A‖) *
        ‖(amplify W : Matrix (a × s) (a × b) ℂ)‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ r := by
      calc
        _ ≤ ‖(amplify Uᴴ : Matrix (a × b) (a × s) ℂ)‖ * ‖bySample A‖ :=
          mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hw
        _ ≤ ‖bySample A‖ := mul_le_of_le_one_left (norm_nonneg _) hu
        _ ≤ r := ha

end

end Tridisk.RealGraded

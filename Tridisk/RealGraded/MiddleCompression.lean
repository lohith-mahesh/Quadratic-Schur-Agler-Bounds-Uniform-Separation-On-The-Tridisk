import Tridisk.RealGraded.WeightedCompression

/-! Middle-space compression preserves graded polynomial evaluation when the
two linear blocks and the independent quadratic corner are matched. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open Matrix

noncomputable section

variable {n m a : Type*} [Fintype n] [Fintype m] [Fintype a]
  [DecidableEq n] [DecidableEq m] [DecidableEq a]

/-- Extend a middle-space map by the identity on the endpoints. -/
def gradeMap (J : Matrix m n ℂ) : Matrix (Grade m) (Grade n) ℂ
  | .inl _, .inl _ => 1
  | .inr (.inl k), .inr (.inl j) => J k j
  | .inr (.inr _), .inr (.inr _) => 1
  | _, _ => 0

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
@[simp] theorem gradeMap_star (J : Matrix m n ℂ) :
    (gradeMap J)ᴴ = gradeMap Jᴴ := by
  ext i j
  rcases i with u | (k | u) <;> rcases j with u | (l | u) <;>
    simp [gradeMap, Matrix.conjTranspose_apply]

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
@[simp] theorem gradeMap_mul {l : Type*} (K : Matrix l m ℂ) (J : Matrix m n ℂ) :
    gradeMap K * gradeMap J = gradeMap (K * J) := by
  ext i j
  rcases i with u | (k | u) <;> rcases j with u | (l | u) <;>
    simp [gradeMap, Matrix.mul_apply, Fintype.sum_sum_type]

omit [Fintype n] in
@[simp] theorem gradeMap_one : gradeMap (1 : Matrix n n ℂ) = 1 := by
  ext i j
  rcases i with u | (k | u) <;> rcases j with u | (l | u) <;>
    simp [gradeMap, Matrix.one_apply]

omit [DecidableEq m] in
theorem gradeMap_norm_le_one (J : Matrix m n ℂ) (hJ : ‖J‖ ≤ 1) :
    ‖gradeMap J‖ ≤ 1 := by
  apply opNorm_le_of_sq _ zero_le_one
  intro x
  have hj := sum_mulVec_sq_le J (fun j => x (middle j)) hJ
  simp only [one_pow, one_mul] at hj ⊢
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  have hb : (gradeMap J *ᵥ x) bottom = x bottom := by
    simp [Matrix.mulVec, dotProduct, gradeMap, Fintype.sum_sum_type]
  have ht : (gradeMap J *ᵥ x) top = x top := by
    simp [Matrix.mulVec, dotProduct, gradeMap, Fintype.sum_sum_type]
  have hm k : (gradeMap J *ᵥ x) (middle k) =
      (J *ᵥ fun j => x (middle j)) k := by
    simp [Matrix.mulVec, dotProduct, gradeMap, Fintype.sum_sum_type]
  simp_rw [hb, ht, hm]
  linarith

theorem compress_word (J : Matrix m n ℂ) (u v : Fin 3 → n → ℂ)
    (u' v' : Fin 3 → m → ℂ)
    (hJ : Jᴴ * J = 1)
    (hu : ∀ i, Jᴴ *ᵥ u' i = u i)
    (hv : ∀ i, v' i ᵥ* J = v i)
    (h₂ : ∀ i j, (∑ k, v' i k * u' j k) = ∑ k, v i k * u j k)
    (l : List (Fin 3)) :
    (gradeMap J)ᴴ * wordBlock u' v' l * gradeMap J = wordBlock u v l := by
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
  · simp [wordBlock, hJ]
  · simp only [wordBlock, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, gradeMap_star]
    ext k l
    rcases k with u₁ | (k | u₁) <;> rcases l with u₂ | (l | u₂) <;>
      simp [mul_apply, Fintype.sum_sum_type, gradeMap, gradedBlock,
        ← hu i, ← hv i, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  · simp only [wordBlock, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, gradedBlock_mul, gradeMap_star, h₂]
    ext k l
    rcases k with u₁ | (k | u₁) <;> rcases l with u₂ | (l | u₂) <;>
      simp [mul_apply, Fintype.sum_sum_type, gradeMap, cornerBlock]
  · rw [wordBlock_long u v _ (by simp), wordBlock_long u' v' _ (by simp)]
    simp

theorem gradedEval_middle_compression (p : a → a → Polynomial 3)
    (J : Matrix m n ℂ) (u v : Fin 3 → n → ℂ) (u' v' : Fin 3 → m → ℂ)
    (hJ : Jᴴ * J = 1)
    (hu : ∀ i, Jᴴ *ᵥ u' i = u i) (hv : ∀ i, v' i ᵥ* J = v i)
    (h₂ : ∀ i j, (∑ k, v' i k * u' j k) = ∑ k, v i k * u j k) :
    gradedEval p u v =
      amplify (a := a) (gradeMap J)ᴴ * gradedEval p u' v' * amplify (a := a) (gradeMap J) := by
  let K := gradeMap J
  ext i j
  change _ = (amplify (a := a) Kᴴ * gradedEval p u' v' * amplify (a := a) K) i j
  simp only [mul_apply, Fintype.sum_prod_type, amplify, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, gradedEval, MvPolynomial.sum_def]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := (p i.1 j.1).support)]
  apply Finset.sum_congr rfl
  intro d _
  rw [compress_word J u v u' v' hJ hu hv h₂ (monomialLetters d) |>.symm]
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem gradedNorm_middle_compression (p : a → a → Polynomial 3)
    (J : Matrix m n ℂ) (u v : Fin 3 → n → ℂ) (u' v' : Fin 3 → m → ℂ)
    (hJ : Jᴴ * J = 1)
    (hu : ∀ i, Jᴴ *ᵥ u' i = u i) (hv : ∀ i, v' i ᵥ* J = v i)
    (h₂ : ∀ i j, (∑ k, v' i k * u' j k) = ∑ k, v i k * u j k) :
    ‖gradedEval p u v‖ ≤ ‖gradedEval p u' v'‖ := by
  rw [gradedEval_middle_compression p J u v u' v' hJ hu hv h₂]
  have hn : ‖gradeMap J‖ ≤ 1 := gradeMap_norm_le_one _ (norm_le_one_of_gram _ (by rw [hJ, sub_self]; exact .zero))
  have ha : ‖(amplify (a := a) (gradeMap J) : Matrix (a × Grade m) (a × Grade n) ℂ)‖ ≤ 1 :=
    (amplify_norm_le _).trans hn
  have hb : ‖(amplify (a := a) (gradeMap J)ᴴ : Matrix (a × Grade n) (a × Grade m) ℂ)‖ ≤ 1 :=
    (amplify_norm_le _).trans (by rwa [Matrix.l2_opNorm_conjTranspose])
  exact (Matrix.l2_opNorm_mul _ _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) ha).trans <|
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)

end
end Tridisk.RealGraded

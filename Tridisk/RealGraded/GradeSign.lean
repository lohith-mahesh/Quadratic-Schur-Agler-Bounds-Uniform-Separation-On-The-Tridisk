import Tridisk.RealGraded.MatrixCompression

/-! Negating the outgoing row is unitary conjugation by a sign on the
last grade, also after matrix amplification. -/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix Matrix.L2OpNorm

noncomputable section
variable {a n : Type*} [Fintype a] [Fintype n] [DecidableEq a] [DecidableEq n]

private def gradeSign (i : Grade n) : ℂ :=
  if grade i = 2 then -1 else 1

private theorem word_outgoing_neg (u v : Fin 3 → n → ℂ) (l : List (Fin 3)) (i j : Grade n) :
    wordBlock u (fun t k => -v t k) l i j =
      gradeSign i * wordBlock u v l i j * gradeSign j := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  · simp only [wordBlock, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs with h
    · subst j
      unfold gradeSign
      split_ifs <;> norm_num
    · ring
  · rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [wordBlock, gradedBlock, gradeSign, grade]
  · rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [wordBlock, cornerBlock, gradeSign, grade, Finset.sum_neg_distrib]
  · rw [wordBlock_long _ _ _ (by simp), wordBlock_long _ _ _ (by simp)]
    simp

theorem gradedNorm_outgoing_neg_le (p : a → a → Polynomial 3) (u v : Fin 3 → n → ℂ) :
    ‖gradedEval p u (fun t k => -v t k)‖ ≤ ‖gradedEval p u v‖ := by
  let D : Matrix (a × Grade n) (a × Grade n) ℂ :=
    Matrix.diagonal (fun i => gradeSign i.2)
  have hD : ‖D‖ ≤ 1 := by
    apply opNorm_le_of_sq _ zero_le_one
    intro x
    have hnorm (i : a × Grade n) : ‖gradeSign i.2‖ = 1 := by
      unfold gradeSign
      split_ifs <;> simp
    simp [D, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, norm_mul, hnorm]
  have he : gradedEval p u (fun t k => -v t k) = D * gradedEval p u v * D := by
    ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, gradedEval, MvPolynomial.sum_def,
      Finset.mul_sum, Finset.sum_mul, word_outgoing_neg]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he]
  exact (Matrix.l2_opNorm_mul _ _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) hD).trans <|
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hD)

end
end Tridisk.RealGraded

import Tridisk.Certificates.PinnedLevelFourArithmetic

/-! The exact congruence lifting the checked principal part to the entire
degree-four residual. -/

namespace Tridisk.Certificates.PinnedLevelFour

open Matrix Finset
open scoped Matrix

private def principalRows : Matrix (Fin 27) (Fin 35) ℤ :=
  residual.submatrix principal id

private def nonPrincipal : Fin 8 → Fin 35 := ![26, 27, 28, 29, 31, 32, 33, 34]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem principal_cover :
    ∀ i : Fin 35, (∃ a : Fin 27, i = principal a) ∨ ∃ b : Fin 8, i = nonPrincipal b := by
  decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem principal_lifting_entries :
    ∀ a b : Fin 27, lifting (principal a) b = if a = b then liftingDen else 0 := by
  apply cases27
  all_goals decide +kernel

private def liftingRowOK (i : Fin 35) : Prop :=
  (List.finRange 35).all (fun j => decide (liftingDen * residual i j =
    ((List.finRange 27).map fun k => lifting i k * principalRows k j).sum)) = true

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem lifting_nonPrincipal :
    ∀ b : Fin 8, liftingRowOK (nonPrincipal b) := by
  apply cases8
  all_goals
    unfold liftingRowOK
    decide +kernel

private theorem lifting_rows :
    liftingDen • residual = lifting * principalRows := by
  ext i j
  rw [Matrix.smul_apply, Matrix.mul_apply, zsmul_eq_mul, Int.cast_id]
  change liftingDen * residual i j = ∑ k, lifting i k * residual (principal k) j
  rcases principal_cover i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · simp only [principal_lifting_entries, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · have hr := lifting_nonPrincipal b
    unfold liftingRowOK at hr
    have hi := (List.all_eq_true.mp hr) j (List.mem_finRange j)
    simpa only [decide_eq_true_eq, list_finRange_sum, principalRows, Matrix.submatrix_apply,
      id_eq] using hi

private theorem lifting_columns :
    liftingDen • principalRows = principalResidual * liftingᵀ := by
  ext i j
  have he := congrFun (congrFun lifting_rows j) (principal i)
  rw [Matrix.smul_apply, Matrix.mul_apply, zsmul_eq_mul, Int.cast_id] at he
  change liftingDen * residual j (principal i) =
    ∑ k, lifting j k * residual (principal k) (principal i) at he
  rw [Matrix.smul_apply, Matrix.mul_apply, zsmul_eq_mul, Int.cast_id]
  change liftingDen * residual (principal i) j =
    ∑ k, residual (principal i) (principal k) * lifting j k
  rw [show residual (principal i) j = residual j (principal i) from symmetricTable_symm _ _ _, he]
  apply Finset.sum_congr rfl
  intro k _
  rw [show residual (principal k) (principal i) = residual (principal i) (principal k) from symmetricTable_symm _ _ _, mul_comm]

theorem lifting_identity :
    (liftingDen * liftingDen) • residual = lifting * principalResidual * liftingᵀ := by
  rw [← smul_smul, lifting_rows, ← Matrix.mul_smul, lifting_columns, Matrix.mul_assoc]

end Tridisk.Certificates.PinnedLevelFour

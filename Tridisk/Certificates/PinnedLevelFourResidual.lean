import Tridisk.Certificates.PinnedLevelFourArithmetic

/-! The exact sparse placement identity for the degree-four dual residual. -/

namespace Tridisk.Certificates.PinnedLevelFour

open Matrix Finset
open scoped Matrix

private def shiftPreimage : Fin 3 → Fin 35 → Option (Fin 20) :=
  ![
    ![none, some 0, none, none, some 1, some 2, some 3, none, none, none, some 4, some 5, some 6, some 7, some 8, some 9, none, none, none, none, some 10, some 11, some 12, some 13, some 14, some 15, some 16, some 17, some 18, some 19, none, none, none, none, none],
    ![none, none, some 0, none, none, some 1, none, some 2, some 3, none, none, some 4, none, some 5, some 6, none, some 7, some 8, some 9, none, none, some 10, none, some 11, some 12, none, some 13, some 14, some 15, none, some 16, some 17, some 18, some 19, none],
    ![none, none, none, some 0, none, none, some 1, none, some 2, some 3, none, none, some 4, none, some 5, some 6, none, some 7, some 8, some 9, none, none, some 10, none, some 11, some 12, none, some 13, some 14, some 15, none, some 16, some 17, some 18, some 19]]

private theorem shiftPreimage_sound :
    ∀ (k : Fin 3) (i : Fin 35),
      Option.all (fun j => decide (i = shift k j)) (shiftPreimage k i) = true := by
  decide +kernel

private theorem shiftPreimage_complete : ∀ (k : Fin 3) (j : Fin 20),
    shiftPreimage k (shift k j) = some j := by
  decide +kernel

private def initialPreimage (i : Fin 35) : Option (Fin 20) :=
  if h : i.val < 20 then some ⟨i.val, h⟩ else none

private theorem shiftPreimage_spec (k : Fin 3) (i : Fin 35) (j : Fin 20) :
    shiftPreimage k i = some j ↔ i = shift k j := by
  constructor
  · intro h
    simpa only [h, Option.all_some, decide_eq_true_eq] using shiftPreimage_sound k i
  · rintro rfl
    exact shiftPreimage_complete k j

private theorem initialPreimage_spec (i : Fin 35) (j : Fin 20) :
    initialPreimage i = some j ↔ i = initialIndex j := by
  constructor
  · intro h
    unfold initialPreimage at h
    split at h
    · exact Fin.ext (congrArg (fun a : Fin 20 => a.val) (Option.some.inj h))
    · contradiction
  · rintro rfl
    simp [initialPreimage, initialIndex, j.isLt]

private def sparsePlaced (g : Fin 35 → Option (Fin 20))
    (B : Matrix (Fin 20) (Fin 20) ℤ) (i j : Fin 35) : ℤ :=
  match g i, g j with
  | some a, some b => B a b
  | _, _ => 0

private theorem sparsePlaced_eq (f : Fin 20 → Fin 35) (g : Fin 35 → Option (Fin 20))
    (hg : ∀ i j, g i = some j ↔ i = f j) (B : Matrix (Fin 20) (Fin 20) ℤ)
    (i j : Fin 35) :
    sparsePlaced g B i j = (placement ℤ f * B * (placement ℤ f)ᵀ) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, placement, ite_mul, mul_ite,
    zero_mul, mul_zero, one_mul, mul_one, ← hg]
  cases hi : g i <;> cases hj : g j <;> simp [sparsePlaced, hi, hj]

private def fastResidual (i j : Fin 35) : ℤ :=
  (if i = 0 ∧ j = 0 then 448 * (upperDen / 3) else 0) -
    upperDen * (coefficient i * coefficient j) +
    (((List.finRange 3).map fun k =>
      sparsePlaced (shiftPreimage k) (upperBlock k) i j -
      sparsePlaced initialPreimage (upperBlock k) i j).sum)

theorem diagonalEntry (a : ℤ) (i j : Fin 35) :
    (if i = 0 ∧ j = 0 then a else 0) = a * diagonal (Pi.single (0 : Fin 35) (1 : ℤ)) i j := by
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      simp
    · have hi' : (0 : Fin 35) ≠ i := Ne.symm hi
      simp [Matrix.diagonal_apply, Pi.single_apply, hi, hi']
  · have h : ¬ (i = 0 ∧ j = 0) := fun ⟨hi, hj⟩ => hij (hi.trans hj.symm)
    simp [Matrix.diagonal_apply, hij, h]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem residual_identity :
    residual = (448 * (upperDen / 3)) • diagonal (Pi.single (0 : Fin 35) (1 : ℤ)) -
      upperDen • vecMulVec coefficient coefficient +
      ∑ k : Fin 3, (placement ℤ (shift k) * upperBlock k * (placement ℤ (shift k))ᵀ -
        placement ℤ initialIndex * upperBlock k * (placement ℤ initialIndex)ᵀ) := by
  have hc : ∀ i : Fin 35,
      (List.finRange 35).all (fun j => decide (residual i j = fastResidual i j)) = true := by
    apply cases35
    all_goals decide +kernel
  have he (i j : Fin 35) : residual i j = fastResidual i j :=
    decide_eq_true_eq.mp ((List.all_eq_true.mp (hc i)) j (List.mem_finRange j))
  ext i j
  rw [he]
  simp only [fastResidual, list_finRange_sum, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    sparsePlaced_eq _ _ (shiftPreimage_spec _), sparsePlaced_eq _ _ initialPreimage_spec]
  simp only [zsmul_eq_mul, Int.cast_id]
  rw [diagonalEntry]

end Tridisk.Certificates.PinnedLevelFour

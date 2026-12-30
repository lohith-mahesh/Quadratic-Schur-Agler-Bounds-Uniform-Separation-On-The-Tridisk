import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-! The matrix product used in the interval replay is the lower-right
block after constant shears at the base jet matrix. -/
namespace Tridisk.FreeCoordinate

open Matrix

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem lowerRight_sheared_variation
    (X A' : Matrix n n ℝ) (B B' : Matrix n m ℝ)
    (C C' : Matrix m n ℝ) (D' : Matrix m m ℝ) :
    Matrix.toBlocks₂₂
      (Matrix.fromBlocks (1 : Matrix n n ℝ) (0 : Matrix n m ℝ) (-(C*X)) (1 : Matrix m m ℝ) *
        Matrix.fromBlocks A' B' C' D' *
        Matrix.fromBlocks (1 : Matrix n n ℝ) (-(X*B)) (0 : Matrix m n ℝ) (1 : Matrix m m ℝ)) =
      D' - C'*X*B + (C*X*A'*X*B - C*X*B') := by
  rw [Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp [Matrix.toBlocks₂₂,sub_eq_add_neg,Matrix.add_mul,Matrix.mul_add,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  ext i j
  simp only [Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply,neg_one_smul]
  abel

end Tridisk.FreeCoordinate

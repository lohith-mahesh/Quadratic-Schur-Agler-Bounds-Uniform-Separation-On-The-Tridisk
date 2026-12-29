import Tridisk.RealGraded.WeightedCompression

/-! The three grade pieces of a positive semidefinite form. -/

namespace Tridisk.RealGraded

open scoped Matrix ComplexOrder
open Matrix

noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

def threeDiagonal (a : ℂ) (M : Matrix n n ℂ) (b : ℂ) : Matrix (Grade n) (Grade n) ℂ
  | .inl _, .inl _ => a
  | .inr (.inl i), .inr (.inl j) => M i j
  | .inr (.inr _), .inr (.inr _) => b
  | _, _ => 0

omit [Fintype n] in
@[simp] theorem threeDiagonal_one : threeDiagonal 1 (1 : Matrix n n ℂ) 1 = 1 := by
  ext i j
  rcases i with a | (i | a) <;> rcases j with b | (j | b) <;>
    simp [threeDiagonal, Matrix.one_apply]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem threeDiagonal_sub (a b c d : ℂ) (A B : Matrix n n ℂ) :
    threeDiagonal a A b - threeDiagonal c B d = threeDiagonal (a-c) (A-B) (b-d) := by
  ext i j
  rcases i with a | (i | a) <;> rcases j with b | (j | b) <;>
    simp [threeDiagonal]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem threeDiagonal_smul (a b s : ℂ) (A : Matrix n n ℂ) :
    s • threeDiagonal a A b = threeDiagonal (s*a) (s • A) (s*b) := by
  ext i j
  rcases i with a | (i | a) <;> rcases j with b | (j | b) <;>
    simp [threeDiagonal]

omit [DecidableEq n] in
theorem threeDiagonal_psd {a b : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    (threeDiagonal a M b).PosSemidef := by
  constructor
  · ext i j
    rcases i with u | (i | u) <;> rcases j with v | (j | v) <;>
      simp [Matrix.conjTranspose_apply, threeDiagonal]
    · exact (IsSelfAdjoint.of_nonneg ha).star_eq
    · exact congrArg (fun A : Matrix n n ℂ => A i j) hM.1
    · exact (IsSelfAdjoint.of_nonneg hb).star_eq
  · intro x
    have h₀ := conjugate_nonneg ha (x bottom)
    have h₂ := conjugate_nonneg hb (x top)
    have h₁ := hM.2 (fun i => x (middle i))
    simpa [dotProduct, Matrix.mulVec, threeDiagonal, Fintype.sum_sum_type, mul_assoc]
      using add_nonneg h₀ (add_nonneg h₁ h₂)

end
end Tridisk.RealGraded

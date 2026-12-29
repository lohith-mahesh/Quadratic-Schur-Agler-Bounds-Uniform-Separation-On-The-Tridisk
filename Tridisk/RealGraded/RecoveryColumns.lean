import Tridisk.RealGraded.GradeDiagonal
import Tridisk.RealGraded.GradeMoments

/-! Column formulas recovering all three grades from complex torus moments
and a real middle-grade correction. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open Matrix

noncomputable section
variable {n s a : Type*} [Fintype n] [Fintype s] [Fintype a]
  [DecidableEq n] [DecidableEq s] [DecidableEq a]

def realMatrix {b c : Type*} (M : Matrix b c ℝ) : Matrix b c ℂ := M.map Complex.ofReal

def recoveryColumns (w : s → ℝ) (F : Matrix s n ℂ) (G : Matrix n n ℝ)
    (S T : ℝ) : Matrix (s ⊕ n) (Grade n) ℂ
  | .inl z, .inl _ => (S : ℂ) * w z
  | .inl z, .inr (.inl j) => (S : ℂ) * F z j
  | .inl z, .inr (.inr _) => (T : ℂ) * w z
  | .inr k, .inr (.inl j) => G k j
  | .inr _, _ => 0

def dualColumns (w : s → ℝ) (F : Matrix s n ℂ) (G : Matrix n n ℝ)
    (S T : ℝ) : Matrix (s ⊕ n) (Grade n) ℂ
  | .inl z, .inl _ => (T : ℂ) * w z
  | .inl z, .inr (.inl j) => (S : ℂ) * star (F z j)
  | .inl z, .inr (.inr _) => (S : ℂ) * w z
  | .inr k, .inr (.inl j) => G k j
  | .inr _, _ => 0

omit [DecidableEq s] in
private theorem complexWeight_sum (w : s → ℝ) (hw : ∑ z, w z ^ 2 = 1) :
    (∑ z, (w z : ℂ) ^ 2) = 1 := by exact_mod_cast hw

omit [DecidableEq s] in
private theorem sum_middle (x y : s → ℂ) (k : ℂ) :
    (∑ i, x i * (k * y i)) = k * ∑ i, x i * y i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq s] in
private theorem sum_weight_middle (w : s → ℝ) (hw : ∑ i, w i ^ 2 = 1) (k : ℂ) :
    (∑ i, (w i : ℂ) * (k * w i)) = k := by
  have hc : (∑ i, (w i : ℂ) * (w i : ℂ)) = 1 := by
    simpa [pow_two] using complexWeight_sum w hw
  rw [sum_middle, hc, mul_one]

omit [DecidableEq n] [DecidableEq s] in
theorem recoveryColumns_gram (w : s → ℝ) (hw : ∑ z, w z ^ 2 = 1)
    (F : Matrix s n ℂ) (G : Matrix n n ℝ) (S T : ℝ) :
    gradeDiagonal ((recoveryColumns w F G S T)ᴴ * recoveryColumns w F G S T) =
      threeDiagonal ((S : ℂ)^2) (((S : ℂ)^2) • (Fᴴ * F) + (realMatrix G)ᴴ * realMatrix G)
        ((T : ℂ)^2) := by
  ext b c
  rcases b with b | (i | b) <;> rcases c with c | (j | c) <;>
    simp [gradeDiagonal, grade, threeDiagonal, Matrix.mul_apply, Fintype.sum_sum_type,
      recoveryColumns, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_ofReal, realMatrix, ← Finset.mul_sum, mul_assoc]
  · rw [sum_weight_middle w hw, pow_two]
  · rw [sum_middle, pow_two, mul_assoc]
  · rw [sum_weight_middle w hw, pow_two]

omit [DecidableEq n] [DecidableEq s] in
theorem dualColumns_gram (w : s → ℝ) (hw : ∑ z, w z ^ 2 = 1)
    (F : Matrix s n ℂ) (G : Matrix n n ℝ) (S T : ℝ) :
    gradeDiagonal ((dualColumns w F G S T)ᴴ * dualColumns w F G S T) =
      threeDiagonal ((T : ℂ)^2)
        (((S : ℂ)^2) • ((Fᴴ * F).map (starRingEnd ℂ)) + (realMatrix G)ᴴ * realMatrix G)
        ((S : ℂ)^2) := by
  ext b c
  rcases b with b | (i | b) <;> rcases c with c | (j | c) <;>
    simp [gradeDiagonal, grade, threeDiagonal, Matrix.mul_apply, Fintype.sum_sum_type,
      dualColumns, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_ofReal, realMatrix, ← Finset.mul_sum, mul_assoc]
  · rw [sum_weight_middle w hw, pow_two]
  · rw [sum_middle, pow_two, mul_assoc]
  · rw [sum_weight_middle w hw, pow_two]

omit [DecidableEq n] [DecidableEq s] in
theorem weightedDual_gram (w : s → ℝ) (hw : ∑ z, w z ^ 2 = 1)
    (F : Matrix s n ℂ) (G : Matrix n n ℝ) (S T : ℝ) :
    gradeDiagonal ((recoveryColumns w F G S T)ᴴ * dualColumns w F G S T) =
      threeDiagonal ((S*T : ℝ) : ℂ)
        (((S : ℂ)^2) • ((Fᵀ * F).map (starRingEnd ℂ)) + (realMatrix G)ᴴ * realMatrix G)
        ((S*T : ℝ) : ℂ) := by
  ext b c
  rcases b with b | (i | b) <;> rcases c with c | (j | c) <;>
    simp [gradeDiagonal, grade, threeDiagonal, Matrix.mul_apply, Fintype.sum_sum_type,
      recoveryColumns, dualColumns, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_ofReal, realMatrix, ← Finset.mul_sum, mul_assoc]
  · simp [sum_weight_middle w hw]
  · rw [sum_middle, pow_two, mul_assoc]
  · simp [sum_weight_middle w hw, mul_comm]

/-- Extra torus samples carry only the middle correction, so they make no
contribution to the linear or quadratic moments. -/
def appendSamples (z : s → Fin 3 → ℂ) : s ⊕ n → Fin 3 → ℂ
  | .inl t => z t
  | .inr _ => fun _ => 1

omit [DecidableEq n] [DecidableEq s] in
theorem weightedDual_linear_in (w : s → ℝ) (F : Matrix s n ℂ) (G : Matrix n n ℝ)
    (S T : ℝ) (z : s → Fin 3 → ℂ) (i : Fin 3) (j : n) :
    (∑ t, star (recoveryColumns w F G S T t (middle j)) *
        appendSamples z t i * dualColumns w F G S T t bottom) =
      ((S*T : ℝ) : ℂ) * ∑ t, star (F t j) * (w t * z t i) := by
  simp only [Fintype.sum_sum_type, recoveryColumns, dualColumns, appendSamples, mul_zero,
    Finset.sum_const_zero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp [map_mul, Complex.star_def, Complex.conj_ofReal]
  ring

omit [DecidableEq n] [DecidableEq s] in
theorem weightedDual_linear_out (w : s → ℝ) (F : Matrix s n ℂ) (G : Matrix n n ℝ)
    (S T : ℝ) (z : s → Fin 3 → ℂ) (i : Fin 3) (j : n) :
    (∑ t, star (recoveryColumns w F G S T t top) *
        appendSamples z t i * dualColumns w F G S T t (middle j)) =
      ((S*T : ℝ) : ℂ) * ∑ t, star (F t j) * (w t * z t i) := by
  simp only [Fintype.sum_sum_type, recoveryColumns, dualColumns, appendSamples, star_zero,
    zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp [map_mul, Complex.star_def, Complex.conj_ofReal]
  ring

omit [DecidableEq n] [DecidableEq s] in
theorem weightedDual_quadratic (w : s → ℝ) (F : Matrix s n ℂ) (G : Matrix n n ℝ)
    (S T : ℝ) (z : s → Fin 3 → ℂ) (i j : Fin 3) :
    (∑ t, star (recoveryColumns w F G S T t top) *
        (appendSamples z t i * appendSamples z t j) * dualColumns w F G S T t bottom) =
      ((T : ℂ)^2) * ∑ t, (w t : ℂ)^2 * (z t i * z t j) := by
  simp only [Fintype.sum_sum_type, recoveryColumns, dualColumns, appendSamples, star_zero,
    zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp [map_mul, Complex.star_def, Complex.conj_ofReal]
  ring

end
end Tridisk.RealGraded

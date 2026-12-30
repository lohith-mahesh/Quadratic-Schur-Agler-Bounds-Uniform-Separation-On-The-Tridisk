import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! An entrywise row-sum certificate controls the quadratic-form change
between the center and the entire contact rectangle. -/

namespace Tridisk.FreeCoordinate

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem abs_bilinear_le_rowSum (A : Matrix ι ι ℝ) (ε : ℝ)
    (hs : ∀ i j, A i j = A j i) (hrows : ∀ i, ∑ j, |A i j| ≤ ε) (x : ι → ℝ) :
    |dotProduct x (A *ᵥ x)| ≤ ε * ∑ i, (x i) ^ 2 := by
  let S : ℝ := ∑ i, ∑ j, |A i j| * (x i) ^ 2
  let T : ℝ := ∑ i, ∑ j, |A i j| * (x j) ^ 2
  have hTS : T = S := by
    unfold T S
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
  have hST :
      (∑ i, ∑ j, |A i j| * (((x i) ^ 2 + (x j) ^ 2) / 2)) = (S + T) / 2 := by
    unfold S T
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  have hmain : S ≤ ε * ∑ i, (x i) ^ 2 := by
    unfold S
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrows i) (sq_nonneg _)
  have hq : dotProduct x (A *ᵥ x) = ∑ i, ∑ j, x i * A i j * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hq]
  calc
    _ ≤ ∑ i, |∑ j, x i * A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |x i * A i j * x j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j| * (((x i) ^ 2 + (x j) ^ 2) / 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hxy : |x i| * |x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
        nlinarith only [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      simpa only [abs_mul, mul_assoc, mul_left_comm (|A i j|) (|x i|)] using
        mul_le_mul_of_nonneg_left hxy (abs_nonneg (A i j))
    _ = S := by rw [hST, hTS]; ring
    _ ≤ _ := hmain

theorem strict_negative_under_rowSum (H E : Matrix ι ι ℝ) (δ ε : ℝ)
    (hE : ∀ i j, E i j = E j i) (hrows : ∀ i, ∑ j, |E i j| ≤ ε)
    (hδ : ε < δ) (x : ι → ℝ) (hx : x ≠ 0)
    (hH : dotProduct x (H *ᵥ x) ≤ -δ * ∑ i, (x i) ^ 2) :
    dotProduct x ((H + E) *ᵥ x) < 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hp : 0 < ∑ i, (x i) ^ 2 :=
    (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  have hEst :=
    (le_abs_self (dotProduct x (E *ᵥ x))).trans (abs_bilinear_le_rowSum E ε hE hrows x)
  rw [Matrix.add_mulVec, dotProduct_add]
  linarith only [hH, hEst, mul_lt_mul_of_pos_right hδ hp]

/-- For a negative semidefinite real Hessian, a vanishing directional
second variation is a genuine null direction. -/
theorem null_of_negative_semidefinite [DecidableEq ι] (H : Matrix ι ι ℝ)
    (hH : (-H).PosSemidef) (v : ι → ℝ) (hv : dotProduct v (H *ᵥ v) = 0) :
    H *ᵥ v = 0 := by
  have hstar : star v = v := by ext i; simp
  have h : dotProduct (star v) ((-H) *ᵥ v) = 0 := by
    rw [hstar, Matrix.neg_mulVec, dotProduct_neg, hv, neg_zero]
  simpa only [Matrix.neg_mulVec, neg_eq_zero] using (hH.dotProduct_mulVec_zero_iff v).mp h

end Tridisk.FreeCoordinate

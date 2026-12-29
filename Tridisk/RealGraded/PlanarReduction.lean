import Tridisk.RealGraded.Blocks
import Mathlib.Data.Fin.VecNotation

/-! Every real three-vector correlation matrix is a convex mixture of two
planar Grams. Fixing the third vector gives an explicit decomposition and
avoids an abstract extreme-point theorem. -/

namespace Tridisk.RealGraded

open scoped Matrix
open Matrix

noncomputable section
variable {n : Type*} [Fintype n]

def planarColumns (A B R S : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  fun k i => (!![A, B, 1; R, S, 0] : Matrix (Fin 2) (Fin 3) ℝ) k i

theorem planarColumns_surjective {A B R S : ℝ} (h : R ≠ 0 ∨ S ≠ 0) :
    Function.Surjective (planarColumns A B R S).mulVec := by
  intro x
  rcases h with h | h
  · refine ⟨![x 1 / R, 0, x 0 - A * (x 1 / R)], ?_⟩
    funext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, planarColumns, Fin.sum_univ_three]
    field_simp [h]
  · refine ⟨![0, x 1 / S, x 0 - B * (x 1 / S)], ?_⟩
    funext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, planarColumns, Fin.sum_univ_three]
    field_simp [h]

theorem real_gram_two_planar (u : Fin 3 → n → ℝ)
    (hu : ∀ i, ∑ k, u i k ^ 2 = 1) :
    ∃ d : ℕ, d ≤ 2 ∧ ∃ (P Q : Matrix (Fin d) (Fin 3) ℝ) (t : ℝ),
      0 ≤ t ∧ t ≤ 1 ∧ Function.Surjective P.mulVec ∧ Function.Surjective Q.mulVec ∧
      (∀ i, (Pᵀ * P) i i = 1) ∧ (∀ i, (Qᵀ * Q) i i = 1) ∧
      ∀ i j, (∑ k, u i k * u j k) = t * (Pᵀ * P) i j + (1-t) * (Qᵀ * Q) i j := by
  let A := ∑ k, u 0 k * u 2 k
  let B := ∑ k, u 1 k * u 2 k
  let C := ∑ k, u 0 k * u 1 k
  let R := Real.sqrt (1-A^2)
  let S := Real.sqrt (1-B^2)
  let x := fun k => u 0 k - A * u 2 k
  let y := fun k => u 1 k - B * u 2 k
  have hxx : (∑ k, x k ^ 2) = 1 - A^2 := by
    have h₀ (k : n) : x k ^ 2 = u 0 k ^ 2 - 2*A*(u 0 k*u 2 k) + A^2*(u 2 k^2) := by
      dsimp [x]
      ring
    simp only [h₀, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    change 1 - 2*A*A + A^2*1 = _
    ring
  have hyy : (∑ k, y k ^ 2) = 1 - B^2 := by
    have h₀ (k : n) : y k ^ 2 = u 1 k ^ 2 - 2*B*(u 1 k*u 2 k) + B^2*(u 2 k^2) := by
      dsimp [y]
      ring
    simp only [h₀, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    change 1 - 2*B*B + B^2*1 = _
    ring
  have hxy : (∑ k, x k*y k) = C-A*B := by
    have h₀ (k : n) : x k * y k = u 0 k*u 1 k - B*(u 0 k*u 2 k) -
        A*(u 1 k*u 2 k) + (A*B)*(u 2 k^2) := by
      dsimp [x,y]
      ring
    simp only [h₀, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
    change C - B*A - A*B + A*B*1 = _
    ring
  have hR : R^2 = 1-A^2 := Real.sq_sqrt (hxx ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hS : S^2 = 1-B^2 := Real.sq_sqrt (hyy ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [hxy, hxx, hyy, ← hR, ← hS, ← mul_pow] at hCS
  have hCA : |C-A*B| ≤ R*S := by
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hR₀ hS₀)).mp (by simpa only [sq_abs] using hCS)
  obtain ⟨hCA₁,hCA₂⟩ := abs_le.mp hCA
  let t := if R*S = 0 then 1/2 else (1+(C-A*B)/(R*S))/2
  have ht : 0 ≤ t ∧ t ≤ 1 := by
    by_cases h : R*S=0
    · norm_num [t,h]
    · have h' : 0 < R*S := lt_of_le_of_ne (mul_nonneg hR₀ hS₀) (Ne.symm h)
      have h₁ : -1 ≤ (C-A*B)/(R*S) := by
        rw [le_div_iff₀ h']
        linarith
      have h₂ : (C-A*B)/(R*S) ≤ 1 := by
        rw [div_le_iff₀ h']
        linarith
      dsimp [t]
      rw [if_neg h]
      constructor <;> linarith
  have htC : t*(A*B+R*S)+(1-t)*(A*B-R*S)=C := by
    by_cases h : R*S=0
    · have hc : C = A*B := by rw [h] at hCA; rw [abs_nonpos_iff] at hCA; linarith
      simp [h,t,hc]
      ring
    · simp only [t,if_neg h]
      field_simp [h]
      ring
  by_cases hs : R ≠ 0 ∨ S ≠ 0
  · let P := planarColumns A B R S
    let Q := planarColumns A B R (-S)
    have hP : Function.Surjective P.mulVec := planarColumns_surjective hs
    have hQ : Function.Surjective Q.mulVec := planarColumns_surjective (by simpa)
    refine ⟨2, le_rfl, P, Q, t, ht.1, ht.2, hP, hQ, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [P, planarColumns, Matrix.mul_apply, Fin.sum_univ_two]
      · nlinarith only [hR]
      · nlinarith only [hS]
    · intro i
      fin_cases i <;> simp [Q, planarColumns, Matrix.mul_apply, Fin.sum_univ_two]
      · nlinarith only [hR]
      · nlinarith only [hS]
    · have hflip (i j : Fin 3) : (∑ k, u i k * u j k) = ∑ k, u j k * u i k := by simp [mul_comm]
      have hdiag (i : Fin 3) : (∑ k, u i k * u i k) = 1 := by simpa [pow_two] using hu i
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [P,Q,planarColumns, Matrix.mul_apply, Fin.sum_univ_two, hdiag]
      all_goals first
        | exact htC.symm
        | simpa only [hflip 1 0, mul_comm B A, mul_comm S R, mul_neg, neg_mul, sub_eq_add_neg]
            using htC.symm
        | change A = _; ring
        | change B = _; ring
        | rw [hflip 2 0]; change A = _; ring
        | rw [hflip 2 1]; change B = _; ring
        | nlinarith only [hR, hS, ht.1, ht.2]
  · have hRz : R=0 := by push_neg at hs; exact hs.1
    have hSz : S=0 := by push_neg at hs; exact hs.2
    have hA : A*A=1 := by nlinarith only [hR, hRz]
    have hB : B*B=1 := by nlinarith only [hS, hSz]
    have hC : C=A*B := by
      rw [hRz, zero_mul, abs_nonpos_iff] at hCA
      linarith
    let P : Matrix (Fin 1) (Fin 3) ℝ := fun _ i => ![A,B,1] i
    have hP : Function.Surjective P.mulVec := by
      intro x
      refine ⟨![0,0,x 0], ?_⟩
      funext k
      fin_cases k
      simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hp (i : Fin 3) : (Pᵀ * P) i i = 1 := by
      fin_cases i <;> simp [P, Matrix.mul_apply, Fin.sum_univ_one, hA, hB]
    refine ⟨1, by omega, P, P, 1, zero_le_one, le_rfl, hP, hP, hp, hp, ?_⟩
    intro i j
    simp only [sub_self, zero_mul, one_mul, add_zero]
    have hflip (i j : Fin 3) : (∑ k, u i k * u j k) = ∑ k, u j k * u i k := by simp [mul_comm]
    have hdiag (i : Fin 3) : (∑ k, u i k * u i k) = 1 := by simpa [pow_two] using hu i
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_one, hdiag, hA, hB]
    all_goals first
      | exact hC
      | exact rfl
      | simpa only [hflip 1 0, mul_comm B A] using hC
      | exact hflip 2 0
      | exact hflip 2 1

end
end Tridisk.RealGraded

import Tridisk.RealGraded.HilbertGradedNorm
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The symmetric and comparable Gram hypotheses survive finite Hilbert charts. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm

noncomputable section

variable {E a : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype a] [DecidableEq a]

def hilbertRealGram (u v : Fin 3 → E) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (@inner ℂ E _ (u i) (v j)).re

def realCoordinateGram {n : ℕ} (U V : Fin 3 → Fin n → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ∑ k, U i k * V j k

private theorem norm_sq_hilbertRealGram (u : Fin 3 → E) (i : Fin 3) :
    hilbertRealGram u u i i = ‖u i‖ ^ 2 := (@norm_sq_eq_re_inner ℂ E _ _ _ (u i)).symm

private theorem coordinateGrams_of_joint {n : ℕ} (u v : Fin 3 → E)
    (U V : Fin 3 → Fin n → ℝ)
    (h : ∀ i j : Fin 3 ⊕ Fin 3,
        (∑ k, Sum.elim U V i k * Sum.elim U V j k) =
        (@inner ℂ E _ (Sum.elim u v i) (Sum.elim u v j)).re) :
    realCoordinateGram U U = hilbertRealGram u u ∧
    realCoordinateGram V V = hilbertRealGram v v ∧
    realCoordinateGram V U = hilbertRealGram v u := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; exact h (.inl i) (.inl j)
  · ext i j; exact h (.inr i) (.inr j)
  · ext i j; exact h (.inr i) (.inl j)

private theorem coordinates_eq_of_grams {n : ℕ} {U V : Fin 3 → Fin n → ℝ}
    (h₁ : realCoordinateGram U U = realCoordinateGram V V)
    (h₂ : realCoordinateGram U U = realCoordinateGram V U) : U = V := by
  funext i k
  have hu := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i i) h₁
  have hv := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i i) h₂
  change (∑ j, U i j * U i j) = ∑ j, V i j * V i j at hu
  change (∑ j, U i j * U i j) = ∑ j, V i j * U i j at hv
  have he : ∑ j, (U i j - V i j)^2 = 0 := by
    calc
      _ = ∑ j, (U i j * U i j + V i j * V i j - 2 * (V i j * U i j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ((∑ j, U i j * U i j) + ∑ j, V i j * V i j) - 2 * ∑ j, V i j * U i j := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [← hu, ← hv]; ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => sq_nonneg (U i j - V i j))).mp he k (by simp)
  exact sub_eq_zero.mp (pow_eq_zero hz)

/-- The symmetric real graded bound on all finite middle dimensions implies
the same bound on an arbitrary real Hilbert form. -/
theorem exists_symmetricHilbertGradedOperator (F : HilbertRealForm E)
    (p : a → a → Polynomial 3) (u : Fin 3 → E) (hu : ∀ i, u i ∈ F.realSpace)
    (hsub : ∀ i, ‖u i‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hfinite : ∀ (n : ℕ) (U : Fin 3 → Fin n → ℝ),
      (∀ i, ∑ k, U i k ^ 2 ≤ 1) →
        ‖gradedEval p (fun i k => (U i k : ℂ)) (fun i k => (U i k : ℂ))‖ ≤ B) :
    ∃ A : HilbertMatrixGrade a E →L[ℂ] HilbertMatrixGrade a E,
      (∀ x, hilbertMatrixCoord (A x) = hilbertGradedEval p u u (hilbertMatrixCoord x)) ∧ ‖A‖ ≤ B := by
  apply exists_hilbertGradedOperator F p u u hu hu hB
  intro n U V h
  obtain ⟨hU, hV, hVU⟩ := coordinateGrams_of_joint u u U V h
  have hEq := coordinates_eq_of_grams (hU.trans hV.symm) (hU.trans hVU.symm)
  subst V
  apply hfinite
  intro i
  have hi := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i i) hU
  change (∑ k, U i k * U i k) = hilbertRealGram u u i i at hi
  rw [norm_sq_hilbertRealGram] at hi
  calc
    _ = ‖u i‖ ^ 2 := by simpa only [pow_two] using hi
    _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hsub i) 2
    _ = _ := one_pow _

/-- The comparable Gram theorem on finite middle dimensions extends to every
real Hilbert form without changing its diagonal and mixed-Gram conditions. -/
theorem exists_comparableHilbertGradedOperator (F : HilbertRealForm E)
    (p : a → a → Polynomial 3) (u v : Fin 3 → E)
    (hu : ∀ i, u i ∈ F.realSpace) (hv : ∀ i, v i ∈ F.realSpace)
    (hu₁ : ∀ i, ‖u i‖ ≤ 1) (hv₁ : ∀ i, ‖v i‖ ≤ 1)
    (hmixed : ∀ i j, hilbertRealGram v u i j = hilbertRealGram v u j i)
    (hcomp : (hilbertRealGram u u - hilbertRealGram v v).PosSemidef ∨
      (hilbertRealGram v v - hilbertRealGram u u).PosSemidef)
    {B : ℝ} (hB : 0 ≤ B)
    (hfinite : ∀ (n : ℕ) (U V : Fin 3 → Fin n → ℝ),
      (∀ i, realCoordinateGram U U i i ≤ 1) → (∀ i, realCoordinateGram V V i i ≤ 1) →
      (∀ i j, realCoordinateGram V U i j = realCoordinateGram V U j i) →
      ((realCoordinateGram U U - realCoordinateGram V V).PosSemidef ∨
        (realCoordinateGram V V - realCoordinateGram U U).PosSemidef) →
      ‖gradedEval p (fun i k => (U i k : ℂ)) (fun i k => (V i k : ℂ))‖ ≤ B) :
    ∃ A : HilbertMatrixGrade a E →L[ℂ] HilbertMatrixGrade a E,
      (∀ x, hilbertMatrixCoord (A x) = hilbertGradedEval p u v (hilbertMatrixCoord x)) ∧ ‖A‖ ≤ B := by
  apply exists_hilbertGradedOperator F p u v hu hv hB
  intro n U V h
  obtain ⟨hU, hV, hVU⟩ := coordinateGrams_of_joint u v U V h
  apply hfinite n U V
  · intro i; rw [hU, norm_sq_hilbertRealGram]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hu₁ i) 2
  · intro i; rw [hV, norm_sq_hilbertRealGram]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hv₁ i) 2
  · simpa only [hVU] using hmixed
  · simpa only [hU, hV] using hcomp

end

end Tridisk.RealGraded

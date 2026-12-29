import Tridisk.RealGraded.HilbertWordTransfer

/-! Finite charts carry the complete graded bound to arbitrary middle Hilbert spaces. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm

noncomputable section

variable {E a : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype a]

/-- The matrix-level polynomial action, using the same ordered monomials as
the scalar and finite matrix actions. The words agree with commuting substitution. -/
def hilbertGradedEval (p : a → a → Polynomial 3) (u v : Fin 3 → E) :
    (a → HilbertGrade E) →ₗ[ℂ] (a → HilbertGrade E) where
  toFun x i := ∑ j, ∑ d ∈ (p i j).support, (p i j).coeff d •
    hilbertGradeWord u v (monomialLetters d) (x j)
  map_add' x y := by
    funext i
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' c x := by
    funext i
    simp [Finset.smul_sum, smul_smul, mul_comm c]

def hilbertMatrixCoord : HilbertMatrixGrade a E ≃ₗ[ℂ] (a → HilbertGrade E) :=
  (WithLp.linearEquiv 2 ℂ _).trans (LinearEquiv.piCongrRight fun _ => hilbertGradeCoord)

theorem hilbertMatrixCoord_apply (x : HilbertMatrixGrade a E) (i : a) :
    hilbertMatrixCoord x i = hilbertGradeCoord (x i) := rfl

theorem hilbertGradedEval_lift {n : ℕ} {b : Fin n → E} (hb : Orthonormal ℂ b)
    (p : a → a → Polynomial 3) (u v : Fin 3 → Fin n → ℝ)
    (x : a × Grade (Fin n) → ℂ) (i : a) :
    hilbertGradedEval p (fun i => middleCoordinates b (fun k => u i k))
      (fun i => middleCoordinates b (fun k => v i k))
      (fun j => liftRealGrade b (fun g => x (j,g))) i =
      liftRealGrade b (fun g => (gradedEval p (fun i k => (u i k : ℂ))
        (fun i k => (v i k : ℂ)) *ᵥ x) (i,g)) := by
  have hsplit :
      (fun g => (gradedEval p (fun i k => (u i k : ℂ))
        (fun i k => (v i k : ℂ)) *ᵥ x) (i,g)) =
      ∑ j, ∑ d ∈ (p i j).support, (p i j).coeff d •
        (wordBlock (fun i k => (u i k : ℂ)) (fun i k => (v i k : ℂ)) (monomialLetters d) *ᵥ
          fun g => x (j,g)) := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, gradedEval, MvPolynomial.sum_def, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro h _
    ring
  rw [hsplit]
  simp only [hilbertGradedEval, LinearMap.coe_mk, AddHom.coe_mk, hilbertGradeWord_lift hb,
    map_smul, map_sum]

end

end Tridisk.RealGraded

import Tridisk.RealGraded.RealHilbertChart
import Tridisk.RealGraded.MatrixCompression
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! A finite orthonormal chart intertwines the real graded word actions. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm ComplexConjugate

noncomputable section

variable {E a : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev HilbertGrade (E : Type*) := ℂ × E × ℂ

abbrev HilbertGradeL2 (E : Type*) := WithLp 2 (ℂ × WithLp 2 (E × ℂ))
abbrev HilbertMatrixGrade (a E : Type*) := PiLp 2 fun _ : a => HilbertGradeL2 E

def hilbertGradeCoord : HilbertGradeL2 E ≃ₗ[ℂ] HilbertGrade E :=
  (WithLp.linearEquiv 2 ℂ _).trans
    ((LinearEquiv.refl ℂ ℂ).prodCongr (WithLp.linearEquiv 2 ℂ _))

theorem hilbertGrade_norm_sq (x : HilbertGradeL2 E) :
    ‖x‖ ^ 2 = ‖(hilbertGradeCoord x).1‖ ^ 2 +
      (‖(hilbertGradeCoord x).2.1‖ ^ 2 + ‖(hilbertGradeCoord x).2.2‖ ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  rfl

def hilbertGradeBlock (u v : Fin 3 → E) (i : Fin 3) :
    HilbertGrade E →ₗ[ℂ] HilbertGrade E where
  toFun x := (0, x.1 • u i, @inner ℂ E _ (v i) x.2.1)
  map_add' x y := by simp [add_smul, inner_add_right]
  map_smul' c x := by simp [smul_smul, inner_smul_right, smul_eq_mul]

def hilbertGradeWord (u v : Fin 3 → E) (l : List (Fin 3)) :
    HilbertGrade E →ₗ[ℂ] HilbertGrade E :=
  (l.map (hilbertGradeBlock u v)).prod

theorem hilbertGradeBlock_commute (u v : Fin 3 → E)
    (h : ∀ i j, @inner ℂ E _ (v i) (u j) = @inner ℂ E _ (v j) (u i)) (i j : Fin 3) :
    Commute (hilbertGradeBlock u v i) (hilbertGradeBlock u v j) := by
  apply LinearMap.ext
  intro x
  simp [hilbertGradeBlock, Module.End.mul_apply, inner_smul_right, h i j]

theorem hilbertGradeWord_long (u v : Fin 3 → E) (l : List (Fin 3)) (hl : 3 ≤ l.length) :
    hilbertGradeWord u v l = 0 := by
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · apply LinearMap.ext
    intro x
    simp [hilbertGradeWord, hilbertGradeBlock, Module.End.mul_apply]

def middleCoordinates {n : ℕ} (b : Fin n → E) (x : Fin n → ℂ) : E :=
  ∑ k, x k • b k

theorem middleCoordinates_norm_sq {n : ℕ} {b : Fin n → E} (hb : Orthonormal ℂ b)
    (x : Fin n → ℂ) : ‖middleCoordinates b x‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, middleCoordinates, hb.inner_sum]
  change (∑ k, conj (x k) * x k).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem middleCoordinates_inner {n : ℕ} {b : Fin n → E} (hb : Orthonormal ℂ b)
    (v : Fin n → ℝ) (x : Fin n → ℂ) :
    @inner ℂ E _ (middleCoordinates b (fun j => (v j : ℂ))) (middleCoordinates b x) =
      ∑ j, (v j : ℂ) * x j := by
  rw [middleCoordinates, middleCoordinates, hb.inner_sum]
  simp

def liftRealGrade {n : ℕ} (b : Fin n → E) : (Grade (Fin n) → ℂ) →ₗ[ℂ] HilbertGrade E where
  toFun x := (x bottom, middleCoordinates b (fun k => x (middle k)), x top)
  map_add' x y := by simp [middleCoordinates, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [middleCoordinates, Finset.smul_sum, smul_smul, smul_eq_mul]

theorem liftRealGrade_norm_sq {n : ℕ} {b : Fin n → E} (hb : Orthonormal ℂ b)
    (x : Grade (Fin n) → ℂ) :
    ‖(hilbertGradeCoord.symm (liftRealGrade b x) : HilbertGradeL2 E)‖ ^ 2 =
      ∑ i : Grade (Fin n), ‖x i‖ ^ 2 := by
  rw [hilbertGrade_norm_sq, LinearEquiv.apply_symm_apply]
  simp [liftRealGrade, middleCoordinates_norm_sq hb, Fintype.sum_sum_type, add_assoc]

theorem hilbertGradeBlock_lift {n : ℕ} {b : Fin n → E} (hb : Orthonormal ℂ b)
    (u v : Fin 3 → Fin n → ℝ) (i : Fin 3) (x : Grade (Fin n) → ℂ) :
    hilbertGradeBlock (fun i => middleCoordinates b (fun k => u i k))
      (fun i => middleCoordinates b (fun k => v i k)) i (liftRealGrade b x) =
      liftRealGrade b (gradedBlock (fun i k => (u i k : ℂ)) (fun i k => (v i k : ℂ)) i *ᵥ x) := by
  have hmid (k : Fin n) :
      (gradedBlock (fun i k => (u i k : ℂ)) (fun i k => (v i k : ℂ)) i *ᵥ x) (middle k) =
        (u i k : ℂ) * x bottom := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, gradedBlock]
  have htop :
      (gradedBlock (fun i k => (u i k : ℂ)) (fun i k => (v i k : ℂ)) i *ᵥ x) top =
        ∑ k, (v i k : ℂ) * x (middle k) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, gradedBlock]
  have hbot :
      (gradedBlock (fun i k => (u i k : ℂ)) (fun i k => (v i k : ℂ)) i *ᵥ x) bottom = 0 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, gradedBlock]
  simp only [hilbertGradeBlock, liftRealGrade, LinearMap.coe_mk, AddHom.coe_mk, hbot, hmid, htop,
    middleCoordinates_inner hb]
  congr 1
  simp only [middleCoordinates, Finset.smul_sum, smul_smul, mul_comm (x bottom)]

theorem hilbertGradeWord_lift {n : ℕ} {b : Fin n → E} (hb : Orthonormal ℂ b)
    (u v : Fin 3 → Fin n → ℝ) (l : List (Fin 3)) (x : Grade (Fin n) → ℂ) :
    hilbertGradeWord (fun i => middleCoordinates b (fun k => u i k))
      (fun i => middleCoordinates b (fun k => v i k)) l (liftRealGrade b x) =
      liftRealGrade b (wordBlock (fun i k => (u i k : ℂ)) (fun i k => (v i k : ℂ)) l *ᵥ x) := by
  induction l generalizing x with
  | nil => simp [hilbertGradeWord, wordBlock]
  | cons j l ih =>
    simp only [hilbertGradeWord, wordBlock, List.map_cons, List.prod_cons,
      Module.End.mul_apply, ← Matrix.mulVec_mulVec]
    rw [show ((l.map (hilbertGradeBlock (fun i => middleCoordinates b (fun k => u i k))
      (fun i => middleCoordinates b (fun k => v i k)))).prod) (liftRealGrade b x) =
      liftRealGrade b ((l.map (gradedBlock (fun i k => (u i k : ℂ))
        (fun i k => (v i k : ℂ)))).prod *ᵥ x) from ih x]
    apply hilbertGradeBlock_lift hb

end

end Tridisk.RealGraded

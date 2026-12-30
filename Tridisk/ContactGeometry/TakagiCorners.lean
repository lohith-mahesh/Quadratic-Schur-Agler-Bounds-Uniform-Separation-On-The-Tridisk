import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic

/-! Euclidean quadratic corners at a Takagi vector and at its perturbations. -/

namespace Tridisk.ContactGeometry

open Matrix Complex
open scoped Matrix Matrix.L2OpNorm ComplexConjugate InnerProductSpace

variable {d : ℕ}

noncomputable def matrixQuadratic (A : Matrix (Fin d) (Fin d) ℂ)
    (x : EuclideanSpace ℂ (Fin d)) : ℂ :=
  (x : Fin d → ℂ) ⬝ᵥ A *ᵥ (x : Fin d → ℂ)

def pointwiseConj {ι : Type*} (x : ι → ℂ) : ι → ℂ := fun i => conj (x i)

theorem norm_star_euclid (x : EuclideanSpace ℂ (Fin d)) :
    ‖(WithLp.equiv 2 (Fin d → ℂ)).symm (pointwiseConj x)‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [PiLp.norm_sq_eq_of_L2,pointwiseConj]

theorem matrixQuadratic_norm_le (A : Matrix (Fin d) (Fin d) ℂ) (x : EuclideanSpace ℂ (Fin d)) :
    ‖matrixQuadratic A x‖ ≤ ‖A‖*‖x‖^2 := by
  let y := (WithLp.equiv 2 (Fin d → ℂ)).symm (pointwiseConj x)
  let z := (WithLp.equiv 2 (Fin d → ℂ)).symm (A *ᵥ (x : Fin d → ℂ))
  have he : matrixQuadratic A x = ⟪y,z⟫_ℂ := by
    simp [matrixQuadratic, dotProduct, PiLp.inner_apply, RCLike.inner_apply',y,z,pointwiseConj,mul_comm]
  have hym : ‖y‖=‖x‖ := norm_star_euclid x
  have hz : ‖z‖≤‖A‖*‖x‖ := Matrix.l2_opNorm_mulVec A x
  rw [he]
  calc
    _ ≤ ‖y‖*‖z‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(‖A‖*‖x‖) := by rw [hym]; exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = _ := by ring

theorem matrixQuadratic_smul (A : Matrix (Fin d) (Fin d) ℂ) (x : EuclideanSpace ℂ (Fin d))
    (a : ℂ) : matrixQuadratic A (a • x) = a^2*matrixQuadratic A x := by
  change (a • (x : Fin d → ℂ)) ⬝ᵥ A *ᵥ (a • (x : Fin d → ℂ)) = _
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp [matrixQuadratic,smul_eq_mul,pow_two,mul_assoc]

theorem matrixQuadratic_takagi (A : Matrix (Fin d) (Fin d) ℂ) (x : EuclideanSpace ℂ (Fin d)) (r : ℝ)
    (h : (A *ᵥ (x : Fin d → ℂ)) = (r : ℂ) • pointwiseConj x) :
    matrixQuadratic A x = ((r*‖x‖^2:ℝ) : ℂ) := by
  rw [matrixQuadratic,h,dotProduct_smul,smul_eq_mul]
  have H : (x : Fin d → ℂ) ⬝ᵥ pointwiseConj x = (‖x‖^2 : ℝ) := by
    simp [pointwiseConj,dotProduct,Complex.mul_conj,Complex.normSq_eq_norm_sq,PiLp.norm_sq_eq_of_L2]
  rw [H,Complex.ofReal_mul]

/-- Perturbing a Takagi vector costs at most twice the squared norm of the
increment, measured against the new squared norm. -/
theorem matrixQuadratic_takagi_perturb_le (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsSymm)
    (x v : EuclideanSpace ℂ (Fin d))
    (h : (A *ᵥ (x : Fin d → ℂ)) = (‖A‖ : ℂ) • pointwiseConj x) :
    ‖A‖*(‖x+v‖^2-2*‖v‖^2) ≤ ‖matrixQuadratic A (x+v)‖ := by
  let r := ‖A‖
  have hr : (A *ᵥ (x : Fin d → ℂ)) = (r : ℂ) • pointwiseConj x := h
  have he : matrixQuadratic A (x+v) =
      matrixQuadratic A x + (2 : ℂ)*(r : ℂ)*⟪x,v⟫_ℂ + matrixQuadratic A v := by
    have hsym :
        (x : Fin d → ℂ) ⬝ᵥ A *ᵥ (v : Fin d → ℂ) =
          (v : Fin d → ℂ) ⬝ᵥ A *ᵥ (x : Fin d → ℂ) := by
      rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hA.eq,dotProduct_comm]
    have h₂ : (v : Fin d → ℂ) ⬝ᵥ A *ᵥ (x : Fin d → ℂ) = (r : ℂ)*⟪x,v⟫_ℂ := by
      rw [hr,dotProduct_smul,smul_eq_mul]
      simp [dotProduct,pointwiseConj,PiLp.inner_apply,RCLike.inner_apply',mul_comm]

    change (x + v : Fin d → ℂ) ⬝ᵥ A *ᵥ (x + v) = _
    rw [Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,hsym,h₂]
    unfold matrixQuadratic
    ring
  have hlo : -(r*‖v‖^2) ≤ (matrixQuadratic A v).re := by
    have hv := Complex.abs_re_le_norm (matrixQuadratic A v)
    exact (neg_le_neg (hv.trans (matrixQuadratic_norm_le A v))).trans (neg_abs_le _)
  have hh := Complex.re_le_norm (matrixQuadratic A (x+v))
  have hRe : (matrixQuadratic A (x+v)).re =
      r*‖x‖^2+2*r*(⟪x,v⟫_ℂ).re+(matrixQuadratic A v).re := by
    rw [he,matrixQuadratic_takagi A x r hr]
    simp only [Complex.add_re,Complex.ofReal_re]
    have hr₂ : ((2 : ℂ)*(r : ℂ)).re=2*r := by norm_num [Complex.mul_re]
    have hi₂ : ((2 : ℂ)*(r : ℂ)).im=0 := by norm_num [Complex.mul_im]
    rw [Complex.mul_re,hr₂,hi₂,zero_mul,sub_zero]
  rw [hRe] at hh
  rw [norm_add_sq (𝕜 := ℂ)]
  change r*(‖x‖^2+2*(⟪x,v⟫_ℂ).re+‖v‖^2-2*‖v‖^2) ≤ _
  linarith only [hlo,hh]

end Tridisk.ContactGeometry

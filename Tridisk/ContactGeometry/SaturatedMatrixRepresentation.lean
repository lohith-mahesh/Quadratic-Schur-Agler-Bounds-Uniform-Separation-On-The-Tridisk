import Tridisk.ContactGeometry.SaturatedCap
import Tridisk.ContactGeometry.SaturatedRealForm

/-! Removing the real weight factors yields the bounded centered quadratic
matrix on a saturated linear face. -/

namespace Tridisk.ContactGeometry

open Matrix MvPolynomial Complex
open scoped Matrix Matrix.L2OpNorm ComplexConjugate

private theorem eval_quadratic_eq_matrixQuadratic (A : Matrix (Fin 3) (Fin 3) ℂ)
    (z : Fin 3 → ℂ) : eval z (quadraticPolynomial A) = matrixQuadratic A z := by
  simp only [eval_quadraticPolynomial,matrixQuadratic,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Exact centered representation with the strict matrix cap. The equality
holds at all complex inputs, not only at torus inputs. -/
theorem saturated_matrix_representation (w : Fin 3 → ℝ) (hw : ∀ i,0<w i)
    (hW : ∑ i,w i=1) (B : Matrix (Fin 3) (Fin 3) ℂ) (hB : B.IsSymm)
    (h : polydiskNorm (linearComponent (fun i => (w i : ℂ)) + quadraticPolynomial B) ≤ 1) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ, ‖A‖ < 19/20 ∧
      ∀ z : Fin 3 → ℂ,
        eval z (quadraticPolynomial B)=matrixQuadratic A (weightedCenter w z) := by
  let e (i : Fin 3) := (Real.sqrt (w i) : ℂ)
  let A : Matrix (Fin 3) (Fin 3) ℂ := fun i j => B i j/(e i*e j)
  have he0 (i : Fin 3) : e i ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw i)).ne'
  have he2 (i : Fin 3) : e i ^ 2 = (w i : ℂ) := by
    dsimp [e]
    exact_mod_cast Real.sq_sqrt (hw i).le
  have hBA : B *ᵥ (1 : Fin 3 → ℂ) = 0 := saturated_row_zero w hW B hB h
  have hAs : A.IsSymm := by
    refine Matrix.IsSymm.ext (fun i j => ?_)
    simp [A,hB.apply i j,mul_comm (e i) (e j)]
  have hAcomp (i j : Fin 3) : A i j*(e i*e j)=B i j :=
    div_mul_cancel₀ _ (mul_ne_zero (he0 i) (he0 j))
  have hAe : A *ᵥ e=0 := by
    funext i
    have hrow : ∑ j,B i j=0 := by
      have H := congrFun hBA i
      simpa [Matrix.mulVec,dotProduct] using H
    have hE (j : Fin 3) : A i j*e j=(e i)⁻¹*B i j := by
      apply mul_right_cancel₀ (he0 i)
      rw [show A i j*e j*e i=A i j*(e i*e j) by ring,hAcomp]
      rw [show (e i)⁻¹*B i j*e i=B i j*((e i)⁻¹*e i) by ring,
        inv_mul_cancel₀ (he0 i),mul_one]
    simp [Matrix.mulVec,dotProduct,hE,← Finset.mul_sum,hrow]
  have hpull (z : Fin 3 → ℂ) :
      matrixQuadratic A (fun i => e i*z i)=eval z (quadraticPolynomial B) := by
    simp only [matrixQuadratic,Matrix.mulVec,dotProduct,Finset.mul_sum,eval_quadraticPolynomial]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [show e i*z i*(A i j*(e j*z j))=A i j*(e i*e j)*(z i*z j) by ring,hAcomp]
  have hq (z : Fin 3 → ℂ) : eval z (quadraticPolynomial B)=matrixQuadratic A (weightedCenter w z) := by
    let m := weightedMean w z
    have hZ := eval_null_ones_affine B hB hBA m 1 (fun i => z i-m)
    simp only [one_mul,one_pow] at hZ
    rw [show (fun i => m+(z i-m)) = z from funext (fun i => by ring)] at hZ
    rw [hZ,← hpull]
    rfl
  have hreal (v : Fin 3 → ℝ) :
      ‖matrixQuadratic A (fun i => (v i : ℂ))‖ ≤ (∑ i,(v i)^2)/2 := by
    let u (i : Fin 3) := v i / Real.sqrt (w i)
    have hu (i : Fin 3) : e i*(u i : ℂ)=(v i : ℂ) := by
      push_cast [u]
      exact mul_div_cancel₀ _ (he0 i)
    have hE : (fun i => (v i : ℂ) : EuclideanSpace ℂ (Fin 3)) =
        fun i => e i*(u i : ℂ) := by ext i; exact (hu i).symm
    rw [hE,hpull]
    apply (saturated_weighted_real_form w (fun i => (hw i).le) hW B hB h u).trans
    have hW2 (i : Fin 3) : w i*(u i)^2 = (v i)^2 := by
      have H := congrArg (fun x : ℂ => x^2) (hu i)
      change (e i * (u i : ℂ))^2 = (v i : ℂ)^2 at H
      rw [mul_pow,he2] at H
      exact_mod_cast H
    let m := ∑ i,w i*u i
    have hsum (i : Fin 3) :
        w i*(u i-m)^2 = w i*(u i)^2-2*m*(w i*u i)+w i*m^2 := by ring
    change (∑ i,w i*(u i-m)^2)/2 ≤ (∑ i,(v i)^2)/2
    simp only [hsum,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
      hW,one_mul,hW2]
    change ((∑ i,(v i)^2)-2*m*m+m^2)/2 ≤ _
    nlinarith [sq_nonneg m]
  have hscalar (z : Torus 3) : ‖weightedMean w z.val‖ +
      ‖matrixQuadratic A (weightedCenter w z.val)‖≤1 := by
    have hL : eval z.val (linearComponent (fun i => (w i : ℂ)))=weightedMean w z.val := by
      simp [eval_linearComponent,weightedMean,smul_eq_mul]
    rw [← hL,← hq]
    exact noConstant_pointwise _ _ h z
  exact ⟨A,saturated_centered_matrix_cap w hw hW A hAs hAe hreal hscalar,hq⟩

end Tridisk.ContactGeometry

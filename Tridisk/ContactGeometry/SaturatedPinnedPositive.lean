import Tridisk.ContactGeometry.SaturatedMatrixRepresentation
import Tridisk.ContactGeometry.SaturatedOperatorCorner
import Tridisk.ContactGeometry.PinnedCoordinateExtension
import Tridisk.Homogeneous.TorusPolynomialIdentity

/-! Transfer the saturated operator estimate to a pinned Gram at positive weights. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Matrix Complex Tridisk.FiniteMoments
open scoped ENNReal ComplexOrder ComplexConjugate InnerProductSpace Matrix.L2OpNorm

private noncomputable def shiftLinear {d N : ℕ} {G : Gram d N}
    (hG : IsPinnedGram G) (hN : 1≤N) (l : Fin d → ℂ) : Operator (GramHilbert hG.posSemidef) :=
  ∑ i, l i • extendedShift hG i hN

private theorem moment_linearComponent_eval {d N : ℕ} {G : Gram d N}
    (hG : IsPinnedGram G) (hN : 1≤N) (l : Fin d → ℂ) :
    polynomialMomentLinear hG.posSemidef (linearComponent l) =
      shiftLinear hG hN l (pinnedUnit hG) := by
  have hp : linearComponent l = ∑ i, l i • X i := by
    simp [linearComponent,Algebra.smul_def,MvPolynomial.algebraMap_eq]
  rw [hp,map_sum]
  simp only [shiftLinear,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    pinnedMoment_X hG _ hN,extendedShift_unit hG _ hN]

private theorem moment_linearProduct_eval {d N : ℕ} {G : Gram d N}
    (hG : IsPinnedGram G) (hN : 2≤N) (l m : Fin d → ℂ) :
    polynomialMomentLinear hG.posSemidef (linearComponent l * linearComponent m) =
      shiftLinear hG (by omega) l (shiftLinear hG (by omega) m (pinnedUnit hG)) := by
  have hp : linearComponent l * linearComponent m =
      ∑ i, ∑ j, (l i*m j) • (X i * X j) := by
    rw [linearComponent,linearComponent,Finset.sum_mul]
    simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,Finset.mul_sum,map_mul]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [hp,map_sum]
  simp only [map_sum,map_smul,pinnedMoment_coordinateProduct hG hN,
    shiftLinear,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Finset.smul_sum,smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [mul_comm (l i) (m j)]))

private noncomputable def centerCoeff (w : Fin 3 → ℝ) (i : Fin 3) (j : Fin 3) : ℂ :=
  (Real.sqrt (w i) : ℂ)*((if j=i then 1 else 0)-(w j : ℂ))

private theorem centerCoeff_eval (w : Fin 3 → ℝ) (i : Fin 3) (z : Fin 3 → ℂ) :
    eval z (linearComponent (centerCoeff w i))=weightedCenter w z i := by
  rw [eval_linearComponent]
  simp only [centerCoeff,weightedCenter,weightedMean,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_sub,
    sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq'] <;> simp

private noncomputable def centerShift {N : ℕ} {G : Gram 3 N}
    (hG : IsPinnedGram G) (hN : 1≤N) (w : Fin 3 → ℝ) (i : Fin 3) :
    Operator (GramHilbert hG.posSemidef) := shiftLinear hG hN (centerCoeff w i)

private theorem centerShift_id {N : ℕ} {G : Gram 3 N}
    (hG : IsPinnedGram G) (hN : 1≤N) (w : Fin 3 → ℝ) (i : Fin 3) :
    centerShift hG hN w i =
      (Real.sqrt (w i) : ℂ) •
        (extendedShift hG i hN-shiftLinear hG hN (fun i => (w i : ℂ))) := by
  simp only [centerShift,shiftLinear,centerCoeff,MulAction.mul_smul,← Finset.smul_sum,sub_smul,
    Finset.sum_sub_distrib,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq'] <;> simp

theorem eval_scalar_smul {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (p : Polynomial d) :
    eval z (a • p)=a*eval z p := by
  simp [Algebra.smul_def,MvPolynomial.algebraMap_eq]

theorem pinned_saturated_positive_moment_le {N : ℕ} {G : Gram 3 N} (hG : IsPinnedGram G)
    (hN : 2≤N) (w : Fin 3 → ℝ) (hw : ∀ i,0<w i) (hW : ∑ i,w i=1)
    (B : Matrix (Fin 3) (Fin 3) ℂ) (hB : B.IsSymm)
    (h : polydiskNorm (linearComponent (fun i => (w i : ℂ)) + quadraticPolynomial B) ≤ 1) :
    ‖pinnedMomentVector hG
        (linearComponent (fun i => (w i : ℂ)) + quadraticPolynomial B)‖ ≤ 461/380 := by
  obtain ⟨A,hA,hEq⟩ := saturated_matrix_representation w hw hW B hB h
  let q := quadraticPolynomial B
  let R (i : Fin 3) := linearComponent (centerCoeff w i)
  have hq : q = ∑ i, ∑ j, (A i j) • (R i * R j) := by
    apply polynomial_eq_of_torus_eval_eq
    intro z
    rw [hEq]
    simp only [map_sum,eval_scalar_smul,map_mul,R,centerCoeff_eval,matrixQuadratic,Matrix.mulVec,dotProduct,
      Finset.mul_sum,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  let E := GramHilbert hG.posSemidef
  let x : E := pinnedUnit hG
  let S := shiftLinear hG (by omega) (fun i => (w i : ℂ))
  let T (i : Fin 3) : Operator E := extendedShift hG i (by omega)
  let V (i : Fin 3) := centerShift hG (by omega) w i
  have hx : ‖x‖=1 := pinnedUnit_norm _
  have hS : S=weightedOperatorSum w T := rfl
  have hV (i : Fin 3) : V i=centeredOperator w T i := centerShift_id _ _ _ _
  change ‖polynomialMomentLinear hG.posSemidef (linearComponent (fun i => (w i : ℂ))+q)‖≤_
  rw [map_add,moment_linearComponent_eval hG (show 1≤N by omega),hq,map_sum]
  simp only [map_sum,map_smul,R,moment_linearProduct_eval hG hN]
  change ‖S x + ∑ i, ∑ j, (A i j) • V i (V j x)‖≤_
  let P := weightedOperatorSum w T + ∑ i, ∑ j, (A i j) •
    (centeredOperator w T i * centeredOperator w T j)
  have he : P x = S x + ∑ i, ∑ j, (A i j) • V i (V j x) := by
    simp only [P,hS,hV,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply]
    rfl
  rw [← he]
  have hP : ‖P‖≤461/380 := saturated_ordered_quadratic_operator_le w (fun i => (hw i).le)
    hW A hA.le T (fun i => extendedShift_norm_le hG i (by omega))
  exact (P.le_opNorm x).trans (by simpa only [hx,mul_one] using hP)

end Tridisk.ContactGeometry

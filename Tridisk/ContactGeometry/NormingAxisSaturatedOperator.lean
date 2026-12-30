import Tridisk.ContactGeometry.SaturatedVariance
import Tridisk.Foundations.QuadraticPolynomial
import Tridisk.Foundations.UnitCorners
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A saturated weighted linear factor times the free coordinate, plus
a centered quadratic of controlled matrix norm, has the desired full
operator bound. The finite-dimensional estimate is applied on the span
of the finitely many incoming and outgoing corner vectors. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Matrix
open scoped ENNReal InnerProduct InnerProductSpace Matrix.L2OpNorm ComplexConjugate

noncomputable def transverseCoordinates (i : Fin 3) : Polynomial 3 :=
  Fin.cases 1 (fun j : Fin 2 => X j.succ) i

noncomputable def axisSaturatedLinear (w : Fin 3 → ℝ) : Polynomial 3 :=
  ∑ i, C (w i : ℂ) * transverseCoordinates i

noncomputable def axisSaturatedDeviation (w : Fin 3 → ℝ) (i : Fin 3) : Polynomial 3 :=
  C (Real.sqrt (w i) : ℂ) * (transverseCoordinates i-axisSaturatedLinear w)

noncomputable def axisSaturatedQuadratic (w : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Polynomial 3 :=
  ∑ i, ∑ j, C (A i j) * axisSaturatedDeviation w i * axisSaturatedDeviation w j

private theorem weightedCenter_quadratic_corner_le_hilbert
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : ∑ i, w i = 1) (U V : Fin 3 → E) (hU : ∀ i, ‖U i‖ ≤ 1) (hV : ∀ i, ‖V i‖ ≤ 1) :
    ‖∑ i, ∑ j, A i j * ⟪weightedCenter w V i, weightedCenter w U j⟫_ℂ‖ ≤
      ‖A‖ * (1-(‖weightedMean w U‖^2+‖weightedMean w V‖^2)/2) := by
  let W : Fin 3 ⊕ Fin 3 → E := Sum.elim U V
  let H := Submodule.span ℂ (Set.range W)
  letI : FiniteDimensional ℂ H := FiniteDimensional.span_of_finite ℂ (Set.finite_range W)
  let U' (i : Fin 3) : H := ⟨U i, Submodule.subset_span ⟨Sum.inl i,rfl⟩⟩
  let V' (i : Fin 3) : H := ⟨V i, Submodule.subset_span ⟨Sum.inr i,rfl⟩⟩
  have hmU : (weightedMean (E := H) w U' : E) = weightedMean w U := by
    simp only [weightedMean, Submodule.coe_sum, Submodule.coe_smul]
    rfl
  have hmV : (weightedMean (E := H) w V' : E) = weightedMean w V := by
    simp only [weightedMean, Submodule.coe_sum, Submodule.coe_smul]
    rfl
  have hcU (i : Fin 3) : (weightedCenter (E := H) w U' i : E) = weightedCenter w U i := by
    simp only [weightedCenter, Submodule.coe_smul, Submodule.coe_sub, hmU]
    rfl
  have hcV (i : Fin 3) : (weightedCenter (E := H) w V' i : E) = weightedCenter w V i := by
    simp only [weightedCenter, Submodule.coe_smul, Submodule.coe_sub, hmV]
    rfl
  have hi (i j : Fin 3) : ⟪weightedCenter (E := H) w V' i, weightedCenter (E := H) w U' j⟫_ℂ =
      ⟪weightedCenter w V i, weightedCenter w U j⟫_ℂ := by
    rw [← hcV, ← hcU]
    rfl
  have hmUn : ‖weightedMean (E := H) w U'‖ = ‖weightedMean w U‖ := by
    change ‖(weightedMean (E := H) w U' : E)‖ = _
    rw [hmU]
  have hmVn : ‖weightedMean (E := H) w V'‖ = ‖weightedMean w V‖ := by
    change ‖(weightedMean (E := H) w V' : E)‖ = _
    rw [hmV]
  simpa only [hi, hmUn, hmVn] using
    weightedCenter_quadratic_corner_le A w hw hW U' V' hU hV

set_option maxHeartbeats 350000 in
theorem axisSaturated_schurAgler_le
    (A : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (hA : ‖A‖ ≤ 19/20) :
    schurAglerNorm (X 0 * axisSaturatedLinear w + axisSaturatedQuadratic w A) ≤
      ENNReal.ofReal (461/380) := by
  refine sSup_le ?_
  rintro _ ⟨E,g,hE,hEc,T,rfl⟩
  letI := g
  letI := hE
  letI := hEc
  apply ENNReal.ofReal_le_ofReal
  apply norm_le_of_unit_corners _ (by norm_num)
  intro x y hx hy
  let G (i : Fin 3) : Operator E := evaluationHom T (transverseCoordinates i)
  have hG (i : Fin 3) : ‖G i‖ ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [G,transverseCoordinates,Fin.cases_zero,map_one] using
        (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E))
    · simpa [G,transverseCoordinates] using T.contractive j.succ
  let S := evaluationHom T (axisSaturatedLinear w)
  let D (i : Fin 3) := evaluationHom T (axisSaturatedDeviation w i)
  have hS : S = ∑ i, (w i : ℂ) • G i := by
    simp only [S,axisSaturatedLinear,G,map_sum,map_mul,← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, Algebra.smul_def]
  have hD (i : Fin 3) : D i = (Real.sqrt (w i) : ℂ) • (G i-S) := by
    simp only [D,axisSaturatedDeviation,G,S,map_sub,map_mul,← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, Algebra.smul_def]
  let U (i : Fin 3) := G i x
  let V (i : Fin 3) := ContinuousLinearMap.adjoint (G i) y
  have hU (i : Fin 3) : ‖U i‖ ≤ 1 := ((G i).le_opNorm x).trans (by rw [hx,mul_one]; exact hG i)
  have hV (i : Fin 3) : ‖V i‖ ≤ 1 := ((ContinuousLinearMap.adjoint (G i)).le_opNorm y).trans (by
    rw [hy,mul_one,ContinuousLinearMap.adjoint.norm_map]; exact hG i)
  have hmeanU : weightedMean w U = S x := by
    rw [hS]
    simp only [weightedMean,U,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  have hmeanV : weightedMean w V = ContinuousLinearMap.adjoint S y := by
    rw [hS]
    simp only [weightedMean,V,map_sum,map_smulₛₗ,Complex.conj_ofReal,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  have hcentU (i : Fin 3) : weightedCenter w U i = D i x := by
    simp only [weightedCenter,hmeanU,U,hD,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]
  have hcentV (i : Fin 3) : weightedCenter w V i = ContinuousLinearMap.adjoint (D i) y := by
    simp only [weightedCenter,hmeanV,V,hD,map_sub,map_smulₛₗ,Complex.conj_ofReal,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]
  let L := ⟪y,(T.operator 0 * S) x⟫_ℂ
  let Q := ⟪y,(evaluate (axisSaturatedQuadratic w A) T) x⟫_ℂ
  have hQid : Q = ∑ i, ∑ j, A i j * ⟪weightedCenter w V i, weightedCenter w U j⟫_ℂ := by
    simp only [Q,axisSaturatedQuadratic,← evaluationHom_eq_evaluate,map_sum,map_mul,
      ← MvPolynomial.algebraMap_eq,AlgHom.commutes, ContinuousLinearMap.sum_apply,inner_sum,
      hcentU,hcentV,ContinuousLinearMap.adjoint_inner_left,D,ContinuousLinearMap.mul_apply]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_right]
  have hLx : ‖L‖ ≤ ‖S x‖ := by
    dsimp only [L]
    rw [ContinuousLinearMap.mul_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hy,one_mul]
    exact ((T.operator 0).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (T.contractive 0))
  have hComm : T.operator 0*S = S*T.operator 0 := by
    dsimp only [S]
    rw [← evaluationHom_X T 0,← map_mul,← map_mul,mul_comm (X 0 : Polynomial 3)]
  have hLy : ‖L‖ ≤ ‖ContinuousLinearMap.adjoint S y‖ := by
    dsimp only [L]
    rw [hComm,ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_left]
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (((T.operator 0).le_opNorm _).trans
      (by rw [hx,mul_one]; exact T.contractive 0))
  have hQ : ‖Q‖ ≤ (19/20)*(1-(‖S x‖^2+‖ContinuousLinearMap.adjoint S y‖^2)/2) := by
    have hbound := weightedCenter_quadratic_corner_le_hilbert A w hw hW U V hU hV
    rw [← hQid,hmeanU,hmeanV] at hbound
    have hmean (Z : Fin 3 → E) (hZ : ∀ i, ‖Z i‖ ≤ 1) : ‖weightedMean w Z‖ ≤ 1 := by
      unfold weightedMean
      refine (norm_sum_le _ _).trans ?_
      rw [← hW]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hZ i) (hw i) |>.trans_eq (mul_one _)
    have h1 := hmean U hU
    have h2 := hmean V hV
    rw [hmeanU] at h1
    rw [hmeanV] at h2
    have hnonneg : 0 ≤ 1-(‖S x‖^2+‖ContinuousLinearMap.adjoint S y‖^2)/2 := by
      nlinarith [norm_nonneg (S x),norm_nonneg (ContinuousLinearMap.adjoint S y)]
    exact hbound.trans (mul_le_mul_of_nonneg_right hA hnonneg)
  have hid : ⟪y,evaluate (X 0 * axisSaturatedLinear w + axisSaturatedQuadratic w A) T x⟫_ℂ =
      L+Q := by
    simp only [L,Q,S,← evaluationHom_eq_evaluate,map_add,map_mul,
      evaluationHom_X,ContinuousLinearMap.add_apply,inner_add_right]
  rw [hid]
  exact saturated_corner_arithmetic (norm_nonneg _) (norm_nonneg _) hLx hLy hQ

end Tridisk.ContactGeometry


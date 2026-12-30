import Tridisk.ContactGeometry.SaturatedVariance
import Tridisk.Foundations.UnitCorners
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The centered variance bound for an ordered quadratic in contractions.
No commutation of the whole tuple is needed. -/

namespace Tridisk.ContactGeometry

open Matrix Complex
open scoped InnerProductSpace InnerProduct ComplexConjugate Matrix.L2OpNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def weightedOperatorSum (w : ι → ℝ) (T : ι → Operator E) : Operator E :=
  ∑ i, (w i : ℂ) • T i

noncomputable def centeredOperator (w : ι → ℝ) (T : ι → Operator E) (i : ι) : Operator E :=
  (Real.sqrt (w i) : ℂ) • (T i - weightedOperatorSum w T)

omit [DecidableEq ι] in
private theorem norm_weightedMean_le_one (w : ι → ℝ) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (z : ι → E) (hz : ∀ i,‖z i‖≤1) : ‖weightedMean w z‖≤1 := by
  unfold weightedMean
  refine (norm_sum_le _ _).trans ?_
  rw [← hW]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i)]
  exact (mul_le_mul_of_nonneg_left (hz i) (hw i)).trans_eq (mul_one _)

/-- A centered quadratic with coefficient matrix norm at most 19/20,
added to a weighted linear mean of contractions, has norm at most 461/380. -/
theorem saturated_ordered_quadratic_operator_le [CompleteSpace E] [FiniteDimensional ℂ E]
    (w : ι → ℝ) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (A : Matrix ι ι ℂ) (hA : ‖A‖≤19/20)
    (T : ι → Operator E) (hT : ∀ i,‖T i‖≤1) :
    ‖weightedOperatorSum w T + ∑ i, ∑ j, (A i j) •
       (centeredOperator w T i * centeredOperator w T j)‖ ≤ 461/380 := by
  apply norm_le_of_unit_corners _ (by norm_num)
  intro x y hx hy
  let S := weightedOperatorSum w T
  let V := centeredOperator w T
  let X (i : ι) := T i x
  let Z (i : ι) := ContinuousLinearMap.adjoint (T i) y
  have hmX : weightedMean w X=S x := by
    simp only [weightedMean,X,S,weightedOperatorSum,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply]
  have hmZ : weightedMean w Z=ContinuousLinearMap.adjoint S y := by
    simp only [weightedMean,Z,S,weightedOperatorSum,map_sum,map_smulₛₗ,Complex.conj_ofReal,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  have hX (i : ι) : ‖X i‖≤1 :=
    ((T i).le_opNorm x).trans (by simpa [hx] using hT i)
  have hZ (i : ι) : ‖Z i‖≤1 := by
    refine ((ContinuousLinearMap.adjoint (T i)).le_opNorm y).trans ?_
    rw [hy,mul_one,ContinuousLinearMap.adjoint.norm_map]
    exact hT i
  have cX (i : ι) : V i x=weightedCenter w X i := by
    simp only [V,centeredOperator,weightedCenter,hmX,X,S,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply]
  have cZ (i : ι) : ContinuousLinearMap.adjoint (V i) y=weightedCenter w Z i := by
    simp only [V,centeredOperator,weightedCenter,hmZ,Z,S,map_sub,map_smulₛₗ,Complex.conj_ofReal,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply]
  let L := ⟪y,S x⟫_ℂ
  let Q := ∑ i, ∑ j, (A i j)*⟪weightedCenter w Z i,weightedCenter w X j⟫_ℂ
  have hLY : ⟪y,(S + ∑ i, ∑ j, (A i j) • (V i * V j)) x⟫_ℂ = L+Q := by
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,inner_add_right,inner_sum,
      inner_smul_right,smul_eq_mul,L,Q]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
      rw [← ContinuousLinearMap.adjoint_inner_left,cX,cZ]))
  have hLx : ‖L‖≤‖weightedMean w X‖ := by
    simpa [L,hmX,hy] using norm_inner_le_norm y (S x)
  have hLz : ‖L‖≤‖weightedMean w Z‖ := by
    change ‖⟪y, S x⟫_ℂ‖ ≤ ‖weightedMean w Z‖
    rw [hmZ,← ContinuousLinearMap.adjoint_inner_left]
    simpa [hx] using norm_inner_le_norm (ContinuousLinearMap.adjoint S y) x
  have hv : 0≤1-(‖weightedMean w X‖^2+‖weightedMean w Z‖^2)/2 := by
    have htX := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (norm_weightedMean_le_one w hw hW X hX)
    have htZ := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (norm_weightedMean_le_one w hw hW Z hZ)
    linarith
  have hQ : ‖Q‖≤(19/20)*(1-(‖weightedMean w X‖^2+‖weightedMean w Z‖^2)/2) :=
    (weightedCenter_quadratic_corner_le A w hw hW X Z hX hZ).trans
      (mul_le_mul_of_nonneg_right hA hv)
  change ‖⟪y,(S + ∑ i, ∑ j, (A i j) • (V i * V j)) x⟫_ℂ‖ ≤ _
  rw [hLY]
  exact saturated_corner_arithmetic (norm_nonneg _) (norm_nonneg _) hLx hLz hQ

end Tridisk.ContactGeometry

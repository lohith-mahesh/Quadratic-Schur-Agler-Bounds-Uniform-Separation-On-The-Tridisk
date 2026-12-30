import Tridisk.ContactGeometry.GaugeNearEquilateral
import Tridisk.ContactGeometry.LocalCoefficientCoordinates

/-! The distance from the equilateral witness in ordinary coefficients. -/

namespace Tridisk.ContactGeometry

open Finset Complex

noncomputable def dataDistance (p : QuadraticData) : ℝ :=
  chartDistance (equilateralDifference p.1 p.2.1 p.2.2)

theorem continuous_dataDistance : Continuous dataDistance := by
  apply continuous_iff_continuousAt.2
  intro x
  apply Real.continuous_sqrt.continuousAt.comp
  apply continuousAt_finiteSum _ _ _
  intro i _
  fin_cases i <;> simp [equilateralDifference] <;> fun_prop

theorem dataDistance_equilateral : dataDistance equilateralData = 0 := by
  have hh : equilateralDifference equilateralData.1 equilateralData.2.1 equilateralData.2.2 = 0 := by
    funext j
    fin_cases j <;> simp [equilateralDifference,equilateralData,symmetricCoefficients]
  simp [dataDistance,hh,chartDistance]

theorem equilateralDifference_zero_of_dataDistance_zero {p : QuadraticData}
    (h : dataDistance p = 0) : equilateralDifference p.1 p.2.1 p.2.2 = 0 := by
  let a := equilateralDifference p.1 p.2.1 p.2.2
  change Real.sqrt (∑ j, (a j)^2) = 0 at h
  have hsum : ∑ j, (a j)^2 = 0 := by
    have hh := Real.sq_sqrt (sum_nonneg (s := univ) fun j _ => sq_nonneg (a j))
    simpa only [h,zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh.symm
  funext j
  have hj := single_le_sum (f := fun k => (a k)^2) (fun k _ => sq_nonneg (a k)) (mem_univ j)
  simp only [hsum] at hj
  have hz : a j = 0 := by nlinarith only [hj]
  exact hz

theorem dataDistance_pos_of_linear {p : QuadraticData}
    (hR : ∀ i, (p.2.2 i i).im = 0) (hl : p.2.1 ≠ 0) : 0 < dataDistance p := by
  by_contra! h
  have hz := equilateralDifference_zero_of_dataDistance_zero (p := p)
    (le_antisymm h (chartDistance_nonneg _))
  apply hl
  have he := equilateralDifference_coeff p.1 p.2.1 p.2.2 hR
  rw [hz] at he
  funext i
  fin_cases i
  · have e := congrFun he 1; simpa [chartCoefficient] using e.symm
  · have e := congrFun he 2; simpa [chartCoefficient] using e.symm
  · have e := congrFun he 3; simpa [chartCoefficient] using e.symm

end Tridisk.ContactGeometry

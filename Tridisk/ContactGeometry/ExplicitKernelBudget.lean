import Tridisk.ContactGeometry.ExplicitKernelEnergy
import Tridisk.ContactGeometry.ExplicitQuadraticContacts

/-! Size of the centered contact kernel from the actual chart coordinates. -/

namespace Tridisk.ContactGeometry

open Finset

/-- The real mixed coefficients already agree with the kernel; only
the real diagonal correction is needed for the kernel size bound. -/
theorem explicit_kernel_budget (a : Fin 17 → ℝ) (k e : Fin 3 → ℝ)
    (hA : ∀ i, chartSquares a i = k i+e i)
    (hB : chartMixedRe a = kernelMixed (Real.sqrt 13) k) :
    20*Real.sqrt (centerEnergy k) ≤ chartDistance a + Real.sqrt (∑ i, (e i)^2) := by
  let K := chartVector (Real.sqrt 13) k
  let E : Fin 17 → ℝ := ![0,0,0,0,e 0,e 1,e 2,0,0,0,0,0,0,0,0,0,0]
  have hE : chartDistance E = Real.sqrt (∑ i, (e i)^2) := by
    simp [E,chartDistance,Fin.sum_univ_succ]
  have hA0 := hA 0
  have hA1 := hA 1
  have hA2 := hA 2
  simp only [chartSquares,Matrix.cons_val_zero,Matrix.cons_val_one] at hA0 hA1 hA2
  change a 6 = k 2+e 2 at hA2
  have hB0 := congrFun hB 0
  have hB1 := congrFun hB 1
  have hB2 := congrFun hB 2
  change (a 9)/2 = _ at hB0
  change (a 8)/2 = _ at hB1
  change (a 7)/2 = _ at hB2
  have hcd (j : Fin 17) : (K+E) j = a j ∨ (K+E) j = 0 := by
    fin_cases j <;> first | exact Or.inr (by change (0:ℝ)+0=0; exact add_zero _) | left
    · exact hA0.symm
    · exact hA1.symm
    · exact hA2.symm
    · change 2*kernelMixed (Real.sqrt 13) k 2+0 = a 7
      linarith only [hB2]
    · change 2*kernelMixed (Real.sqrt 13) k 1+0 = a 8
      linarith only [hB1]
    · change 2*kernelMixed (Real.sqrt 13) k 0+0 = a 9
      linarith only [hB0]
  have hD : chartDistance (K+E) ≤ chartDistance a := Real.sqrt_le_sqrt
    (sum_le_sum fun i _ => by
      rcases hcd i with h | h
      · rw [h]
      · rw [h, zero_pow (by decide : (2:ℕ) ≠ 0)]
        positivity)
  have hK := chartDistance_reverse K E
  rw [hE] at hK
  have hV : 0 ≤ centerEnergy k := sum_nonneg fun _ _ => sq_nonneg _
  have hN : 20*Real.sqrt (centerEnergy k) ≤ chartDistance K := by
    apply (sq_le_sq₀ (by positivity) (chartDistance_nonneg _)).1
    rw [mul_pow,Real.sq_sqrt hV,kernel_distance_sq]
    have hi := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 20)
      (show 0 ≤ -contactChi (Real.sqrt 13) by linarith only [explicit_contactChi_bounds.2])).2
      (show (20:ℝ) ≤ -contactChi (Real.sqrt 13) by linarith only [explicit_contactChi_bounds.2])
    have hh := mul_le_mul_of_nonneg_right hi hV
    nlinarith only [hh,hV,sq_nonneg (squareMean k)]
  linarith only [hN,hD,hK]

end Tridisk.ContactGeometry

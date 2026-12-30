import Tridisk.FreeCoordinate.FourContactCoefficientTransfer
import Tridisk.FreeCoordinate.ChartDefect

/-! Identify the real baseline in the exact witness’s common coefficient
model. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped BigOperators

private theorem base_complexCoefficient (m : Fin 10) :
    complexCoefficient baseCoefficient m = (baseCoordinate (Fin.castAdd 10 m) : ℂ) / 1000 := by
  apply Complex.ext <;> norm_num [complexCoefficient, baseCoefficient, baseCoordinate, mono_left,
    mono_right, col_left, col_right, ← Complex.ofReal_intCast, ← Complex.ofReal_ofNat]

theorem base_eval (p : Fin 3 → ℂ) :
    evalQuadratic baseCoefficient p =
      FreeCoordinate.pinnedValue (manuscriptCoefficients 22) (p 0) (p 1) (p 2) / 1000 := by
  have hident : (∑ i : Fin 10, (baseCoordinate (Fin.castAdd 10 i) : ℂ) * pointMonomial p i) =
      FreeCoordinate.pinnedValue (manuscriptCoefficients 22) (p 0) (p 1) (p 2) := by
    simp [baseCoordinate, col_left, mono_left, pointMonomial, exponent, FreeCoordinate.pinnedValue,
      manuscriptCoefficients, FreeCoordinate.monomialDegree, Fin.sum_univ_succ]
    ring
  rw [← hident, Finset.sum_div]
  unfold evalQuadratic
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [base_complexCoefficient]
  ring

theorem scaled_base_eval (p : Fin 3 → ℂ) :
    evalQuadratic scaledBaseCoefficient p = (baselineScale : ℂ) * evalQuadratic baseCoefficient p := by
  have h (m : Fin 10) : complexCoefficient scaledBaseCoefficient m =
      (baselineScale : ℂ) * complexCoefficient baseCoefficient m := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, complexCoefficient, scaledBaseCoefficient]
  simp [evalQuadratic, h, Finset.mul_sum, mul_assoc]

end Tridisk.FreeCoordinate.FourContact

import Mathlib.Analysis.Calculus.Deriv.Mul
import Tridisk.FreeCoordinate.AngularDerivatives

/-! Differentiation of the contact jet along a moving stationary contact.
The monomial changes by its angular weight; the polynomial value also
changes through its coefficients. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped ComplexConjugate

theorem weightedContactVariation {p m : ℝ → ℂ} {dp : ℂ} {w : ℝ}
    (hp : HasDerivAt p dp 0) (hm : HasDerivAt m (m 0 * I * (w : ℂ)) 0) :
    HasDerivAt (fun t => conj (p t)*m t)
      (conj dp*m 0 + (conj (p 0)*m 0)*I*(w : ℂ)) 0 := by
  have hc := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  convert hc.mul hm using 1
  simp only [ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,Function.comp_apply]
  ring

theorem realJetVariation {p m : ℝ → ℂ} {dp a : ℂ} {w : ℝ}
    (hp : HasDerivAt p dp 0) (hm : HasDerivAt m (m 0 * I * (w : ℂ)) 0) :
    HasDerivAt (fun t => (a*(conj (p t)*m t)).re)
      (a*(conj dp*m 0 + (conj (p 0)*m 0)*I*(w : ℂ))).re 0 := by
  have h := (weightedContactVariation hp hm).const_mul a
  simpa only [Function.comp_apply,Complex.reCLM_apply] using
    reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

end Tridisk.FreeCoordinate

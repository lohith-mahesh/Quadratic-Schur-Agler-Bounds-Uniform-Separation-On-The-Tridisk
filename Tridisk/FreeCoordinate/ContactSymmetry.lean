import Tridisk.FreeCoordinate.ChartDefect

/-! Symmetries of the two base polynomials and the unit-circle charts. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped BigOperators ComplexConjugate

theorem chart_norm (r : Fin 4) (t : ℝ) : ‖chart r t‖ = 1 := by
  have hturn : ‖(turn r : ℂ)‖ = 1 := by
    fin_cases r <;> simp [turn, GaussianInt.toComplex_def']
  have hu : upper t = conj (lower t) := by simp [upper, lower, sub_eq_add_neg]
  have hn : ‖lower t‖ ≠ 0 := norm_ne_zero_iff.mpr (lower_ne_zero t)
  rw [chart, norm_div, Complex.norm_mul, hturn, one_mul, hu, Complex.norm_conj, div_self hn]

theorem manuscriptPinned_eval (d : ℤ) (x y z : ℂ) :
    pinnedValue (manuscriptCoefficients d) x y z =
      (167 : ℂ) - 407 * (x + y) + 111 * (x ^ 2 + y ^ 2) +
         (d : ℂ) * z ^ 2 - 225 * x * y + 180 * (x - y) * z := by
  simp [pinnedValue, manuscriptCoefficients, monomialDegree, Fin.sum_univ_succ]
  ring

theorem manuscriptPinned_swap_negate (d : ℤ) (x y z : ℂ) :
    pinnedValue (manuscriptCoefficients d) y x (-z) =
      pinnedValue (manuscriptCoefficients d) x y z := by
  rw [manuscriptPinned_eval, manuscriptPinned_eval]
  ring

theorem manuscriptPinned_conj (d : ℤ) (x y z : ℂ) :
    pinnedValue (manuscriptCoefficients d) (conj x) (conj y) (conj z) =
      conj (pinnedValue (manuscriptCoefficients d) x y z) := by
  simp [manuscriptPinned_eval, Complex.conj_ofNat]

theorem pinned_flat_sample (D d : ℤ) (x y z : ℂ) :
    pinnedValue (fun i => if i = 5 then d else D * manuscriptCoefficients 0 i) x y z =
      (D : ℂ) * ((167 : ℂ) - 407 * (x + y) + 111 * (x ^ 2 + y ^ 2) -
        225 * x * y + 180 * (x - y) * z) + (d : ℂ) * z ^ 2 := by
  simp [pinnedValue, manuscriptCoefficients, monomialDegree, Fin.sum_univ_succ]
  ring

end Tridisk.FreeCoordinate

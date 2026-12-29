import Tridisk.Foundations.QuadraticPolynomial
import Tridisk.Homogeneous.EquilateralScalar
import Mathlib.Data.Fin.VecNotation

/-! The scalar extremum expressed in the project's polynomial norm. -/

namespace Tridisk

open scoped ENNReal

def symmetricCoefficients (a b : ℂ) (i j : Fin 3) : ℂ := if i = j then a else b

noncomputable def equilateralPolynomial : Polynomial 3 :=
  quadraticPolynomial (symmetricCoefficients (alpha : ℂ) (-1))

theorem eval_symmetricCoefficients (z : Fin 3 → ℂ) (a b : ℂ) :
    MvPolynomial.eval z (quadraticPolynomial (symmetricCoefficients a b)) =
      symmetricQuadratic a b (z 0) (z 1) (z 2) := by
  rw [eval_quadraticPolynomial]
  simp [symmetricCoefficients, Fin.sum_univ_three, symmetricQuadratic]
  ring

theorem equilateralPolynomial_torusNorm :
    torusNorm equilateralPolynomial = ENNReal.ofReal (3 * (alpha + 1) / gamma) := by
  unfold torusNorm
  refine le_antisymm (iSup_le fun z => ?_) ?_
  · apply ENNReal.ofReal_le_ofReal
    rw [equilateralPolynomial, eval_symmetricCoefficients]
    exact equilateralTorus_value.2
      ⟨z.val 0, z.val 1, z.val 2, z.property 0, z.property 1, z.property 2, rfl⟩
  · obtain ⟨x, y, z, hx, hy, hz, h⟩ := equilateralTorus_value.1
    let w : Torus 3 := ⟨![x, y, z], by
      intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz⟩
    have hw : ‖MvPolynomial.eval w.val equilateralPolynomial‖ = 3 * (alpha + 1) / gamma := by
      rw [equilateralPolynomial, eval_symmetricCoefficients]
      exact h.symm
    rw [← hw]
    exact le_iSup (fun w : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval w.val equilateralPolynomial‖) w

end Tridisk

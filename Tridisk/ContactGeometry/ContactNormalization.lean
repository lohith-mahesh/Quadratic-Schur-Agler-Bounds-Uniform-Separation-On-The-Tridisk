import Tridisk.Foundations.CoordinateChanges
import Tridisk.Homogeneous.EquilateralOrbit
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Coordinate rephasing, including the degree of the rephased
polynomial. The auxiliary zero coordinate is left fixed. -/

namespace Tridisk.ContactGeometry

open MvPolynomial

private theorem coordinateScale_monomial_general {d : ℕ} (r : Fin d → ℂ)
    (m : Fin d →₀ ℕ) (c : ℂ) :
    coordinateScale r (monomial m c) =
      monomial m (c*m.prod (fun j k => r j^k)) := by
  apply MvPolynomial.funext
  intro z
  simp only [eval_coordinateScale,eval_monomial,mul_pow,Finsupp.prod_mul,mul_assoc]

theorem contactNormalization_coordinateScale_degree_le {d : ℕ} (r : Fin d → ℂ) (p : Polynomial d) :
    (coordinateScale r p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  rw [coordinateScale_monomial_general]
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)

theorem contactNormalization_coordinateScale_homogeneous {d n : ℕ} (r : Fin d → ℂ)
    (p : Polynomial d) (hp : p.IsHomogeneous n) : (coordinateScale r p).IsHomogeneous n := by
  classical
  rw [p.as_sum, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  rw [coordinateScale_monomial_general]
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_weight_one]
  exact hp (mem_support_iff.mp hm)

end Tridisk.ContactGeometry


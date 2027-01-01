import Tridisk.MixedDegree.FullSymmetricRepresentation
import Tridisk.Homogeneous.EquilateralOrbit

/-! The intersection of the homogeneous equilateral orbit with the
permutation-symmetric class consists of the nonzero scalar multiples. -/

namespace Tridisk

open MvPolynomial
open scoped Matrix ENNReal

theorem equilateralPermutationOrbit {p : Polynomial 3}
    (hp : IsEquilateralOrbit p)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), rename σ p = p) :
    ∃ c : ℂ, c ≠ 0 ∧ p = C c * equilateralPolynomial := by
  obtain ⟨k,r,hk,hr,rfl⟩ := hp
  have hn (i : Fin 3) : r i ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)
  have he (z : Fin 3 → ℂ) :
      eval z (C k * coordinateScale r equilateralPolynomial) =
        k*symmetricQuadratic (alpha : ℂ) (-1) (r 0*z 0) (r 1*z 1) (r 2*z 2) := by
    simp only [map_mul,eval_C,eval_coordinateScale,equilateralPolynomial,eval_symmetricCoefficients]
  have hsym (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → ℂ) :
      k*symmetricQuadratic (alpha : ℂ) (-1) (r 0*z (σ 0)) (r 1*z (σ 1)) (r 2*z (σ 2)) =
      k*symmetricQuadratic (alpha : ℂ) (-1) (r 0*z 0) (r 1*z 1) (r 2*z 2) := by
    have H := congrArg (eval z) (hperm σ)
    rw [eval_rename] at H
    simpa only [he,Function.comp_apply] using H
  have h01 : r 0 = r 1 := by
    have hp := hsym (Equiv.swap 0 1) ![(1:ℂ),0,1]
    have hm := hsym (Equiv.swap 0 1) ![(1:ℂ),0,-1]
    rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide,
      show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide,
      show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] at hp hm
    change k*symmetricQuadratic (alpha : ℂ) (-1) (r 0*0) (r 1*1) (r 2*1) =
      k*symmetricQuadratic (alpha : ℂ) (-1) (r 0*1) (r 1*0) (r 2*1) at hp
    change k*symmetricQuadratic (alpha : ℂ) (-1) (r 0*0) (r 1*1) (r 2*(-1)) =
      k*symmetricQuadratic (alpha : ℂ) (-1) (r 0*1) (r 1*0) (r 2*(-1)) at hm
    unfold symmetricQuadratic at hp hm
    have H : (r 0-r 1)*(k*r 2)=0 := by linear_combination (hp-hm)/4
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (mul_ne_zero hk (hn 2)))
  have h02 : r 0 = r 2 := by
    have hp := hsym (Equiv.swap 0 2) ![(1:ℂ),1,0]
    have hm := hsym (Equiv.swap 0 2) ![(1:ℂ),-1,0]
    rw [show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide,
      show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
      show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide] at hp hm
    change k*symmetricQuadratic (alpha : ℂ) (-1) (r 0*0) (r 1*1) (r 2*1) =
      k*symmetricQuadratic (alpha : ℂ) (-1) (r 0*1) (r 1*1) (r 2*0) at hp
    change k*symmetricQuadratic (alpha : ℂ) (-1) (r 0*0) (r 1*(-1)) (r 2*1) =
      k*symmetricQuadratic (alpha : ℂ) (-1) (r 0*1) (r 1*(-1)) (r 2*0) at hm
    unfold symmetricQuadratic at hp hm
    have H : (r 0-r 2)*(k*r 1)=0 := by linear_combination (hp-hm)/4
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (mul_ne_zero hk (hn 1)))
  refine ⟨k*r 0^2,mul_ne_zero hk (pow_ne_zero _ (hn 0)),?_⟩
  apply polynomial_eq_of_torus_eval_eq
  intro z
  rw [he,map_mul,eval_C,equilateralPolynomial,eval_symmetricCoefficients,← h01,← h02]
  unfold symmetricQuadratic
  ring

theorem equilateral_scalar_schurAgler_eq (c : ℂ) :
    schurAglerNorm (C c * equilateralPolynomial) =
      ENNReal.ofReal gamma * polydiskNorm (C c * equilateralPolynomial) := by
  have h : ENNReal.ofReal gamma * ENNReal.ofReal (3*(alpha+1)/gamma) =
      ENNReal.ofReal (3*(alpha+1)) := by
    rw [← ENNReal.ofReal_mul gamma_pos.le]
    congr 1
    field_simp [gamma_pos.ne']
  rw [schurAglerNorm_const_mul,polydiskNorm_const_mul,equilateralPolynomial_schurAgler,
    equilateralPolynomial_polydiskNorm,mul_left_comm (ENNReal.ofReal gamma),h]

end Tridisk

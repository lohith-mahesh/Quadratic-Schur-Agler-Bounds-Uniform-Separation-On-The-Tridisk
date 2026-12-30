import Tridisk.ContactGeometry.AngularTaylor
import Mathlib.Tactic.Push

/-! Exact first, second and third angular jets of the squared modulus
of a finite Fourier sum. -/

namespace Tridisk.ContactGeometry

open Complex
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι]

noncomputable def complexAngularMoment (c : ι → ℂ) (w : ι → ℝ) (m : ℕ) : ℂ :=
  ∑ i, ((w i : ℂ)*I)^m * c i

noncomputable def angularNormSquareJet (c : ι → ℂ) (w : ι → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  harmonicDerivative (fun ij : ι×ι => c ij.1 * conj (c ij.2))
    (fun ij : ι×ι => w ij.1 - w ij.2) m t

theorem angularNormSquareJet_zero (c : ι → ℂ) (w : ι → ℝ) (t : ℝ) :
    angularNormSquareJet c w 0 t =
      ‖∑ i, c i * exp (((w i : ℂ)*I)*(t : ℂ))‖^2 := by
  have hnorm (x : ℂ) : ‖x‖^2 = (x*conj x).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hnorm]
  simp only [angularNormSquareJet, harmonicDerivative, pow_zero, one_mul,
    Fintype.sum_prod_type, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum,
    map_mul, ← exp_conj, conj_ofReal, conj_I]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show ((↑(w i - w j) : ℂ)*I)*(t : ℂ) =
    ((w i : ℂ)*I)*(t : ℂ) + ((w j : ℂ)*(-I))*(t : ℂ) by push_cast; ring,
    exp_add]
  congr 1
  ring

theorem hasDerivAt_angularNormSquareJet (c : ι → ℂ) (w : ι → ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (angularNormSquareJet c w m) (angularNormSquareJet c w (m+1) t) t :=
  hasDerivAt_harmonicDerivative _ _ _ _

private theorem complexAngularMoment_mul_conj (c : ι → ℂ) (w : ι → ℝ) (m n : ℕ) :
    complexAngularMoment c w m * conj (complexAngularMoment c w n) =
      ∑ i, ∑ j, (((w i : ℂ)*I)^m * ((-(w j : ℂ)*I)^n)) * (c i * conj (c j)) := by
  simp only [complexAngularMoment, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul,
    map_pow, conj_ofReal, conj_I]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem angularNormSquareJet_two (c : ι → ℂ) (w : ι → ℝ) :
    angularNormSquareJet c w 2 0 =
      (complexAngularMoment c w 2 * conj (complexAngularMoment c w 0) +
        2*(complexAngularMoment c w 1 * conj (complexAngularMoment c w 1)) +
        complexAngularMoment c w 0 * conj (complexAngularMoment c w 2)).re := by
  simp only [angularNormSquareJet, harmonicDerivative, Fintype.sum_prod_type,
    ofReal_zero, mul_zero, exp_zero, mul_one, complexAngularMoment_mul_conj,
    Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  ring

theorem angularNormSquareJet_three (c : ι → ℂ) (w : ι → ℝ) :
    angularNormSquareJet c w 3 0 =
      (complexAngularMoment c w 3 * conj (complexAngularMoment c w 0) +
        3*(complexAngularMoment c w 2 * conj (complexAngularMoment c w 1)) +
        3*(complexAngularMoment c w 1 * conj (complexAngularMoment c w 2)) +
        complexAngularMoment c w 0 * conj (complexAngularMoment c w 3)).re := by
  simp only [angularNormSquareJet, harmonicDerivative, Fintype.sum_prod_type,
    ofReal_zero, mul_zero, exp_zero, mul_one, complexAngularMoment_mul_conj,
    Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  ring

theorem angularNormSquareJet_four_bound (c : ι → ℂ) (w : ι → ℝ) (t F M : ℝ)
    (hM : ∑ i, ‖c i‖ ≤ M) (hw : ∀ i j, |w i - w j| ≤ F) :
    |angularNormSquareJet c w 4 t| ≤ M^2 * F^4 := by
  have hs : (∑ ij : ι×ι, ‖c ij.1 * conj (c ij.2)‖) = (∑ i, ‖c i‖)^2 := by
    rw [Fintype.sum_prod_type,pow_two]
    simp only [Complex.norm_mul,Complex.norm_conj]
    conv_rhs => rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  unfold angularNormSquareJet
  refine (abs_harmonicDerivative_four (ι := ι×ι)
    (fun ij => c ij.1 * conj (c ij.2)) (fun ij => w ij.1 - w ij.2)
    t F (fun ij => hw ij.1 ij.2)).trans ?_
  rw [hs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => norm_nonneg (c i)) hM 2) (by positivity)

end Tridisk.ContactGeometry


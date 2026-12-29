import Tridisk.Foundations.TorusCoefficientBound

/-! Exact polynomial identity from torus evaluations. -/

namespace Tridisk

open scoped ENNReal

/-- Torus agreement of two polynomials implies equality of their
coefficients. -/
theorem polynomial_eq_of_torus_eval_eq {d : ℕ} {p q : Polynomial d}
    (h : ∀ z : Torus d, MvPolynomial.eval z.val p = MvPolynomial.eval z.val q) :
    p = q := by
  have hnorm : torusNorm (p-q) = 0 := by
    apply le_antisymm _ (zero_le _)
    unfold torusNorm
    apply iSup_le
    intro z
    simp only [map_sub, h z, sub_self, norm_zero, ENNReal.ofReal_zero, le_refl]
  apply MvPolynomial.ext
  intro m
  have hc := coefficient_norm_le_torusNorm (p-q) m
  rw [hnorm, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hc
  have hzero : ‖(p-q).coeff m‖ = 0 := le_antisymm hc (norm_nonneg _)
  exact sub_eq_zero.mp (by simpa using norm_eq_zero.mp hzero :
    p.coeff m - q.coeff m = 0)

end Tridisk

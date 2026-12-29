import Tridisk.Foundations.TorusMaximum
import Tridisk.Homogeneous.EquilateralWitness
import Mathlib.Algebra.MvPolynomial.Degrees

/-! A degree-two contraction witness gives the lower bound for the tridisk
constant. This is not an upper bound for unrestricted mixed degrees. -/

namespace Tridisk

open scoped ENNReal

theorem quadraticPolynomial_totalDegree_le {d : ℕ} (A : Fin d → Fin d → ℂ) :
    (quadraticPolynomial A).totalDegree ≤ 2 := by
  unfold quadraticPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  calc
    _ ≤ (MvPolynomial.C (A i j) : Polynomial d).totalDegree +
        (MvPolynomial.X i * MvPolynomial.X j : Polynomial d).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ (MvPolynomial.C (A i j) : Polynomial d).totalDegree +
        ((MvPolynomial.X i : Polynomial d).totalDegree + (MvPolynomial.X j : Polynomial d).totalDegree) :=
      Nat.add_le_add_left (MvPolynomial.totalDegree_mul _ _) _
    _ = 2 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-- The supremum of the ratios of the two norms for nonzero tridisk
polynomials of total degree at most two. -/
noncomputable def quadraticConstant : ℝ≥0∞ :=
  sSup {r | ∃ p : Polynomial 3, p ≠ 0 ∧ p.totalDegree ≤ 2 ∧
    r = schurAglerNorm p / polydiskNorm p}

theorem equilateralPolynomial_polydiskNorm :
    polydiskNorm equilateralPolynomial = ENNReal.ofReal (3 * (alpha + 1) / gamma) := by
  rw [polydiskNorm_eq_torusNorm, equilateralPolynomial_torusNorm]

theorem gamma_le_quadraticConstant : ENNReal.ofReal gamma ≤ quadraticConstant := by
  have hn : 0 < 3 * (alpha + 1) := by linarith only [alpha_bounds.1]
  have hr : 0 < 3 * (alpha + 1) / gamma := div_pos hn gamma_pos
  have hp : equilateralPolynomial ≠ 0 := by
    intro h
    have hv : MvPolynomial.eval ![1, 1, equilateralPhase] equilateralPolynomial = 0 := by simp [h]
    rw [equilateralPolynomial, eval_symmetricCoefficients] at hv
    have hv' : Complex.normSq (symmetricQuadratic (alpha : ℂ) (-1) 1 1 equilateralPhase) = 0 := by
      rw [show symmetricQuadratic (alpha : ℂ) (-1) 1 1 equilateralPhase = 0 from hv]
      simp
    rw [equilateral_normSq_attains] at hv'
    exact (ne_of_gt (pow_pos hr _)) hv'
  refine le_trans ?_ (le_sSup ⟨equilateralPolynomial, hp, quadraticPolynomial_totalDegree_le _, rfl⟩)
  rw [equilateralPolynomial_polydiskNorm]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hr)))
    (Or.inl ENNReal.ofReal_ne_top)).2
  rw [← ENNReal.ofReal_mul gamma_pos.le]
  rw [show gamma * (3 * (alpha + 1) / gamma) = 3 * (alpha + 1) by
    field_simp [gamma_pos.ne']]
  exact equilateralPolynomial_schurAgler_lower

end Tridisk

import Tridisk.Homogeneous.RankTwoWitness
import Tridisk.Homogeneous.RealLeadingPhase
import Tridisk.Foundations.Constants

/-! Order-theoretic consequences of the coarse real-leading probe. -/

namespace Tridisk

open scoped ENNReal

/-- Under the target scalar upper bound, any coarse real-leading probe
must reach at least the minimum height. -/
theorem triangleMinSide_le_of_coarse {h t v : ℝ} (hh : 0 ≤ h) (ht : t ≤ rho)
    (hv : v ≤ rho) (hcoarse : 1 - (1 + t) * h ^ 2 ≤ v) :
    triangleMinSide ≤ h := by
  have hρ : 0 < rho := by linarith [rho_bounds.1]
  have hmul := mul_le_mul_of_nonneg_right ht (sq_nonneg h)
  have hc : 1 - rho ≤ (1 + rho) * h ^ 2 := by nlinarith only [hv, hcoarse, hmul]
  apply (sq_le_sq₀ triangleMinSide_pos.le hh).mp
  rw [triangleMinSide, Real.sq_sqrt]
  · exact (div_le_iff₀ (by linarith : 0 < 1 + rho)).mpr (by linarith only [hc])
  · exact div_nonneg (by linarith [rho_bounds.2]) (by linarith)

theorem triangle_scalar_at_most_rho {p : Polynomial 3}
    (hp : polydiskNorm p ≤ ENNReal.ofReal rho) (z : Torus 3) :
    ‖MvPolynomial.eval z.val p‖ ≤ rho := by
  have h := le_iSup (fun x : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval x.val p‖) z
  rw [← torusNorm, ← polydiskNorm_eq_torusNorm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith [rho_bounds.1] : 0 ≤ rho)).mp (h.trans hp)

/-- The longest of three sides has residual at most one third when the
sum of all three sides is at most one. -/
theorem exists_tridisk_small_residual (a : Fin 3 → ℝ) (hS : ∑ i, a i ≤ 1) :
    ∃ j, (∑ i, a i) - 2 * a j ≤ 1/3 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) a Finset.univ_nonempty
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i hi => hj i hi)
  have h' : (∑ i, a i) ≤ 3 * a j := by simpa [nsmul_eq_mul] using h
  exact ⟨j, by linarith⟩

end Tridisk

import Tridisk.FiniteMoments.GridScalarPath
import Tridisk.FiniteMoments.GridScalarNearest

/-! # The sharp cosine correction for scalar root-of-unity tests -/

namespace Tridisk.FiniteMoments.Grid

open scoped ENNReal

/-- This correction applies to all scalar quadratics, not only homogeneous
ones. The root-of-unity value on the right is an actual attained sample. -/
theorem scalar_grid_cosine (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (k : ℕ) (hk : 4 < k) :
    ∃ ζ : Fin 3 → ℂ, (∀ i, (ζ i)^k = 1) ∧
      ENNReal.ofReal (Real.cos (2*Real.pi/(k : ℝ))) * torusNorm p ≤
        ENNReal.ofReal ‖MvPolynomial.eval ζ p‖ := by
  have hkN : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkN
  obtain ⟨z, hz⟩ := exists_torus_norming_point p
  let M := MvPolynomial.eval z.val p
  by_cases hM : M = 0
  · refine ⟨fun _ => 1, by simp, ?_⟩
    change torusNorm p = ENNReal.ofReal ‖M‖ at hz
    simp [hz, hM]
  let q : Polynomial 3 := MvPolynomial.C M⁻¹ * p
  have hq (w : Fin 3 → ℂ) : MvPolynomial.eval w q = M⁻¹ * MvPolynomial.eval w p := by
    simp [q]
  have hqdeg : q.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa using hp
  have hq0 : MvPolynomial.eval z.val q = 1 := by rw [hq, inv_mul_cancel₀ hM]
  have hunit (w : Torus 3) : ‖MvPolynomial.eval w.val q‖ ≤ 1 := by
    have hw : ENNReal.ofReal ‖MvPolynomial.eval w.val p‖ ≤ torusNorm p :=
      le_iSup (fun w : Torus 3 => ENNReal.ofReal ‖MvPolynomial.eval w.val p‖) w
    rw [hz] at hw
    have hw' := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hw
    rw [hq, norm_mul, norm_inv]
    exact (mul_le_mul_of_nonneg_left hw' (inv_nonneg.mpr (norm_nonneg M))).trans_eq
      (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hM))
  let L := Real.pi/(k : ℝ)
  have hL : 0 < L := div_pos Real.pi_pos hkR
  have hL' : 2*L ≤ Real.pi := by
    have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    dsimp [L]
    rw [← mul_div_assoc, div_le_iff₀ hkR]
    simpa only [mul_comm (k : ℝ) Real.pi] using mul_le_mul_of_nonneg_right hk₂ Real.pi_pos.le
  have hnearest (i : Fin 3) :
      ∃ u : ℝ, |u| ≤ L ∧ (z.val i * angleExp u)^k = 1 :=
    nearest_root_angle k hkN (z.val i) (z.property i)
  choose u hu hroot using hnearest
  refine ⟨(fun i => z.val i * angleExp (u i)), hroot, ?_⟩
  have hc := angular_path_lower q hqdeg z hq0 hunit L hL hL' u hu
  let y := fun i => z.val i * angleExp (u i)
  refine le_trans (b := ENNReal.ofReal (‖MvPolynomial.eval y q‖ * ‖M‖)) ?_ ?_
  · rw [hz, ← ENNReal.ofReal_mul' (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change Real.cos (2*Real.pi/(k : ℝ)) * ‖M‖ ≤
      ‖MvPolynomial.eval (fun i => z.val i * angleExp (u i)) q‖ * ‖M‖
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [mul_div_assoc]
    exact hc.trans (Complex.re_le_norm _)
  · apply ENNReal.ofReal_le_ofReal
    rw [hq, norm_mul, norm_inv]
    have hnn := norm_ne_zero_iff.mpr hM
    apply le_of_eq
    calc
      _ = ‖M‖⁻¹ * ‖M‖ * ‖MvPolynomial.eval y p‖ := by ring
      _ = _ := by rw [inv_mul_cancel₀ hnn, one_mul]

end Tridisk.FiniteMoments.Grid

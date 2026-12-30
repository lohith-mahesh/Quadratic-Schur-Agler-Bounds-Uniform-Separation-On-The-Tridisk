import Tridisk.FiniteMoments.GridSDP
import Tridisk.FiniteMoments.GridWrappedCompact

/-! # Transfer and attainment of the diagonal grid program -/

namespace Tridisk.FiniteMoments.Grid

open Matrix
open scoped Matrix ENNReal ComplexOrder

variable {m : ℕ} [NeZero m]

private theorem energy_congr {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (G : Matrix ι ι ℂ) (x : κ → ℂ) :
    energy (Aᴴ * G * A) x = energy G (A *ᵥ x) := by
  unfold energy form
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star]

private noncomputable def pullMetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Module.End ℂ (ι → ℂ)) (G : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (LinearMap.toMatrix' L)ᴴ * G * LinearMap.toMatrix' L

private theorem pullMetric_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Module.End ℂ (ι → ℂ)) {G : Matrix ι ι ℂ} (hG : G.PosSemidef) :
    (pullMetric L G).PosSemidef := hG.conjTranspose_mul_mul_same _

private theorem pullMetric_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Module.End ℂ (ι → ℂ)) (G : Matrix ι ι ℂ) (x : ι → ℂ) :
    energy (pullMetric L G) x = energy G (L x) := by
  rw [pullMetric, energy_congr, ← Matrix.toLin'_apply]
  simp

private theorem basisTransform_apply (r : ℝ) (hr : r ≠ 0) (x : Box m → ℂ) :
    gridCoordEquiv r hr x = gridVandermonde r x := rfl

private theorem basisTransform_unit (r : ℝ) (hr : r ≠ 0) :
    gridCoordEquiv (m := m) r hr boxUnit = 1 := by
  rw [basisTransform_apply]
  funext χ
  rw [gridVandermonde_apply]
  classical
  simp [boxUnit, Pi.single_apply]

private theorem basisTransform_intertwines (r : ℝ) (hr : r ≠ 0) (i : Fin 3) (x : Box m → ℂ) :
    gridCoordEquiv r hr (wrap ((r : ℂ)^m) i x) =
      diagonalOperator r i (gridCoordEquiv r hr x) := by
  simpa only [basisTransform_apply] using gridVandermonde_intertwines r i x

private theorem basisTransform_intertwines_symm (r : ℝ) (hr : r ≠ 0) (i : Fin 3) (x : Box m → ℂ) :
    (gridCoordEquiv r hr).symm (diagonalOperator r i x) =
      wrap ((r : ℂ)^m) i ((gridCoordEquiv r hr).symm x) := by
  apply (gridCoordEquiv r hr).injective
  simp [basisTransform_intertwines]

theorem exists_least_upper_gram (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (p : Polynomial 3) :
    ∃ G : Matrix (Box m) (Box m) ℂ, GridFeasible r G ∧
      ∀ H : Matrix (Box m) (Box m) ℂ, GridFeasible r H → energy H (gridValue r p) ≤ energy G (gridValue r p) := by
  classical
  let e := gridCoordEquiv (m := m) r hr.ne'
  have hnorm : ‖(r : ℂ)^m‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.le]
    exact pow_le_one₀ hr.le hr'
  obtain ⟨G, hG, hmax⟩ := wrappedFeasible_attainment ((r : ℂ)^m) hnorm
    (e.symm (gridValue r p))
  have hab : e.symm (1 : Box m → ℂ) = boxUnit := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (basisTransform_unit r hr.ne').symm
  refine ⟨pullMetric e.symm.toLinearMap G, ⟨pullMetric_psd _ hG.psd, ?_, ?_⟩, ?_⟩
  · rw [pullMetric_energy, LinearEquiv.coe_coe, hab]
    exact hG.unit
  · intro i x
    simp only [pullMetric_energy, LinearEquiv.coe_coe, e, basisTransform_intertwines_symm]
    exact hG.contractive i _
  · intro H hH
    rw [pullMetric_energy, LinearEquiv.coe_coe]
    have hHp : WrappedFeasible ((r : ℂ)^m) (pullMetric e.toLinearMap H) := ⟨
      pullMetric_psd _ hH.psd, by
        rw [pullMetric_energy, LinearEquiv.coe_coe, basisTransform_unit]
        exact hH.unit, fun i x => by
        simp only [pullMetric_energy, LinearEquiv.coe_coe, e, basisTransform_intertwines]
        exact hH.contractive i _⟩
    have h := hmax _ hHp
    simpa only [pullMetric_energy, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using h

theorem spectralGridNorm_attained_SDP (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (p : Polynomial 3) :
    ∃ G : Matrix (Box m) (Box m) ℂ, GridFeasible r G ∧
      spectralGridNorm m r p = ENNReal.ofReal (Real.sqrt (energy G (gridValue r p))) := by
  obtain ⟨G, hG, hmax⟩ := exists_least_upper_gram (m := m) r hr hr' p
  refine ⟨G, hG, ?_⟩
  rw [gridNorm_eq_gridSDP r hr]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨H,hH⟩
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hmax H hH))
  · exact le_iSup (fun G : {G : Matrix (Box m) (Box m) ℂ // GridFeasible r G} =>
      ENNReal.ofReal (Real.sqrt (energy G.val (gridValue r p)))) ⟨G, hG⟩

end Tridisk.FiniteMoments.Grid

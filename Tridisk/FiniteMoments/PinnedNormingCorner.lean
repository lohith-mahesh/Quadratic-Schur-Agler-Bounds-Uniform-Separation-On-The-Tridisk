import Tridisk.FiniteMoments.PinnedMaximum

/-! The attained positive pinned norm is a real norming corner in the
same Gram realization. -/

namespace Tridisk.FiniteMoments

open scoped InnerProductSpace ENNReal

variable {d : ℕ}

theorem exists_pinned_norming_corner (N : ℕ) (p : Polynomial d)
    (hp : pinnedNorm N p ≠ 0) :
    ∃ (G : Gram d N) (hG : IsPinnedGram G) (y : GramHilbert hG.posSemidef),
      ‖y‖ = 1 ∧ (⟪y, pinnedMomentVector hG p⟫_ℂ).re = (pinnedNorm N p).toReal := by
  obtain ⟨G,hG,hmax⟩ := pinnedNorm_attains N p
  let v := pinnedMomentVector hG p
  have hv : 0 < ‖v‖ := by
    by_contra! h
    have hz : ‖v‖ = 0 := le_antisymm h (norm_nonneg _)
    apply hp
    rw [hmax]
    change ENNReal.ofReal ‖v‖ = 0
    rw [hz,ENNReal.ofReal_zero]
  let y := ((‖v‖ : ℂ)⁻¹) • v
  have hy : ‖y‖ = 1 := by
    simp [y, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv.le, hv.ne']
  have hinner : ⟪y,v⟫_ℂ = ‖v‖ := by
    simp only [y, inner_smul_left, map_inv₀, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    field_simp [hv.ne']
    ring
  refine ⟨G,hG,y,hy,?_⟩
  change (⟪y,v⟫_ℂ).re = _
  rw [hinner, Complex.ofReal_re, hmax, ENNReal.toReal_ofReal (norm_nonneg _)]

end Tridisk.FiniteMoments

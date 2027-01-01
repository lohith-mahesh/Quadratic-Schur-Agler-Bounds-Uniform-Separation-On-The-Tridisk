import Tridisk.MixedDegree.PinnedSliceCellBound
import Tridisk.MixedDegree.PinnedSliceRecomposition

/-! A single accepted rectangle yields the pinned envelope. The
certificate's outward shift can be used directly; no maximizer of the
shift quotient is needed. -/

namespace Tridisk.MixedDegree

/-- An outward shift, a circumscribed polygon, and a strict chord cap
suffice on one rectangle. The normalized coefficient chart is arbitrary. -/
theorem pinnedSlice_envelope_of_polygon_rectangle {n : ℕ}
    (d : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    (b : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (a D ar β Ulo A B M ml : ℝ)
    (ha : 0 ≤ a) (har : a ≤ ar) (har' : ar ≤ 19/100)
    (hβ : 0 ≤ β) (hβ' : β ≤ 3/125)
    (hΔ : 0 < 1-a-D)
    (hd : d (fun _ => 1) (fun _ => 1) = (D : ℂ))
    (hmax : ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖=1) → ‖d z z‖ ≤ D)
    (hT : ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖=1) → ∀ w : ℂ, ‖w‖=1 →
      ‖d z z+b z*w+(a : ℂ)*w^2‖ ≤ 1)
    (hR : ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖=1) → ∀ w : ℂ, ‖w‖≤1 →
      ‖(a : ℂ)+b z*w+d z z*w^2‖ ≤
        a+(1-a)*‖w‖^2+11899/50000+β*(1-‖w‖^2))
    (hV : 2*ar+pinnedSliceDeficit (11899/50000) ar β < 11/25)
    (hUlo : 0 ≤ Ulo)
    (hUlo' : Ulo ≤ 2*a+pinnedSliceDeficit (11899/50000) ar β)
    (hA : 8*(2*ar+pinnedSliceDeficit (11899/50000) ar β) ≤ A^2)
    (hB : 8*pinnedSliceDeficit (11899/50000) ar β ≤ B^2)
    (W : Fin n → ℂ)
    (hW : ∀ z : ℂ, (|z.re|/A+2*Ulo/A)^2+(z.im/B)^2 ≤ 1 →
      z ∈ convexHull ℝ (Set.range W ∪ Set.range (fun i => -W i)))
    (hchords : ∀ i j k : Fin n, i ≤ j → j ≤ k → ‖W i-W j‖+‖W j-W k‖+‖W k+W i‖ ≤ M)
    (hsmall : M/2 < 4*ml) (hbig : 4*ml ≤ ∑ i, ‖b (Pi.single i 1)‖)
    (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i‖=1) (w : ℂ) :
    ‖d z z+b z*w+(a : ℂ)*w^2‖ ≤
      (1-a-β)+(a+11899/50000+β)*‖w‖^2 := by
  let g : ℝ := 11899/50000
  let Δ := 1-a-D
  let e := pinnedSliceDeficit g ar β
  have har0 := ha.trans har
  have hE : pinnedSliceDeficit g a β ≤ Δ := by
    by_contra hN
    have hFail := lt_of_not_ge hN
    have hmono := pinnedSliceDeficit_mono g a ar β β (by norm_num [g])
      ha har har' hβ le_rfl hβ'
    have hΔe : Δ ≤ e := hFail.le.trans hmono
    have he := pinnedSliceDeficit_lt ar β har0 har' hβ hβ'
    have heV : 2*a+e < 11/25 := (by linarith only [har] : 2*a+e ≤ 2*ar+e).trans_lt hV
    have hA' : 8*(2*a+e) ≤ A^2 :=
      (mul_le_mul_of_nonneg_left (by linarith only [har] : 2*a+e ≤ 2*ar+e) (by norm_num)).trans hA
    have hsmall' := pinnedSliceCoeffBudget_of_polygon_cell d b a D e Ulo A B M
      hd hT ha hΔ hΔe he.le heV hUlo hUlo' hA' hB W hW hchords
    exact (not_lt_of_ge (hbig.trans hsmall')) hsmall
  exact quadraticSlice_envelope_of_reversed_gain_and_deficit _ _ a β Δ ha (har.trans har')
    hβ hβ' (hT z hz) (by
      have hh := hmax z hz
      dsimp only [Δ]
      linarith only [hh]) hE (hR z hz) w

end Tridisk.MixedDegree

import Tridisk.MixedDegree.PinnedInteriorDeficit
import Tridisk.MixedDegree.PinnedSliceEnvelope
import Tridisk.MixedDegree.MissingMixedCoefficient

/-! Recompose the interior deficit test and exterior gain cap into a single
operator estimate, keeping the hypotheses supplied by the certificate explicit. -/

namespace Tridisk.MixedDegree

open Complex
open scoped ENNReal

private theorem pinnedSlice_exterior_of_reversed_gain (d b : ℂ) (a β g : ℝ)
    (h : ∀ s : ℂ, ‖s‖ ≤ 1 →
      ‖(a : ℂ)+b*s+d*s^2‖ ≤ a+(1-a)*‖s‖^2+g+β*(1-‖s‖^2))
    (w : ℂ) (hw : 1 ≤ ‖w‖) :
    ‖d+b*w+(a : ℂ)*w^2‖ ≤ (1-a-β)+(a+g+β)*‖w‖^2 := by
  have hp : 0 < ‖w‖ := by linarith
  have hw' : w ≠ 0 := norm_pos_iff.mp hp
  have hs : ‖w⁻¹‖ ≤ 1 := by rwa [norm_inv,inv_le_one₀ hp]
  have hb := h _ hs
  have he : d+b*w+(a : ℂ)*w^2 = w^2*((a : ℂ)+b*w⁻¹+d*(w⁻¹)^2) := by
    field_simp [hw']
    <;> ring
  rw [he,norm_mul,norm_pow]
  have hprod : ‖w‖^2*‖w⁻¹‖^2=1 := by
    rw [norm_inv,← mul_pow,mul_inv_cancel₀ hp.ne',one_pow]
  have hB := mul_le_mul_of_nonneg_left hb (sq_nonneg ‖w‖)
  have hF :
      ‖w‖^2*(a+(1-a)*‖w⁻¹‖^2+g+β*(1-‖w⁻¹‖^2)) =
        (1-a-β)+(a+g+β)*‖w‖^2 := by
    rw [show ‖w‖^2*(a+(1-a)*‖w⁻¹‖^2+g+β*(1-‖w⁻¹‖^2)) =
      (a+g+β)*‖w‖^2+(1-a-β)*(‖w‖^2*‖w⁻¹‖^2) by ring,hprod,mul_one,add_comm]
  exact hB.trans_eq hF

/-- The normalized scalar recomposition: a certified upper bound on the
reversed gain and a lower bound on the available deficit suffice. -/
theorem quadraticSlice_envelope_of_reversed_gain_and_deficit (d b : ℂ) (a β Δ : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 19/100) (hβ : 0 ≤ β) (hβ' : β ≤ 3/125)
    (hbase : ∀ z : ℂ, ‖z‖ = 1 → ‖d+b*z+(a : ℂ)*z^2‖ ≤ 1)
    (hΔ : Δ ≤ 1-a-‖d‖) (hcert : pinnedSliceDeficit (11899/50000) a β ≤ Δ)
    (hrev : ∀ s : ℂ, ‖s‖ ≤ 1 →
      ‖(a : ℂ)+b*s+d*s^2‖ ≤ a+(1-a)*‖s‖^2+11899/50000+β*(1-‖s‖^2))
    (w : ℂ) :
    ‖d+b*w+(a : ℂ)*w^2‖ ≤ (1-a-β)+(a+11899/50000+β)*‖w‖^2 := by
  by_cases hw : ‖w‖ ≤ 1
  · by_cases hb : β = 0
    · have ht := (quadraticSlice_interior_of_torus_norm d b _ _ zero_le_one hbase w hw).2
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at ht
      apply ht.trans
      rw [hb]
      nlinarith only [sq_nonneg ‖w‖]
    · by_contra! hf
      exact (not_lt_of_ge hcert) (pinnedSliceDeficit_of_norm_failure d b a β Δ ha ha'
        (lt_of_le_of_ne hβ (Ne.symm hb)) hβ' hΔ hbase w hw hf)
  · exact pinnedSlice_exterior_of_reversed_gain d b a β _ hrev w (le_of_not_ge hw)

/-- The operator recomposition in the normalized pinned chart. -/
theorem schurAglerNorm_pinnedSlice_le_of_reversed_gain_and_deficit
    (d b : Polynomial 2) (a β Δ : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 19/100) (hβ : 0 ≤ β) (hβ' : β ≤ 3/125)
    (hbase : ∀ z w u : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖u‖ = 1 →
      ‖MvPolynomial.eval ![z,w] d + MvPolynomial.eval ![z,w] b*u + (a : ℂ)*u^2‖ ≤ 1)
    (hΔ : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → Δ ≤ 1-a-‖MvPolynomial.eval ![z,w] d‖)
    (hcert : pinnedSliceDeficit (11899/50000) a β ≤ Δ)
    (hrev : ∀ z w s : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖s‖ ≤ 1 →
      ‖(a : ℂ)+MvPolynomial.eval ![z,w] b*s+MvPolynomial.eval ![z,w] d*s^2‖ ≤
        a+(1-a)*‖s‖^2+11899/50000+β*(1-‖s‖^2)) :
    schurAglerNorm (pinnedSlicePolynomial d b (a : ℂ)) ≤ ENNReal.ofReal (61899/50000) := by
  have hA : 0 ≤ 1-a-β := by linarith
  have hC : 0 ≤ a+11899/50000+β := by linarith
  have hC' : ‖(a : ℂ)‖ ≤ a+11899/50000+β := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    linarith
  convert schurAglerNorm_pinnedSlice_le d b (a : ℂ) (1-a-β) (a+11899/50000+β) hA hC hC'
    (fun z w hz hw s => quadraticSlice_envelope_of_reversed_gain_and_deficit _ _ a β Δ
      ha ha' hβ hβ' (hbase z w · hz hw) (hΔ z w hz hw) hcert (hrev z w · hz hw) s) using 2
  ring

end Tridisk.MixedDegree

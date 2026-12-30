import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Cancellation of first variation in the scalar norming-orbit average. -/

namespace Tridisk.ContactGeometry

open Finset

theorem orbit_variation_lower {ι : Type*} [Fintype ι] [Nonempty ι] (q h : ι → ℂ) {S T : ℝ}
    (hT : 0 ≤ T) (hbase : ∀ i, ‖q i‖ = S)
    (hupper : ∀ i, ‖q i + h i‖ ≤ T)
    (hfirst : ∑ i, (star (q i)*h i).re = 0) :
    S^2 + (∑ i, ‖h i‖^2)/(Fintype.card ι : ℝ) ≤ T^2 := by
  have hpoint (i : ι) : S^2 + 2*(star (q i)*h i).re + ‖h i‖^2 ≤ T^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg _) hT).2 (hupper i)
    have he :
        ‖q i + h i‖^2 = ‖q i‖^2 + 2*(star (q i)*h i).re + ‖h i‖^2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
        Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rwa [he, hbase] at hh
  have hs : (∑ i : ι, (S^2 + 2*(star (q i)*h i).re + ‖h i‖^2)) ≤
      ∑ _ : ι, T^2 := sum_le_sum fun i _ => hpoint i
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, hfirst, mul_zero, add_zero, Nat.cast_add, Nat.cast_one] at hs
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  apply le_of_mul_le_mul_right _ hn
  rw [add_mul, div_mul_cancel₀ _ hn.ne']
  simpa [mul_comm] using hs

end Tridisk.ContactGeometry

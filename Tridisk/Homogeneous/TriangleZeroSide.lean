import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Tactic

/-! The zero-side case of the torus triangle reduction. -/
namespace Tridisk

/-- If one coefficient in a closure is zero, fix the two nonzero coordinates by
global rotation and connect the free coordinate on the unit circle. -/
theorem exists_zero_side_triangle_zero (A B : ℂ) (hA : A ≠ 0)
    (F : ℂ × ℂ × ℂ → ℝ) (hF : Continuous F)
    (hrot : ∀ (v x y z : ℂ), ‖v‖ = 1 → F (v*x,v*y,v*z) = F (x,y,z))
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℂ}
    (hx₁ : ‖x₁‖=1) (hy₁ : ‖y₁‖=1) (hz₁ : ‖z₁‖=1)
    (hx₂ : ‖x₂‖=1) (hz₂ : ‖z₂‖=1)
    (h₁ : A*x₁+B*y₁=0) (h₂ : A*x₂+B*y₂=0)
    (hF1 : F (x₁,y₁,z₁) ≤ 0) (hF2 : 0 ≤ F (x₂,y₂,z₂)) :
    ∃ z : ℂ, ‖z‖=1 ∧ F (x₁,y₁,z)=0 := by
  have hx1 : x₁ ≠ 0 := by intro h; simp [h] at hx₁
  have hx2 : x₂ ≠ 0 := by intro h; simp [h] at hx₂
  have hB : B ≠ 0 := by
    intro hb
    rw [hb, zero_mul, add_zero] at h₁
    exact (mul_ne_zero hA hx1) h₁
  let v := x₁/x₂
  have hv : ‖v‖=1 := by simp [v, norm_div, hx₁, hx₂]
  have hvx : v*x₂=x₁ := div_mul_cancel₀ _ hx2
  have hvy : v*y₂=y₁ := by
    apply mul_left_cancel₀ hB
    linear_combination v*h₂ - h₁ - A*hvx
  let f (z : ℂ) := F (x₁,y₁,z)
  have hf : Continuous f := hF.comp (continuous_const.prodMk
    (continuous_const.prodMk continuous_id))
  have hs : IsPreconnected (Metric.sphere (0 : ℂ) 1) := by
    have hdim : 1 < Module.rank ℝ ℂ := Complex.rank_real_complex ▸ Cardinal.one_lt_two
    exact (isConnected_sphere hdim (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 1)).isPreconnected
  have hz1 : z₁ ∈ Metric.sphere (0 : ℂ) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hz₁
  have hz2 : v*z₂ ∈ Metric.sphere (0 : ℂ) 1 := by
    simp [Metric.mem_sphere, dist_zero_right, norm_mul, hv, hz₂]
  have hp : 0 ≤ f (v*z₂) := by
    dsimp [f]
    rw [← hvx, ← hvy, hrot _ _ _ _ hv]
    exact hF2
  obtain ⟨z,hz,h0⟩ := hs.intermediate_value hz1 hz2 hf.continuousOn ⟨hF1,hp⟩
  exact ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using hz, h0⟩

end Tridisk

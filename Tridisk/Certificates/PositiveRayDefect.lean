import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A stationary defect with positive curvature on each nontrivial ray
is strictly positive away from the exact contact. -/

namespace Tridisk.Certificates

open Set

theorem positive_ray_defect (f g h : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (h₀ : f 0 = 0) (h₁ : g 0 = 0) (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < h t) :
    0 < f 1 := by
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope f (by norm_num : (0 : ℝ) < 1)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have hgc : 0 < g c := by
    obtain ⟨u, hu, hu'⟩ := exists_deriv_eq_slope g hc.1
      (fun t ht => (hg t ⟨ht.1, ht.2.trans hc.2.le⟩).continuousAt.continuousWithinAt)
      (fun t ht => (hg t ⟨ht.1.le, ht.2.le.trans hc.2.le⟩).differentiableAt.differentiableWithinAt)
    have hd : deriv g u = h u := (hg u ⟨hu.1.le, hu.2.le.trans hc.2.le⟩).deriv
    rw [hd, h₁, sub_zero, sub_zero] at hu'
    have hp := hpos u ⟨hu.1, hu.2.trans hc.2⟩
    rw [hu'] at hp
    simpa only [zero_mul] using (lt_div_iff₀ hc.1).mp hp
  rw [(hf c (Ioo_subset_Icc_self hc)).deriv, h₀, sub_zero, sub_zero, div_one] at hc'
  exact hc' ▸ hgc

end Tridisk.Certificates

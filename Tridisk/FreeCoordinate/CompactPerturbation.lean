import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Uniform one-sided estimates for maxima on a compact set. -/

namespace Tridisk.FreeCoordinate

/-- A bound for a linear perturbation at all maximizers upgrades to an
eventual uniform bound with any strictly larger slope. -/
theorem compact_linear_perturbation_upper {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) {A B C : ℝ} (hBC : B < C) (hA : ∀ z ∈ K, f z ≤ A)
    (hB : ∀ z ∈ K, f z = A → g z ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε →
      ∀ z ∈ K, f z + t * g z ≤ A + t * C := by
  let L : Set X := K ∩ {z | C ≤ g z}
  have hL : IsCompact L := hK.inter_right (isClosed_le continuous_const hg)
  by_cases hn : L.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hL.exists_isMaxOn hn hf.continuousOn
    have hz₀K : z₀ ∈ K := hz₀.1
    have hz₀g : C ≤ g z₀ := hz₀.2
    have hlt : f z₀ < A := lt_of_le_of_ne (hA z₀ hz₀K) fun h =>
      (not_le_of_gt hBC) (hz₀g.trans (hB z₀ hz₀K h))
    obtain ⟨w, hw, hmaxg⟩ := hK.exists_isMaxOn ⟨z₀, hz₀K⟩ hg.continuousOn
    let D : ℝ := |g w - C| + 1
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨(A - f z₀) / D, div_pos (sub_pos.mpr hlt) hD, ?_⟩
    intro t ht htε z hz
    by_cases hzg : C ≤ g z
    · have hzL : z ∈ L := ⟨hz, hzg⟩
      have htD : t * D ≤ A - f z₀ := (le_div_iff₀ hD).mp htε
      have hgD : g z - C ≤ D := by
        dsimp [D]
        have hgmax : g z ≤ g w := hmaxg hz
        linarith only [hgmax, le_abs_self (g w - C)]
      have htg : t * (g z - C) ≤ t * D := mul_le_mul_of_nonneg_left hgD ht
      rw [mul_sub] at htg
      have hfmax : f z ≤ f z₀ := hmax hzL
      linarith only [hfmax, htD, htg]
    · linarith only [hA z hz, mul_le_mul_of_nonneg_left (le_of_not_ge hzg) ht]
  · refine ⟨1, by norm_num, ?_⟩
    intro t ht _ z hz
    have hzg : g z ≤ C := le_of_not_ge (fun h => hn ⟨z, hz, h⟩)
    exact add_le_add (hA z hz) (mul_le_mul_of_nonneg_left hzg ht)

end Tridisk.FreeCoordinate

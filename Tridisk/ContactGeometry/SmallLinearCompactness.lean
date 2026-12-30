import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! The compactness step for small positive linear terms. The hypotheses
separate classification on the zero-linear face from local rigidity. -/

namespace Tridisk.ContactGeometry

open Set

theorem uniform_small_positive {X : Type*} [TopologicalSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U)
    {r f : X → ℝ} (hr : Continuous r) (hf : Continuous f) {g : ℝ}
    (hn : ∀ x ∈ K, 0 ≤ r x)
    (hzero : ∀ x ∈ K, r x = 0 → g ≤ f x → x ∈ U)
    (hlocal : ∀ x ∈ K, x ∈ U → 0 < r x → f x < g) :
    ∃ η > 0, ∀ x ∈ K, 0 < r x → r x ≤ η → f x < g := by
  let B := K ∩ ({x | g ≤ f x} ∩ Uᶜ)
  have hB : IsCompact B := hK.inter_right ((isClosed_le continuous_const hf).inter hU.isClosed_compl)
  by_cases hB' : B.Nonempty
  · obtain ⟨x₀, hx₀, hm⟩ := hB.exists_isMinOn hB' hr.continuousOn
    have hx₀' : 0 < r x₀ := by
      refine lt_of_le_of_ne (hn x₀ hx₀.1) fun hz => ?_
      exact hx₀.2.2 (hzero x₀ hx₀.1 hz.symm hx₀.2.1)
    refine ⟨r x₀ / 2, half_pos hx₀', fun x hx hpos hsmall => ?_⟩
    by_contra! hb
    by_cases hu : x ∈ U
    · exact (not_lt_of_ge hb) (hlocal x hx hu hpos)
    · exact (not_le_of_gt (lt_of_le_of_lt hsmall (half_lt_self hx₀'))) (hm (show x ∈ B from ⟨hx, hb, hu⟩))
  · refine ⟨1, zero_lt_one, fun x hx hpos _ => ?_⟩
    by_contra! hb
    by_cases hu : x ∈ U
    · exact (not_lt_of_ge hb) (hlocal x hx hu hpos)
    · exact hB' ⟨x, hx, hb, hu⟩

end Tridisk.ContactGeometry

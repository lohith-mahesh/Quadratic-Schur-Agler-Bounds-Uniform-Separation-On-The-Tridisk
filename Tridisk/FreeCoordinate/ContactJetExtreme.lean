import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Complex.Norm
import Mathlib.Tactic

/-! Injective contact tests force scalar extremality. Stationarity of the
directional tests is an explicit hypothesis, separate from the rank certificate. -/

namespace Tridisk.FreeCoordinate

open Metric

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

theorem extreme_of_injective_contacts (S : Set E) (p : E) (hp : p ∈ S)
    (V : ι → E →ₗ[ℝ] ℂ) (J : ι → Fin 3 → E →ₗ[ℝ] ℝ)
    (hbound : ∀ x ∈ S, ∀ i, ‖V i x‖ ≤ 1) (hcontact : ∀ i, ‖V i p‖ = 1)
    (hjet : ∀ x ∈ S, ∀ i, V i x = V i p → ∀ j, J i j x = 0)
    (hinj : Function.Injective (fun x : E => (fun i => V i x, fun i j => J i j x))) :
    p ∈ S.extremePoints ℝ := by
  apply mem_extremePoints_iff_left.mpr
  refine ⟨hp, ?_⟩
  intro q hq r hr hpqr
  obtain ⟨a, b, ha, hb, hab, hsum⟩ := hpqr
  have hV (i : ι) : V i q = V i p := by
    have hvsum : a • V i q + b • V i r = V i p := by
      simpa only [map_add, map_smul] using congrArg (V i) hsum
    by_cases heq : V i q = V i r
    · rw [← heq, ← add_smul, hab, one_smul] at hvsum
      exact hvsum
    · have hq' : V i q ∈ closedBall (0 : ℂ) 1 := by
        simpa only [mem_closedBall, dist_zero_right] using hbound q hq i
      have hr' : V i r ∈ closedBall (0 : ℂ) 1 := by
        simpa only [mem_closedBall, dist_zero_right] using hbound r hr i
      have hc := combo_mem_ball_of_ne hq' hr' heq ha hb hab
      rw [hvsum, mem_ball, dist_zero_right, hcontact i] at hc
      exact False.elim ((lt_irrefl _) hc)
  apply hinj
  refine Prod.ext (funext hV) (funext fun i => funext fun j => ?_)
  change J i j q = J i j p
  rw [hjet q hq i (hV i) j, hjet p hp i rfl j]

end Tridisk.FreeCoordinate

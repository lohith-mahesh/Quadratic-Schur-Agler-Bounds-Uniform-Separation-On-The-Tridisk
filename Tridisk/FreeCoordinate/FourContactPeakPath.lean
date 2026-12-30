import Tridisk.FreeCoordinate.FourContactPeakBoxes
import Tridisk.FreeCoordinate.FourContactAngular
import Tridisk.FreeCoordinate.CayleyAngularSegment

/-! Apply the checked one-dimensional Cayley angular segment separately
in each coordinate of the four peak boxes. -/

namespace Tridisk.FreeCoordinate.FourContact

open Set

noncomputable def angleDifference (u w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => twoAngleDisplacement (u j) (w j)

theorem angularRotate_chart_interpolation (r : Fin 3 → Fin 4) (u w : Fin 3 → ℝ)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    angularRotate (fun j => chart (r j) (u j)) (angleDifference u w) t =
      fun j => chart (r j) (chartAngularSegment (u j) (w j) t) := by
  funext j
  exact (chartAngularSegment_eval (r j) ht).symm

@[simp] theorem chartAngularSegment_one (a b : ℝ) : chartAngularSegment a b 1 = b := by
  simp [chartAngularSegment, Real.tan_arctan]

theorem angleDifference_ne_zero {u w : Fin 3 → ℝ} (h : u ≠ w) :
    angleDifference u w ≠ 0 := by
  intro hz
  apply h
  funext j
  have h' : 2 * (Real.arctan (w j) - Real.arctan (u j)) = 0 := congrFun hz j
  exact Real.arctan_strictMono.injective (by linarith)

end Tridisk.FreeCoordinate.FourContact

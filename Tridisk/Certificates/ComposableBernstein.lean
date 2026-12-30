import Tridisk.Certificates.BernsteinLocalization

/-! Composable checked subdivisions. Explicit coefficient snapshots can be
verified at local splits instead of evaluating an entire tree in one term. -/
namespace Tridisk.Certificates.BernsteinCube

def OutsideWitness (r b : RationalBox) (a : Dense) : Prop :=
  ∀ u : Fin 3 → ℝ, b.ordered → (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
    r.contains (b.image u) ∨ 0 < valueAt a.toCube u

theorem outsideWitness_of_check {r b : RationalBox} {a : Dense} {n : ℕ} {axis : Axis}
    (h : checkOutside r n axis b a = true) : OutsideWitness r b a :=
  fun _ hb hu => checkOutside_sound h hb hu

def splitTable (axis : Axis) (side : Half) (a : Dense) : Dense :=
  Dense.ofCube (axis.transform side.transform a.toCube)

theorem outsideWitness_of_split {r b : RationalBox} {a left right : Dense} {axis : Axis}
    (hl : (splitTable axis .left a).table = left.table)
    (hr : (splitTable axis .right a).table = right.table)
    (hL : OutsideWitness r (b.child axis .left) left)
    (hR : OutsideWitness r (b.child axis .right) right) : OutsideWitness r b a := by
  have step (side : Half)
      (h : OutsideWitness r (b.child axis side) (splitTable axis side a))
      (u : Fin 3 → ℝ) (hb : b.ordered) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
      (hp : match side with | .left => u axis.index ≤ 1 / 2 | .right => 1 / 2 ≤ u axis.index) :
      r.contains (b.image u) ∨ 0 < valueAt a.toCube u := by
    have hv := h (side.point axis u) (RationalBox.child_ordered b axis side hb)
      (Half.point_unit_cube side axis hu (by cases side <;> exact hp))
    rw [RationalBox.child_image, splitTable, Dense.toCube_ofCube, Half.transform_valueAt] at hv
    exact hv.imp_right (fun h => pos_of_mul_pos_right h (by norm_num))
  have hgraph (v w : Dense) (h : v.table = w.table) : v = w := by cases v; cases w; congr
  intro u hb hu
  by_cases h : u axis.index ≤ 1 / 2
  · exact step .left ((hgraph _ _ hl).symm ▸ hL) u hb hu h
  · exact step .right ((hgraph _ _ hr).symm ▸ hR) u hb hu (le_of_lt (not_le.mp h))

end Tridisk.Certificates.BernsteinCube


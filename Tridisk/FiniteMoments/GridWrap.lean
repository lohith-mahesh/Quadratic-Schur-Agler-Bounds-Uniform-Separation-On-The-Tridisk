import Tridisk.FiniteMoments.GridMetric
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cyclic monomial coordinates
The wrap shifts are defined by pullback along one turn of one coordinate; the
only coefficient other than one is on the departing face.
-/

namespace Tridisk.FiniteMoments.Grid

open scoped BigOperators

/-- The box of monomial exponents. -/
abbrev Box (m : ℕ) := Fin 3 → Fin m

variable {m : ℕ} [NeZero m]

/-- Pulling back along the previous lattice point in one coordinate. -/
def previous (i : Fin 3) : Box m ≃ Box m where
  toFun b := Function.update b i (b i - 1)
  invFun b := Function.update b i (b i + 1)
  left_inv b := by
    ext j
    by_cases h : j = i <;> simp [Function.update, h]
  right_inv b := by
    ext j
    by_cases h : j = i <;> simp [Function.update, h]

/-- The box shift with a prescribed complex weight on its wrapped edge. -/
def wrap (w : ℂ) (i : Fin 3) : (Box m → ℂ) →ₗ[ℂ] (Box m → ℂ) where
  toFun x b := (if b i = 0 then w else 1) * x (previous i b)
  map_add' x y := by ext b; simp [mul_add]
  map_smul' c x := by ext b; simp [mul_left_comm]

/-- The part supported on the wrapped edge. -/
def wrapEdge (i : Fin 3) : (Box m → ℂ) →ₗ[ℂ] (Box m → ℂ) :=
  wrap 1 i - wrap 0 i

theorem wrapEdge_apply (i : Fin 3) (x : Box m → ℂ) (b : Box m) :
    wrapEdge i x b = if b i = 0 then x (previous i b) else 0 := by
  by_cases h : b i = 0 <;> simp [wrapEdge, wrap, h]

theorem wrap_split (w : ℂ) (i : Fin 3) (x : Box m → ℂ) :
    wrap w i x = wrap 0 i x + w • wrapEdge i x := by
  ext b
  by_cases h : b i = 0 <;> simp [wrapEdge_apply, wrap, h]

theorem wrapZero_sumNorm_le (i : Fin 3) (x : Box m → ℂ) :
    sumNorm (wrap 0 i x) ≤ sumNorm x := by
  unfold sumNorm
  calc
    ∑ b, ‖wrap 0 i x b‖ ≤ ∑ b, ‖x (previous i b)‖ := by
      apply Finset.sum_le_sum
      intro b _
      by_cases h : b i = 0 <;> simp [wrap, h]
    _ = _ := Fintype.sum_equiv (previous i) _ _ (by simp)

theorem wrapEdge_sumNorm_le (i : Fin 3) (x : Box m → ℂ) :
    sumNorm (wrapEdge i x) ≤ sumNorm x := by
  unfold sumNorm
  calc
    ∑ b, ‖wrapEdge i x b‖ ≤ ∑ b, ‖x (previous i b)‖ := by
      apply Finset.sum_le_sum
      intro b _
      by_cases h : b i = 0 <;> simp [wrapEdge_apply, h]
    _ = _ := Fintype.sum_equiv (previous i) _ _ (by simp)

theorem wrap_commute (w : ℂ) (i j : Fin 3) :
    Commute (wrap (m := m) w i) (wrap w j) := by
  by_cases hij : i = j
  · subst j
    exact Commute.refl _
  apply LinearMap.ext
  intro x
  funext b
  have hi : previous j b i = b i := Function.update_of_ne hij ..
  have hj : previous i b j = b j := Function.update_of_ne (Ne.symm hij) ..
  have hp : previous j (previous i b) = previous i (previous j b) := by
    change Function.update (Function.update b i (b i - 1)) j (previous i b j - 1) =
      Function.update (Function.update b j (b j - 1)) i (previous j b i - 1)
    rw [hi, hj]
    ext k
    by_cases hki : k = i
    · subst k; simp [Function.update_of_ne hij, Function.update_self]
    · by_cases hkj : k = j
      · subst k; simp [Function.update_of_ne hki, Function.update_self]
      · simp [Function.update_of_ne hki, Function.update_of_ne hkj]
  change (if b i = 0 then w else 1) *
      ((if previous i b j = 0 then w else 1) * x (previous j (previous i b))) =
    (if b j = 0 then w else 1) *
      ((if previous j b i = 0 then w else 1) * x (previous i (previous j b)))
  rw [hi, hj, hp, mul_left_comm]

end Tridisk.FiniteMoments.Grid

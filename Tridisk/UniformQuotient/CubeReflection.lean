import Tridisk.UniformQuotient.RayCorner
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The upward shift uses a cyclic permutation with a zero weight at the wrap.
Marked-edge reflection extends to an involutive permutation by fixing unmarked points. -/

namespace Tridisk.Ray

open scoped Matrix BigOperators

def pointUnit (j : Coordinate) : Point := Pi.single j 1

theorem step_eq_add_pointUnit (j : Coordinate) (p : Point) : step j p = p + pointUnit j := by
  funext i
  simp [step, pointUnit, Pi.single_apply]

def cycleStep {M : ℕ} (j : Coordinate) : Equiv.Perm (Cube M) :=
  Equiv.piCongrRight fun i => if i = j then finRotate (M + 1) else Equiv.refl _

theorem cycleStep_point {M : ℕ} {j : Coordinate} {p : Cube M} (h : cubePoint p j < M) :
    cubePoint (cycleStep j p) = step j (cubePoint p) := by
  funext i
  by_cases hi : i = j
  · subst i
    have hn : p j ≠ Fin.last M := fun he => by
      unfold cubePoint at h
      rw [he] at h
      exact (lt_irrefl M) h
    simp [cycleStep, step, Equiv.piCongrRight, cubePoint, Pi.map_apply, coe_finRotate_of_ne_last hn, Fin.val_add_one_of_lt h]
  · simp [cycleStep, step, Equiv.piCongrRight, cubePoint, Pi.map_apply, hi]

noncomputable def edgeFactor {M : ℕ} (w : Point → ℝ) (j : Coordinate) (p : Cube M) : ℝ :=
  if cubePoint p j < M then Real.sqrt (w (step j (cubePoint p))) /
    Real.sqrt (w (cubePoint p)) else 0

theorem translation_pointUnit_apply {M : ℕ} (w : Point → ℝ) (j : Coordinate) (q p : Cube M) :
    translation M w (pointUnit j) q p = if q = cycleStep j p then (edgeFactor w j p : ℂ) else 0 := by
  by_cases h : cubePoint p j < M
  · have he : cubePoint q = cubePoint p + pointUnit j ↔ q = cycleStep j p := by
      rw [← step_eq_add_pointUnit, ← cycleStep_point h]
      exact cubePoint_injective.eq_iff
    by_cases hq : q = cycleStep j p
    · subst q
      simp [translation, weightFactor, edgeFactor, h, cycleStep_point h, step_eq_add_pointUnit]
    · simp [translation, hq, he]
  · have hn : cubePoint q ≠ cubePoint p + pointUnit j := by
      intro he
      have hu := cubePoint_le q j
      rw [he, ← step_eq_add_pointUnit] at hu
      simp [step] at hu
      omega
    simp [translation, hn, edgeFactor, h]

theorem markedBy_before_boundary {n : ℕ} {s : Leaf n} {j k : Coordinate} {p : RayCube n}
    (h : markedBy s j k (cubePoint p)) : cubePoint p j < rayLimit n := by
  have h₀ := exponent_le_rayLimit s j
  unfold exponent at h₀
  have h₁ := h.2.1
  omega

theorem reflectedPoint_le_rayLimit {n : ℕ} (s : Leaf n) (p : Point) (j i : Coordinate) :
    reflectedPoint s p j i ≤ rayLimit n :=
  (Nat.sub_le _ _).trans (exponent_le_rayLimit s i)

noncomputable def reflectMarked {n : ℕ} (j : Coordinate) (p : RayCube n) : RayCube n :=
  @dite _ (marked (n := n) j (cubePoint p)) (Classical.propDecidable _)
    (fun h => cubeOfPoint (reflectedPoint h.choose (cubePoint p) j)
      (reflectedPoint_le_rayLimit h.choose (cubePoint p) j)) (fun _ => p)

theorem reflectMarked_of_markedBy {n : ℕ} {s : Leaf n} {j k : Coordinate} {p : RayCube n}
    (h : markedBy s j k (cubePoint p)) :
    cubePoint (reflectMarked j p) = reflectedPoint s (cubePoint p) j := by
  have hm : marked (n := n) j (cubePoint p) := ⟨s,k,h⟩
  rw [reflectMarked, dif_pos hm, cubePoint_cubeOfPoint]
  obtain ⟨k', h'⟩ := hm.choose_spec
  rw [markedBy_unique_leaf h' h]

theorem reflectMarked_of_not_marked {n : ℕ} {j : Coordinate} {p : RayCube n}
    (h : ¬ marked (n := n) j (cubePoint p)) : reflectMarked j p = p := by
  simp [reflectMarked, h]

theorem reflectMarked_involutive {n : ℕ} (j : Coordinate) :
    Function.Involutive (reflectMarked (n := n) j) := by
  intro p
  by_cases hp : marked (n := n) j (cubePoint p)
  · obtain ⟨s,k,hs⟩ := hp
    have hr := reflectMarked_of_markedBy hs
    obtain ⟨l, hl⟩ := markedBy_reflected hs
    rw [← hr] at hl
    apply cubePoint_injective
    rw [reflectMarked_of_markedBy hl, hr]
    funext i
    have hh := markedBy_step_inBox hs i
    have hq := markedBy_step_inBox hl i
    rw [hr] at hq
    unfold reflectedPoint step at *
    split <;> simp_all <;> omega
  · simp [reflectMarked_of_not_marked hp]

noncomputable def reflectionPerm {n : ℕ} (j : Coordinate) : Equiv.Perm (RayCube n) :=
  ⟨reflectMarked j, reflectMarked j, reflectMarked_involutive j, reflectMarked_involutive j⟩

end Tridisk.Ray


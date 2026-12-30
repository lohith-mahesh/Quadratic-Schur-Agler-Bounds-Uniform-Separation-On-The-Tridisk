import Tridisk.Certificates.BernsteinCube

/-! A positive Bernstein certificate outside a specified rational rectangle.
Cells inside the retained rectangle need not pass the positivity test. -/

namespace Tridisk.Certificates.BernsteinCube

open scoped BigOperators

theorem entry_pos_of_positive {a : Cube} (ha : positive a = true) (i j k : Fin 5) :
    0 < a i j k := by
  unfold positive at ha
  exact of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp ha) i
      (List.mem_finRange i))) j (List.mem_finRange j))) k (List.mem_finRange k))

theorem basis_sum (x : ℝ) : ∑ i : Fin 5, basis x i = 1 := by
  simp [basis, chooseFour, Fin.sum_univ_succ]
  ring

theorem exists_basis_pos (x : ℝ) : ∃ i : Fin 5, 0 < basis x i := by
  by_contra h
  push_neg at h
  have hsum := Finset.sum_nonpos (fun i (_ : i ∈ (Finset.univ : Finset (Fin 5))) => h i)
  rw [basis_sum] at hsum
  norm_num at hsum

theorem value_pos_of_positive {a : Cube} (ha : positive a = true) {x y z : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < value a x y z := by
  obtain ⟨i₀, hi⟩ := exists_basis_pos x
  obtain ⟨j₀, hj⟩ := exists_basis_pos y
  obtain ⟨k₀, hk⟩ := exists_basis_pos z
  have ha' (i j k : Fin 5) : (0 : ℝ) < a i j k := by exact_mod_cast entry_pos_of_positive ha i j k
  have hinner (i j : Fin 5) : 0 < ∑ k, (a i j k : ℝ) * basis z k := by
    exact (mul_pos (ha' i j k₀) hk).trans_le (Finset.single_le_sum
      (fun k (_ : k ∈ Finset.univ) => mul_nonneg (ha' i j k).le (basis_nonneg hz k))
      (Finset.mem_univ k₀))
  have hmid (i : Fin 5) :
      0 < ∑ j, (∑ k, (a i j k : ℝ) * basis z k) * basis y j :=
    (mul_pos (hinner i j₀) hj).trans_le (Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hinner i j).le (basis_nonneg hy j))
      (Finset.mem_univ j₀))
  unfold value
  exact (mul_pos (hmid i₀) hi).trans_le (Finset.single_le_sum
    (fun i (_ : i ∈ Finset.univ) => mul_nonneg (hmid i).le (basis_nonneg hx i))
    (Finset.mem_univ i₀))

def Axis.index : Axis → Fin 3
  | .first => 0
  | .second => 1
  | .third => 2

structure RationalBox where
  lower : Fin 3 → ℚ
  upper : Fin 3 → ℚ

def RationalBox.ordered (b : RationalBox) : Prop := ∀ i, b.lower i ≤ b.upper i

def RationalBox.midpoint (b : RationalBox) (i : Fin 3) : ℚ := (b.lower i + b.upper i) / 2

noncomputable def RationalBox.image (b : RationalBox) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (b.lower i : ℝ) + ((b.upper i : ℝ) - (b.lower i : ℝ)) * u i

def RationalBox.contains (b : RationalBox) (x : Fin 3 → ℝ) : Prop :=
  ∀ i, (b.lower i : ℝ) ≤ x i ∧ x i ≤ (b.upper i : ℝ)

def RationalBox.inside (a b : RationalBox) : Bool :=
  (List.finRange 3).all fun i => decide (b.lower i ≤ a.lower i ∧ a.upper i ≤ b.upper i)

theorem RationalBox.image_contains {a b : RationalBox} (hab : a.inside b = true)
    (ha : a.ordered) {u : Fin 3 → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    b.contains (a.image u) := by
  intro i
  have hab' := of_decide_eq_true ((List.all_eq_true.mp hab) i (List.mem_finRange i))
  have h₁ : (b.lower i : ℝ) ≤ a.lower i := by exact_mod_cast hab'.1
  have h₂ : (a.upper i : ℝ) ≤ b.upper i := by exact_mod_cast hab'.2
  have h₃ : (a.lower i : ℝ) ≤ a.upper i := by exact_mod_cast ha i
  have hm : 0 ≤ (a.upper i : ℝ) - a.lower i := sub_nonneg.mpr h₃
  have hl := mul_nonneg hm (hu i).1
  have hh := mul_le_mul_of_nonneg_left (hu i).2 hm
  constructor <;> unfold RationalBox.image <;> linarith

def RationalBox.unit : RationalBox := ⟨fun _ => 0, fun _ => 1⟩

theorem RationalBox.unit_ordered : RationalBox.unit.ordered := fun _ => by norm_num [unit]

@[simp] theorem RationalBox.unit_image (u : Fin 3 → ℝ) : RationalBox.unit.image u = u := by
  funext i
  simp [unit, image]

inductive Half where
  | left | right

def Half.transform : Half → Line → Line
  | .left => leftLine
  | .right => rightLine

def Half.shift : Half → ℝ
  | .left => 0
  | .right => 1

def Half.coordinate (side : Half) (x : ℝ) : ℝ := 2 * x - side.shift

def Half.point (side : Half) (axis : Axis) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Function.update u axis.index (side.coordinate (u axis.index))

def RationalBox.child (b : RationalBox) (axis : Axis) : Half → RationalBox
  | .left => ⟨b.lower, Function.update b.upper axis.index (b.midpoint axis.index)⟩
  | .right => ⟨Function.update b.lower axis.index (b.midpoint axis.index), b.upper⟩

theorem RationalBox.child_ordered (b : RationalBox) (axis : Axis) (side : Half) (hb : b.ordered) :
    (b.child axis side).ordered := by
  intro i
  by_cases hi : i = axis.index
  · subst i
    have h := hb axis.index
    cases side <;> simp [child, midpoint] <;> linarith
  · cases side <;> simpa [child, Function.update_of_ne hi] using hb i

theorem RationalBox.child_image (b : RationalBox) (axis : Axis) (side : Half) (u : Fin 3 → ℝ) :
    (b.child axis side).image (side.point axis u) = b.image u := by
  funext i
  by_cases hi : i = axis.index
  · subst i
    cases side <;>
      simp [child, image, midpoint, Half.point, Half.coordinate, Half.shift] <;> ring
  · cases side <;> simp [child, image, Half.point, Function.update_of_ne hi]

theorem Half.point_unit_cube (side : Half) (axis : Axis) {u : Fin 3 → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (h : match side with
      | .left => u axis.index ≤ 1 / 2
      | .right => 1 / 2 ≤ u axis.index) :
    ∀ i, side.point axis u i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  by_cases hi : i = axis.index
  · subst i
    have hl := (hu axis.index).1
    have hr := (hu axis.index).2
    cases side <;> simp only [point, Function.update_self, coordinate, shift, Set.mem_Icc] <;>
      exact ⟨by linarith, by linarith⟩
  · simpa [point, Function.update_of_ne hi] using hu i

noncomputable def valueAt (a : Cube) (u : Fin 3 → ℝ) : ℝ := value a (u 0) (u 1) (u 2)

theorem Half.transform_valueAt (side : Half) (axis : Axis) (a : Cube) (u : Fin 3 → ℝ) :
    valueAt (axis.transform side.transform a) (side.point axis u) = 16 * valueAt a u := by
  have hL (x : ℝ) (l : Line) : lineValue (leftLine l) (2 * x - 0) = 16 * lineValue l x := by
    convert lineValue_leftLine l (2 * x) using 1 <;> simp
  have hR (x : ℝ) (l : Line) : lineValue (rightLine l) (2 * x - 1) = 16 * lineValue l x := by
    convert lineValue_rightLine l (2 * x - 1) using 1 <;> ring_nf
  cases axis <;> cases side
  · simpa only [valueAt, Half.point, Half.coordinate, Half.shift, Half.transform, Axis.index,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), Axis.update] using
      (axis_transform .first leftLine a (2 * u 0 - 0) (u 1) (u 2) (u 0) 16 (fun l => hL (u 0) l))
  · simpa only [valueAt, Half.point, Half.coordinate, Half.shift, Half.transform, Axis.index,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), Axis.update] using
      (axis_transform .first rightLine a (2 * u 0 - 1) (u 1) (u 2) (u 0) 16 (fun l => hR (u 0) l))
  · simpa only [valueAt, Half.point, Half.coordinate, Half.shift, Half.transform, Axis.index,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), Axis.update] using
      (axis_transform .second leftLine a (u 0) (2 * u 1 - 0) (u 2) (u 1) 16 (fun l => hL (u 1) l))
  · simpa only [valueAt, Half.point, Half.coordinate, Half.shift, Half.transform, Axis.index,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), Axis.update] using
      (axis_transform .second rightLine a (u 0) (2 * u 1 - 1) (u 2) (u 1) 16 (fun l => hR (u 1) l))
  · simpa only [valueAt, Half.point, Half.coordinate, Half.shift, Half.transform, Axis.index,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Axis.update] using
      (axis_transform .third leftLine a (u 0) (u 1) (2 * u 2 - 0) (u 2) 16 (fun l => hL (u 2) l))
  · simpa only [valueAt, Half.point, Half.coordinate, Half.shift, Half.transform, Axis.index,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Axis.update] using
      (axis_transform .third rightLine a (u 0) (u 1) (2 * u 2 - 1) (u 2) 16 (fun l => hR (u 2) l))

def checkOutside (retained : RationalBox) : ℕ → Axis → RationalBox → Dense → Bool
  | 0, _, b, a => b.inside retained || positive a.toCube
  | n+1, i, b, a => (b.inside retained || positive a.toCube) ||
      (checkOutside retained n i.next (b.child i .left) (Dense.ofCube (i.transform leftLine a.toCube)) &&
       checkOutside retained n i.next (b.child i .right) (Dense.ofCube (i.transform rightLine a.toCube)))

theorem checkOutside_sound {r b : RationalBox} {n : ℕ} {axis : Axis} {a : Dense}
    (h : checkOutside r n axis b a = true) (hb : b.ordered) {u : Fin 3 → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    r.contains (b.image u) ∨ 0 < valueAt a.toCube u := by
  induction n generalizing axis a b u with
  | zero =>
    simp only [checkOutside, Bool.or_eq_true] at h
    exact h.elim (fun h => Or.inl (RationalBox.image_contains h hb hu)) (fun h =>
      Or.inr (value_pos_of_positive h (hu 0) (hu 1) (hu 2)))
  | succ n ih =>
    simp only [checkOutside, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨hL, hR⟩
    · exact Or.inl (RationalBox.image_contains h hb hu)
    · exact Or.inr (value_pos_of_positive h (hu 0) (hu 1) (hu 2))
    have step (side : Half)
        (hp : match side with
          | .left => u axis.index ≤ 1 / 2
          | .right => 1 / 2 ≤ u axis.index)
        (hcheck :
          checkOutside r n axis.next (b.child axis side)
            (Dense.ofCube (axis.transform side.transform a.toCube)) = true) :
        r.contains (b.image u) ∨ 0 < valueAt a.toCube u := by
      have h := ih hcheck (RationalBox.child_ordered b axis side hb) (Half.point_unit_cube side axis hu hp)
      rw [RationalBox.child_image, Dense.toCube_ofCube, Half.transform_valueAt] at h
      exact h.imp_right (fun h => pos_of_mul_pos_right h (by norm_num))
    by_cases hhalf : u axis.index ≤ 1 / 2
    · exact step .left hhalf hL
    · exact step .right (le_of_lt (not_le.mp hhalf)) hR

end Tridisk.Certificates.BernsteinCube

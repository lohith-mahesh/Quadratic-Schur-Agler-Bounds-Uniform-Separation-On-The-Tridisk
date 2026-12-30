import Tridisk.ContactGeometry.AdjointDefect
import Tridisk.ContactGeometry.LocalMomentRecovery

/-! Stable recovery of the equilateral degree-one and degree-two moments
from small defects in the partially defined shift contractions. -/

namespace Tridisk.ContactGeometry

open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem contraction_point (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (z : E) :
    ‖A z‖ ≤ ‖z‖ :=
  (A.le_opNorm z).trans (by simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg z))

omit [CompleteSpace E] in
private theorem pair_sum_bound (u v w : E) {r : ℝ}
    (h₁ : ‖u+v‖ ≤ r) (h₂ : ‖u+w‖ ≤ r) (h₃ : ‖v+w‖ ≤ r) :
    ‖u‖ ≤ (3/2 : ℝ)*r := by
  have head : u = ((1/2 : ℝ) : ℂ) • ((u+v)+(u+w)-(v+w)) := by module
  have h := (norm_sub_le ((u+v)+(u+w)) (v+w)).trans
    (add_le_add_right (norm_add_le (u+v) (u+w)) _)
  conv_lhs => rw [head, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith only [h, h₁, h₂, h₃]

theorem stable_corner_moments (A : Fin 3 → E →L[ℂ] E) (hA : ∀ i, ‖A i‖ ≤ 1)
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hc : ∀ i j, A i (A j x) = A j (A i x))
    {r : ℝ} (hr : 0 ≤ r)
    (hX : ‖∑ i, A i x‖ ≤ 4*r)
    (hXY : ∀ i, ‖A i x - (ContinuousLinearMap.adjoint (A i)) y‖ ≤ 3*r)
    (hXdef : ∀ i, 1-‖A i x‖^2 ≤ 2*r^2)
    (hYdef : ∀ i, 1-‖(ContinuousLinearMap.adjoint (A i)) y‖^2 ≤ 2*r^2) :
    (∀ i, ‖⟪A i x, y⟫_ℂ‖ ≤ 46*r) ∧
      (∀ i, ‖A i (A i x)-y‖ ≤ (9/2 : ℝ)*r) ∧
      (∀ i j, i ≠ j → ‖A i (A j x)+((1/2 : ℝ) : ℂ) • y‖ ≤ 14*r) := by
  let X : Fin 3 → E := fun i => A i x
  let Y : Fin 3 → E := fun i => (ContinuousLinearMap.adjoint (A i)) y
  have hx₁ (i : Fin 3) : ‖X i‖ ≤ 1 := (contraction_point _ (hA i) x).trans_eq hx
  have hh₁ (i : Fin 3) : ‖x-(ContinuousLinearMap.adjoint (A i)) (X i)‖ ≤ (3/2 : ℝ)*r := by
    have h := contraction_forward_defect (A i) (hA i) x
    rw [hx] at h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [h, hXdef i, sq_nonneg r]
  have hh₂ (i : Fin 3) : ‖y-A i (Y i)‖ ≤ (3/2 : ℝ)*r := by
    have h := contraction_adjoint_defect (A i) (hA i) y
    rw [hy] at h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [h, hYdef i, sq_nonneg r]
  have hD (i : Fin 3) : ‖A i (X i)-y‖ ≤ (9/2 : ℝ)*r := by
    have h := norm_add_le (A i (X i-Y i)) (A i (Y i)-y)
    have he : A i (X i-Y i)+(A i (Y i)-y) = A i (X i)-y := by
      rw [map_sub, sub_add_sub_cancel]
    rw [he] at h
    have hrev : ‖A i (Y i)-y‖ ≤ (3/2 : ℝ)*r := by
      rw [norm_sub_rev (A i (Y i)) y]
      exact hh₂ i
    calc
      _ ≤ _ := h
      _ ≤ 3*r+(3/2 : ℝ)*r :=
        add_le_add ((contraction_point _ (hA i) _).trans (hXY i)) hrev
      _ = _ := by ring
  let z := ((1/2 : ℝ) : ℂ) • y
  let u := A 0 (X 1)+z
  let v := A 0 (X 2)+z
  let w := A 1 (X 2)+z
  have hp (i : Fin 3) : ‖A i (∑ j, X j) - (A i (X i)-y)‖ ≤ (17/2 : ℝ)*r :=
    (norm_sub_le _ _).trans (by linarith only [contraction_point (A i) (hA i) (∑ j, X j), hX, hD i])
  have hp₀ : ‖u+v‖ ≤ (17/2 : ℝ)*r := by
    have h := hp 0
    rw [show u+v = A 0 (∑ j, X j) - (A 0 (X 0)-y) by
      simp [u, v, z, Fin.sum_univ_three, map_add]; module]
    exact h
  have hp₁ : ‖u+w‖ ≤ (17/2 : ℝ)*r := by
    rw [show u+w = A 1 (∑ j, X j) - (A 1 (X 1)-y) by
      simp [u, w, z, Fin.sum_univ_three, map_add, show A 0 (X 1) = A 1 (X 0) from hc 0 1]; module]
    exact hp 1
  have hp₂ : ‖v+w‖ ≤ (17/2 : ℝ)*r := by
    rw [show v+w = A 2 (∑ j, X j) - (A 2 (X 2)-y) by
      simp [v, w, z, Fin.sum_univ_three, map_add,
        show A 0 (X 2) = A 2 (X 0) from hc 0 2,
        show A 1 (X 2) = A 2 (X 1) from hc 1 2]; module]
    exact hp 2
  have hu : ‖u‖ ≤ 14*r := by linarith only [pair_sum_bound u v w hp₀ hp₁ hp₂, hr]
  have hv : ‖v‖ ≤ 14*r := by
    have h : ‖v+u‖ ≤ (17/2 : ℝ)*r := by simpa [add_comm] using hp₀
    have hb := pair_sum_bound v u w h hp₂ hp₁
    linarith only [hb, hr]
  have hw : ‖w‖ ≤ 14*r := by
    have h₁ : ‖w+u‖ ≤ (17/2 : ℝ)*r := by simpa [add_comm] using hp₁
    have h₂ : ‖w+v‖ ≤ (17/2 : ℝ)*r := by simpa [add_comm] using hp₂
    have hb := pair_sum_bound w u v h₁ h₂ hp₀
    linarith only [hb, hr]
  have hOff (i j : Fin 3) (hij : i ≠ j) : ‖A i (X j)+z‖ ≤ 14*r := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hu
    · exact hv
    · change ‖A (1 : Fin 3) (X 0)+z‖ ≤ 14*r
      rw [show A 1 (X 0) = A 0 (X 1) from hc 1 0]
      exact hu
    · exact (hij rfl).elim
    · exact hw
    · change ‖A (2 : Fin 3) (X 0)+z‖ ≤ 14*r
      rw [show A 2 (X 0) = A 0 (X 2) from hc 2 0]
      exact hv
    · change ‖A (2 : Fin 3) (X 1)+z‖ ≤ 14*r
      rw [show A 2 (X 1) = A 1 (X 2) from hc 2 1]
      exact hw
    · exact (hij rfl).elim
  have hComp (i j : Fin 3) :
      ‖⟪x, X j⟫_ℂ - ⟪X i, A i (X j)⟫_ℂ‖ ≤ (3/2 : ℝ)*r := by
    rw [← (A i).adjoint_inner_left, ← inner_sub_left]
    exact (norm_inner_le_norm _ _ (𝕜 := ℂ)).trans
      ((mul_le_mul_of_nonneg_right (hh₁ i) (norm_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_left (hx₁ j) (show 0 ≤ (3/2 : ℝ)*r by positivity)))
  refine ⟨linearMoment_bound (fun j => ⟪x, X j⟫_ℂ) (fun j => ⟪X j, y⟫_ℂ) ?_ ?_, hD, hOff⟩
  · intro i
    have h : ‖⟪X i, A i (X i)⟫_ℂ - ⟪X i, y⟫_ℂ‖ ≤ (9/2 : ℝ)*r := by
      rw [← inner_sub_right]
      exact (norm_inner_le_norm _ _ (𝕜 := ℂ)).trans
        ((mul_le_mul_of_nonneg_left (hD i) (norm_nonneg _)).trans
          (by simpa using mul_le_mul_of_nonneg_right (hx₁ i) (show 0 ≤ (9/2 : ℝ)*r by positivity)))
    have h' := norm_add_le (⟪x, X i⟫_ℂ - ⟪X i, A i (X i)⟫_ℂ)
      (⟪X i, A i (X i)⟫_ℂ - ⟪X i, y⟫_ℂ)
    rw [sub_add_sub_cancel] at h'
    linarith only [h', hComp i i, h, hr]
  · intro i j hij
    have h : ‖⟪X i, A i (X j)⟫_ℂ + ⟪X i, y⟫_ℂ/2‖ ≤ 14*r := by
      have hb := (norm_inner_le_norm (X i) (A i (X j)+z) (𝕜 := ℂ)).trans
        ((mul_le_mul_of_nonneg_left (hOff i j hij) (norm_nonneg _)).trans
          (by simpa using mul_le_mul_of_nonneg_right (hx₁ i) (show 0 ≤ (14 : ℝ)*r by positivity)))
      have hz : ⟪X i,z⟫_ℂ = ⟪X i,y⟫_ℂ/2 := by
        change ⟪X i, ((1/2 : ℝ) : ℂ) • y⟫_ℂ = _
        rw [inner_smul_right (X i) y (((1/2 : ℝ) : ℂ))]
        push_cast
        ring
      rwa [inner_add_right, hz] at hb
    have hh := norm_add_le (⟪x, X j⟫_ℂ-⟪X i, A i (X j)⟫_ℂ)
      (⟪X i, A i (X j)⟫_ℂ+⟪X i, y⟫_ℂ/2)
    rw [show (⟪x, X j⟫_ℂ-⟪X i, A i (X j)⟫_ℂ) +
        (⟪X i, A i (X j)⟫_ℂ+⟪X i, y⟫_ℂ/2) =
      ⟪x, X j⟫_ℂ+⟪X i, y⟫_ℂ/2 by ring] at hh
    linarith only [hh, hComp i j, h, hr]

end Tridisk.ContactGeometry

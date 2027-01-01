import Tridisk.ContactGeometry.AdjointDefect
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Euclidean aggregation of the coordinatewise corner defects. -/

namespace Tridisk.ContactGeometry

open Finset
open scoped InnerProductSpace

private noncomputable def realVector (f : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm f

private theorem realVector_norm (f : Fin 3 → ℝ) : ‖realVector f‖ = Real.sqrt (∑ i, (f i)^2) := by
  rw [EuclideanSpace.norm_eq]
  simp [realVector, Real.norm_eq_abs, sq_abs]

theorem pooled_real_l2_triangle (f g : Fin 3 → ℝ) :
    Real.sqrt (∑ i, (f i+g i)^2) ≤
      Real.sqrt (∑ i, (f i)^2)+Real.sqrt (∑ i, (g i)^2) := by
  simpa only [← realVector_norm, show realVector (fun i => f i+g i) =
    realVector f+realVector g from rfl] using norm_add_le (realVector f) (realVector g)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Aggregate the three adjoint and diagonal errors before applying the
spectral budget; this retains the joint normalization information. -/
theorem pooled_corner_diagonal_error
    (A : Fin 3 → H →L[ℂ] H) (hA : ∀ i, ‖A i‖ ≤ 1) (x y : H)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    let X := fun i => A i x
    let Y := fun i => (ContinuousLinearMap.adjoint (A i)) y
    Real.sqrt (∑ i, ‖A i (X i)-y‖^2) ≤
      Real.sqrt (∑ i, ‖X i-Y i‖^2) +
      Real.sqrt (6-(∑ i, ‖X i‖^2)-(∑ i, ‖Y i‖^2)) := by
  let X := fun i => A i x
  let Y := fun i => (ContinuousLinearMap.adjoint (A i)) y
  let f := fun i => ‖X i-Y i‖
  let g := fun i => ‖A i (Y i)-y‖
  have h (i : Fin 3) : ‖A i (X i)-y‖ ≤ f i+g i := by
    have hh := norm_add_le (A i (X i-Y i)) (A i (Y i)-y)
    rw [show A i (X i-Y i)+(A i (Y i)-y)=A i (X i)-y by
      rw [map_sub,sub_add_sub_cancel]] at hh
    have hA' := (A i).le_opNorm (X i-Y i)
    exact hh.trans (add_le_add_right
      (hA'.trans (mul_le_of_le_one_left (norm_nonneg _) (hA i))) _)
  have hX (i : Fin 3) : ‖X i‖ ≤ 1 :=
    ((A i).le_opNorm x).trans (by simpa [hx] using hA i)
  have hX' : ∑ i, ‖X i‖^2 ≤ 3 := by
    calc
      _ ≤ ∑ _ : Fin 3, (1 : ℝ) := sum_le_sum fun i _ => by
        simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 (hX i)
      _ = 3 := by simp
  have hg (i : Fin 3) : (g i)^2 ≤ 1-‖Y i‖^2 := by
    have hh := contraction_adjoint_defect (A i) (hA i) y
    rw [hy,one_pow,norm_sub_rev] at hh
    exact hh
  have hg' : ∑ i, (g i)^2 ≤ 6-(∑ i, ‖X i‖^2)-(∑ i, ‖Y i‖^2) := by
    have hh := sum_le_sum (s := univ) (fun i _ => hg i)
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    norm_num at hh
    linarith only [hh,hX']
  calc
    _ ≤ Real.sqrt (∑ i, (f i+g i)^2) := Real.sqrt_le_sqrt
      (sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (h i))
    _ ≤ Real.sqrt (∑ i, (f i)^2)+Real.sqrt (∑ i, (g i)^2) := pooled_real_l2_triangle f g
    _ ≤ _ := add_le_add_left (Real.sqrt_le_sqrt hg') _

omit [CompleteSpace H] in
/-- The three unsigned triangle incidences dominate the three edge
energies, because their difference is the squared norm of the sum. -/
theorem pooled_triangle_incidence (x y z : H) :
    ‖x‖^2+‖y‖^2+‖z‖^2 ≤ ‖x+y‖^2+‖x+z‖^2+‖y+z‖^2 := by
  have hxy := norm_add_sq (𝕜 := ℂ) x y
  have hxz := norm_add_sq (𝕜 := ℂ) x z
  have hyz := norm_add_sq (𝕜 := ℂ) y z
  have hall := norm_add_sq (𝕜 := ℂ) (x+y) z
  change ‖x+y‖^2 = ‖x‖^2+2*(⟪x,y⟫_ℂ).re+‖y‖^2 at hxy
  change ‖x+z‖^2 = ‖x‖^2+2*(⟪x,z⟫_ℂ).re+‖z‖^2 at hxz
  change ‖y+z‖^2 = ‖y‖^2+2*(⟪y,z⟫_ℂ).re+‖z‖^2 at hyz
  change ‖x+y+z‖^2 = ‖x+y‖^2+2*(⟪x+y,z⟫_ℂ).re+‖z‖^2 at hall
  rw [inner_add_left,Complex.add_re] at hall
  linarith only [hxy,hxz,hyz,hall,sq_nonneg ‖x+y+z‖]

omit [CompleteSpace H] in
/-- Aggregate the three mixed errors using the smaller corner row-sum bound. -/
theorem pooled_corner_off_diagonal (X Y : Fin 3 → H)
    (hX : ∀ i, ‖X i‖ ≤ 1) (hY : ∀ i, ‖Y i‖ ≤ 1)
    (hsym : ∀ i j, ⟪Y i,X j⟫_ℂ = ⟪Y j,X i⟫_ℂ) :
    let M := fun i j => ⟪Y i,X j⟫_ℂ
    Real.sqrt (‖M 0 1+1/2‖^2+‖M 0 2+1/2‖^2+‖M 1 2+1/2‖^2) ≤
      Real.sqrt 3 * min ‖∑ i, X i‖ ‖∑ i, Y i‖ +
        Real.sqrt (∑ i, ‖M i i-1‖^2) := by
  let M := fun i j => ⟪Y i,X j⟫_ℂ
  let E := fun i => M i i-1
  let Z := fun i => ∑ j, M i j
  let x := ‖∑ i, X i‖
  let y := ‖∑ i, Y i‖
  let e01 := M 0 1+1/2
  let e02 := M 0 2+1/2
  let e12 := M 1 2+1/2
  have hZX (i : Fin 3) : ‖Z i‖ ≤ x := by
    rw [show Z i = ⟪Y i,∑ j, X j⟫_ℂ by simp [Z,M,inner_sum]]
    exact (norm_inner_le_norm _ _ (𝕜 := ℂ)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hY i))
  have hZY (i : Fin 3) : ‖Z i‖ ≤ y := by
    have h : Z i = ⟪∑ j, Y j,X i⟫_ℂ := by
      simp only [Z,M,sum_inner]
      exact sum_congr rfl fun j _ => hsym i j
    rw [h]
    exact (norm_inner_le_norm _ _ (𝕜 := ℂ)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hX i))
  have hrow (i : Fin 3) : ‖Z i-E i‖ ≤ min x y+‖E i‖ :=
    (norm_sub_le _ _).trans (add_le_add_right (le_min (hZX i) (hZY i)) _)
  have hrow₀ : e01+e02 = Z 0-E 0 := by simp [e01,e02,Z,E,Fin.sum_univ_three]; ring
  have hrow₁ : e01+e12 = Z 1-E 1 := by
    simp [e01,e12,Z,E,Fin.sum_univ_three,M,hsym 1 0]
    ring
  have hrow₂ : e02+e12 = Z 2-E 2 := by
    simp [e02,e12,Z,E,Fin.sum_univ_three,M,hsym 2 0,hsym 2 1]
    ring
  have hinc := pooled_triangle_incidence e01 e02 e12
  rw [hrow₀,hrow₁,hrow₂] at hinc
  have hmin : 0 ≤ min x y := le_min (norm_nonneg _) (norm_nonneg _)
  have hconst : Real.sqrt (∑ _ : Fin 3, (min x y)^2) = Real.sqrt 3 * min x y := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),Real.sqrt_sq hmin]
  change Real.sqrt (‖e01‖^2+‖e02‖^2+‖e12‖^2) ≤
    Real.sqrt 3*min x y+Real.sqrt (∑ i, ‖E i‖^2)
  calc
    _ ≤ Real.sqrt (∑ i, ‖Z i-E i‖^2) :=
      Real.sqrt_le_sqrt (by simpa only [Fin.sum_univ_three] using hinc)
    _ ≤ Real.sqrt (∑ i, (min x y+‖E i‖)^2) := Real.sqrt_le_sqrt
      (sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hrow i))
    _ ≤ _ := by simpa only [hconst] using pooled_real_l2_triangle (fun _ => min x y) (fun i => ‖E i‖)

end Tridisk.ContactGeometry

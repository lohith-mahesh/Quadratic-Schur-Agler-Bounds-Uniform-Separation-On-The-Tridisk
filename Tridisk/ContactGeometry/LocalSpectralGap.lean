import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! The equilateral coefficient matrix splits into its constant direction
and its zero-sum plane. This gives a coercive deficit for the corner. -/

namespace Tridisk.ContactGeometry

open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem re_complex (z : ℂ) : RCLike.re z = z.re := rfl

private theorem sum_inner_re (x : Fin 3 → E) (y : E) :
    (∑ i, (⟪x i, y⟫_ℂ).re) = (⟪∑ i, x i, y⟫_ℂ).re := by
  simp [sum_inner, Complex.re_sum]

theorem center_energy (x : Fin 3 → E) :
    ∑ i, ‖x i - ((1/3 : ℝ) : ℂ) • (∑ j, x j)‖^2 =
      ∑ i, ‖x i‖^2 - (‖∑ j, x j‖^2)/3 := by
  have h (i : Fin 3) :
      (⟪x i, ((1/3 : ℝ) : ℂ) • (∑ j, x j)⟫_ℂ).re =
        (1/3) * (⟪x i, ∑ j, x j⟫_ℂ).re := by
    rw [inner_smul_right, Complex.mul_re]
    simp
  have ht : ‖((1/3 : ℝ) : ℂ) • (∑ j, x j)‖^2 = (‖∑ j, x j‖^2)/9 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    ring
  simp only [norm_sub_sq (𝕜 := ℂ), re_complex, h, ht, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, sum_inner_re, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (⟪∑ j, x j, ∑ j, x j⟫_ℂ).re = ‖∑ j, x j‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
  ring

theorem spectral_deficit (x y : Fin 3 → E) {m : ℝ} (hm : m ≤ 3) :
    let v := ∑ i, x i
    let w := ∑ i, y i
    let D := 3*m - (m * (∑ i, (⟪x i, y i⟫_ℂ).re) - (⟪v, w⟫_ℂ).re)
    (m/2) * (6 - (∑ i, ‖x i‖^2) - (∑ i, ‖y i‖^2) +
        (∑ i, ‖(x i-y i) - ((1/3 : ℝ) : ℂ) • (v-w)‖^2)) +
        ((2*m-3)/6) * (‖v‖^2 + ‖w‖^2) ≤ D := by
  dsimp only
  have he := center_energy (fun i => x i-y i)
  rw [sum_sub_distrib] at he
  rw [he]
  simp only [norm_sub_sq (𝕜 := ℂ), re_complex, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have h :
      0 ≤ ‖∑ i, x i‖^2 + ‖∑ i, y i‖^2 + 2*(⟪∑ i, x i, ∑ i, y i⟫_ℂ).re := by
    have hp := norm_add_sq (𝕜 := ℂ) (∑ i, x i) (∑ i, y i)
    rw [re_complex] at hp
    linarith only [hp, sq_nonneg ‖(∑ i, x i) + (∑ i, y i)‖]
  have hp := mul_nonneg (sub_nonneg.mpr hm) h
  nlinarith only [hp]

omit [InnerProductSpace ℂ E] in
private theorem energy_deficit_component (x : Fin 3 → E) (hx : ∀ i, ‖x i‖ ≤ 1) (i : Fin 3) :
    1-‖x i‖^2 ≤ 3-(∑ j, ‖x j‖^2) := by
  have h (j : Fin 3) : 0 ≤ 1-‖x j‖^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 (hx j)
    linarith only [hh]
  have hs := single_le_sum (s := univ) (f := fun j => 1-‖x j‖^2)
    (fun j _ => h j) (mem_univ i)
  simpa [sum_sub_distrib] using hs

private theorem coercive_scalar_bounds {A B P u v d e q : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : 0 ≤ P) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (ht : (A+B+P)/2 + (u+v)/12 ≤ d)
    (he : P = e-q/3) (hq : q ≤ 2*(u+v)) :
    A ≤ 2*d ∧ B ≤ 2*d ∧ u ≤ 16*d ∧ v ≤ 16*d ∧ e ≤ 9*d := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hb, hp, hu, hv, hd, ht, he, hq]

theorem spectral_deficit_controls (x y : Fin 3 → E)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) {m : ℝ}
    (hm : (7/4 : ℝ) ≤ m) (hm' : m ≤ 3) :
    let v := ∑ i, x i
    let w := ∑ i, y i
    let D := 3*m - (m * (∑ i, (⟪x i, y i⟫_ℂ).re) - (⟪v, w⟫_ℂ).re)
    0 ≤ D ∧ (∀ i, 1-‖x i‖^2 ≤ 2*D) ∧ (∀ i, 1-‖y i‖^2 ≤ 2*D) ∧
      ‖v‖^2 ≤ 16*D ∧ ‖w‖^2 ≤ 16*D ∧ ∑ i, ‖x i-y i‖^2 ≤ 9*D := by
  let v := ∑ i, x i
  let w := ∑ i, y i
  let D := 3*m - (m * (∑ i, (⟪x i, y i⟫_ℂ).re) - (⟪v, w⟫_ℂ).re)
  let P := ∑ i, ‖(x i-y i) - ((1/3 : ℝ) : ℂ) • (v-w)‖^2
  let A := 3-(∑ i, ‖x i‖^2)
  let B := 3-(∑ i, ‖y i‖^2)
  have hp : 0 ≤ P := sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ A :=
    (sub_nonneg.mpr (calc
      (∑ i, ‖x i‖^2) ≤ ∑ _ : Fin 3, (1 : ℝ) := sum_le_sum fun i _ => by
        simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 (hx i)
      _ = 3 := by simp))
  have hb : 0 ≤ B :=
    (sub_nonneg.mpr (calc
      (∑ i, ‖y i‖^2) ≤ ∑ _ : Fin 3, (1 : ℝ) := sum_le_sum fun i _ => by
        simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 (hy i)
      _ = 3 := by simp))
  have hs := spectral_deficit x y hm'
  change (m/2) * (6 - (∑ i, ‖x i‖^2) - (∑ i, ‖y i‖^2) + P) +
    ((2*m-3)/6) * (‖v‖^2 + ‖w‖^2) ≤ D at hs
  rw [show 6 - (∑ i, ‖x i‖^2) - (∑ i, ‖y i‖^2) = A+B by dsimp [A, B]; ring] at hs
  have ht : (A+B+P)/2 + (‖v‖^2+‖w‖^2)/12 ≤ D := by
    have h₁ := mul_nonneg (show 0 ≤ m/2-1/2 by linarith) (show 0 ≤ A+B+P by positivity)
    have h₂ := mul_nonneg (show 0 ≤ (2*m-3)/6-1/12 by linarith)
      (show 0 ≤ ‖v‖^2+‖w‖^2 by positivity)
    nlinarith only [h₁, h₂, hs]
  have hd : 0 ≤ D := le_trans (by positivity) ht
  have hcenter := center_energy (fun i => x i-y i)
  rw [sum_sub_distrib] at hcenter
  change P = (∑ i, ‖x i-y i‖^2) - ‖v-w‖^2/3 at hcenter
  have hpair : ‖v-w‖^2 ≤ 2*(‖v‖^2+‖w‖^2) := by
    linarith only [norm_add_sq (𝕜 := ℂ) v w, norm_sub_sq (𝕜 := ℂ) v w, sq_nonneg ‖v+w‖]
  obtain ⟨hA,hB,hv,hw,hE⟩ := coercive_scalar_bounds ha hb hp
    (sq_nonneg ‖v‖) (sq_nonneg ‖w‖) hd ht hcenter hpair
  exact ⟨hd, fun i => (energy_deficit_component x hx i).trans hA,
    fun i => (energy_deficit_component y hy i).trans hB, hv, hw, hE⟩

end Tridisk.ContactGeometry

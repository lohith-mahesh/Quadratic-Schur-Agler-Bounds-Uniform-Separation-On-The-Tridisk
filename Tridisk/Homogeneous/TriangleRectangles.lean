import Tridisk.Homogeneous.TriangleMassBalance
import Mathlib.Algebra.BigOperators.Fin

/-! Exact rectangle inclusion for the distinguished-side probes. -/

namespace Tridisk

open Set

private theorem triangleMinSide_stronger : (193/600 : ℝ) < triangleMinSide := by
  apply (sq_lt_sq₀ (by norm_num) triangleMinSide_pos.le).mp
  have hh := triangleMinSide_sq_bounds.1
  nlinarith only [hh]

theorem triangleMassTarget_mem {x ε : ℝ} (hx : x ∈ Icc (-12/1000 : ℝ) (6/1000))
    (hε : ε ∈ Icc (0 : ℝ) (35/1000)) :
    triangleMassTarget x ε ∈ Icc (221/1000 : ℝ) (468/1000) := by
  have hβ : 11 < triangleBeta ∧ triangleBeta < 1122/100 := by
    unfold triangleBeta
    constructor <;> linarith [sqrtThirteen_bounds.1, sqrtThirteen_bounds.2]
  constructor
  · have hxabs : |x| ≤ 12/1000 := abs_le.mpr ⟨by linarith [hx.1], hx.2.trans (by norm_num)⟩
    have hsq : x ^ 2 ≤ (12/1000 : ℝ) ^ 2 := by
      rw [← sq_abs x]
      exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hxabs
    have hm := mul_le_mul hx.2 hβ.2.le (by linarith [hβ.1]) (by norm_num : (0 : ℝ) ≤ 6/1000)
    unfold triangleMassTarget
    linarith [hε.1]
  · have hdec : -triangleBeta * x - 128 * x^2 ≤
        -triangleBeta * (-12/1000) - 128 * (-12/1000 : ℝ)^2 := by
      have h := mul_nonneg (show 0 ≤ x + 12/1000 by linarith [hx.1])
        (show 0 ≤ triangleBeta + 128 * (x - 12/1000) by linarith [hx.1, hβ.1])
      nlinarith only [h]
    unfold triangleMassTarget
    linarith [hε.2, hβ.2]

private theorem omit_side_sum (a : Fin 3 → ℝ) (j : Fin 3) :
    (∑ i : Fin 2, a (j.succAbove i)) = (∑ i, a i) - a j := by
  rw [Fin.sum_univ_succAbove _ j]
  ring

/-- All rational domains required by A.2 follow from the three coarse
bounds, the mass normalization and the side identities. -/
theorem triangle_rectangles {a d e : Fin 3 → ℝ}
    (hd : ∀ j, 0 ≤ d j) (he : ∀ j, 0 ≤ e j)
    (hD : ∑ j, d j = 1) (hE : ∑ j, e j = 1) (ha : ∀ j, a j ^ 2 = d j * e j)
    (hS : ∑ j, a j ≤ 1) (hH : ∀ j, triangleMinSide ≤ (∑ i, a i) - 2 * a j) :
    let S := ∑ j, a j
    let ε := 1 - S
    ε ∈ Icc (0 : ℝ) (35/1000) ∧ ∀ j,
      (S - 2 * a j) ∈ Icc (321/1000 : ℝ) (358/1000) ∧
      a j ∈ Icc (321/1000 : ℝ) (340/1000) ∧
      d j ∈ Icc (221/1000 : ℝ) (468/1000) ∧
      (a j - S/3) ∈ Icc (-12/1000 : ℝ) (6/1000) := by
  let S := ∑ i, a i
  have hmin (j : Fin 3) : triangleMinSide ≤ a j := by
    have h := omit_side_sum a j
    rw [Fin.sum_univ_two] at h
    linarith only [h, hH (j.succAbove 0), hH (j.succAbove 1)]
  have hsMin : 3 * triangleMinSide ≤ S := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hmin j)
    simp only [Fin.sum_univ_three] at h
    simp only [S, Fin.sum_univ_three]
    linarith
  refine ⟨⟨by linarith, by linarith [triangleMinSide_stronger]⟩, fun j => ?_⟩
  have ho : 2 * triangleMinSide ≤ S - a j := by
    have h := omit_side_sum a j
    rw [Fin.sum_univ_two] at h
    linarith only [h, hmin (j.succAbove 0), hmin (j.succAbove 1)]
  have hAup : a j ≤ (1 - triangleMinSide) / 2 := by linarith only [hH j, hS]
  have hHup : S - 2 * a j ≤ 1 - 2 * triangleMinSide := by linarith only [hmin j, hS]
  have hmass₁ : triangleMinSide ^ 2 ≤ d j * e j := by
    rw [← ha j]
    exact (sq_le_sq₀ triangleMinSide_pos.le (triangleMinSide_pos.le.trans (hmin j))).mpr (hmin j)
  have hcauchy : (S - a j)^2 ≤ (1 - d j) * (1 - e j) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2))
      (fun i => Real.sqrt (d (j.succAbove i))) (fun i => Real.sqrt (e (j.succAbove i)))
    have ha' (i : Fin 2) : Real.sqrt (d (j.succAbove i)) * Real.sqrt (e (j.succAbove i)) =
        a (j.succAbove i) := by
      rw [← Real.sqrt_mul (hd _), ← ha, Real.sqrt_sq (triangleMinSide_pos.le.trans (hmin _))]
    simp_rw [ha', Real.sq_sqrt (hd _), Real.sq_sqrt (he _), omit_side_sum, hD, hE] at h
    exact h
  have hmass₂ : 4 * triangleMinSide ^ 2 ≤ (1 - d j) * (1 - e j) :=
    (show 4 * triangleMinSide ^ 2 ≤ (S - a j)^2 by
      have h := (sq_le_sq₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) triangleMinSide_pos.le)
        ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) triangleMinSide_pos.le).trans ho)).mpr ho
      nlinarith only [h]).trans hcauchy
  have hdle : d j ≤ 1 := (Finset.single_le_sum (fun k _ => hd k) (Finset.mem_univ j)).trans_eq hD
  have h₁ := mul_le_mul_of_nonneg_left hmass₂ (hd j)
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_left hmass₁ (d j)) (sub_nonneg.mpr hdle)
  have hq : d j ^ 2 - (1 - 3 * triangleMinSide ^ 2) * d j + triangleMinSide ^ 2 ≤ 0 := by
    nlinarith only [h₁, h₂]
  have hj : triangleMinSide ≤ S - 2 * a j := hH j
  have hs : S ≤ 1 := hS
  change (S - 2 * a j) ∈ Icc _ _ ∧ _
  exact ⟨⟨by linarith [hj, triangleMinSide_lower],
      by linarith [hHup, triangleMinSide_lower]⟩,
    ⟨by linarith [hmin j, triangleMinSide_lower], by linarith [hAup, triangleMinSide_lower]⟩,
    triangleMass_bounds (hd j) hq,
    ⟨by linarith [hmin j, hs, triangleMinSide_stronger], by linarith [hj, hs, triangleMinSide_stronger]⟩⟩

end Tridisk

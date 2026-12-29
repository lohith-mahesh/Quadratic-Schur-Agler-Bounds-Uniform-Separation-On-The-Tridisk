import Tridisk.Foundations.Constants
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The quantitative slack step in §3: the three one-sided probe bounds
force equality of the two mass distributions and all triangle sides. -/

namespace Tridisk

open scoped BigOperators

noncomputable def triangleBeta : ℝ := 4 + 2 * Real.sqrt 13

noncomputable def triangleMassTarget (x ε : ℝ) : ℝ :=
  1/3 + ε/32 - triangleBeta * x - 128 * x ^ 2

private def vector (a : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm a

private theorem vector_norm_sq (a : Fin 3 → ℝ) : ‖vector a‖ ^ 2 = ∑ j, a j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
  · simp [vector, Real.norm_eq_abs, sq_abs]
  · positivity

private theorem vector_norm_le_sum (a : Fin 3 → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ‖vector a‖ ≤ ∑ j, a j := by
  have hn : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  apply (sq_le_sq₀ (norm_nonneg _) hn).mp
  rw [vector_norm_sq, pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => ha k) hj) (ha j)

private theorem norm_ones_eq : ‖vector 1‖ = Real.sqrt 3 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [vector, Fin.sum_univ_three]

/-- At the squared-mass threshold, the scalar probe constraints leave only
the balanced side and mass vectors. No derivative or geometric certificate
is assumed inside the algebraic proof. -/
theorem balanced_triangle_masses {d e a : Fin 3 → ℝ} {ε : ℝ}
    (hd : ∀ j, 221 / 1000 ≤ d j) (hD : ∑ j, d j = 1) (hE : ∑ j, e j = 1)
    (ha : ∀ j, a j ^ 2 = d j * e j) (hS : ∑ j, a j = 1 - ε)
    (hε : 0 ≤ ε) (hε' : ε ≤ 35 / 1000)
    (hprobe : ∀ j, d j ≤ triangleMassTarget (a j - (1 - ε) / 3) ε) :
    ε = 0 ∧ ∀ j, a j = 1/3 ∧ d j = 1/3 ∧ e j = 1/3 := by
  let x (j : Fin 3) := a j - (1 - ε) / 3
  let s (j : Fin 3) := triangleMassTarget (x j) ε - d j
  let q (j : Fin 3) := 128 * x j ^ 2 + s j
  have hs (j : Fin 3) : 0 ≤ s j := sub_nonneg.mpr (hprobe j)
  have hq (j : Fin 3) : 0 ≤ q j := add_nonneg (by positivity) (hs j)
  have hX : ∑ j, x j = 0 := by
    simp only [x, Finset.sum_sub_distrib, hS, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat]
    ring
  have hSS (j : Fin 3) : q j = 1/3 + ε/32 - triangleBeta * x j - d j := by
    dsimp [q, s, triangleMassTarget]
    ring
  have hQ : ∑ j, q j = 3 * ε / 32 := by
    simp only [hSS, Finset.sum_sub_distrib, ← Finset.mul_sum, hX, hD, mul_zero, sub_zero,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    ring
  have hxSq : (∑ j, x j ^ 2) ≤ 3 * ε / 4096 := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      show 128 * x j ^ 2 ≤ q j from le_add_of_nonneg_right (hs j))
    rw [← Finset.mul_sum, hQ] at hh
    linarith
  have hMass (j : Fin 3) : (d j - a j) ^ 2 / d j = d j - 2 * a j + e j := by
    have hj : 0 < d j := (by norm_num : (0 : ℝ) < 221 / 1000).trans_le (hd j)
    apply (div_eq_iff hj.ne').mpr
    linear_combination ha j
  have hMassSum : ∑ j, (d j - a j) ^ 2 / d j = 2 * ε := by
    simp only [hMass, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hD, hE, hS]
    ring
  have hzero : ε = 0 := by
    by_cases hn : ε = 0
    · exact hn
    exfalso
    have he : 0 < ε := lt_of_le_of_ne hε (Ne.symm hn)
    let w := Real.sqrt ε
    have hw : w ^ 2 = ε := Real.sq_sqrt hε
    have hw0 : 0 < w := Real.sqrt_pos.mpr he
    have hwcap : w ≤ 3 / 16 := by
      apply (sq_le_sq₀ hw0.le (by norm_num)).mp
      rw [hw]
      linarith
    have hβ : 0 ≤ triangleBeta + 1 := by unfold triangleBeta; positivity
    have hβcap : triangleBeta + 1 ≤ 13 := by
      unfold triangleBeta
      linarith [sqrtThirteen_bounds.2]
    have hn1 : ‖(vector (1 : Fin 3 → ℝ))‖ ≤ 7 / 4 := by
      rw [norm_ones_eq]
      exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hxn : ‖vector x‖ ≤ ((7 / 4 : ℝ) / 64) * w := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [vector_norm_sq, mul_pow, hw]
      nlinarith
    have hv (j : Fin 3) : d j - a j = 35 * ε / 96 - ((triangleBeta + 1) * x j + q j) := by
      have h := hSS j
      dsimp [x] at h ⊢
      linarith
    have heq : vector (fun j => d j - a j) =
        (35 * ε / 96) • vector 1 - ((triangleBeta + 1) • vector x + vector q) := by
      ext j
      change d j - a j = 35 * ε / 96 * 1 - ((triangleBeta + 1) * x j + q j)
      rw [mul_one]
      exact hv j
    have hnorm : ‖vector (fun j => d j - a j)‖ < w / 2 := by
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_left hn1
        (show 0 ≤ (35 : ℝ) * ε / 96 by positivity)
      have h2 := mul_le_mul hβcap hxn (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 13)
      have h3 := (vector_norm_le_sum q hq).trans_eq hQ
      calc
        _ ≤ ‖(35 * ε / 96) • vector (1 : Fin 3 → ℝ)‖ +
            ‖((triangleBeta + 1) • vector x + vector q)‖ := norm_sub_le _ _
        _ ≤ (35 * ε / 96) * ‖vector (1 : Fin 3 → ℝ)‖ +
            ((triangleBeta + 1) * ‖vector x‖ + ‖vector q‖) := by
          simp only [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (show 0 ≤ 35 * ε / 96 by positivity), abs_of_nonneg hβ]
          have htri := norm_add_le ((triangleBeta + 1) • vector x) (vector q)
          have htri' : ‖(triangleBeta + 1) • vector x + vector q‖ ≤
              (triangleBeta + 1) * ‖vector x‖ + ‖vector q‖ := by
            simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ] using htri
          exact add_le_add_left htri' _
        _ ≤ (35 * ε / 96) * (7/4) + (13 * (((7/4 : ℝ)/64) * w) + 3*ε/32) :=
          add_le_add h1 (add_le_add h2 h3)
        _ < _ := by
          have hsmall : ε ≤ (3/16) * w := by
            rw [← hw, pow_two]
            exact mul_le_mul_of_nonneg_right hwcap hw0.le
          nlinarith only [hsmall, hw0]
    have hSq : (∑ j, (d j - a j)^2) < ε / 4 := by
      have hh := (sq_lt_sq₀ (norm_nonneg (vector (fun j => d j - a j)))
        (by positivity : 0 ≤ w/2)).mpr hnorm
      rw [vector_norm_sq, div_pow, hw] at hh
      norm_num at hh ⊢
      exact hh
    have hupper : (∑ j, (d j - a j)^2 / d j) ≤ (1000/221 : ℝ) * ∑ j, (d j - a j)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hj := hd j
      have hj' : 0 < d j := by linarith
      apply (div_le_iff₀ hj').2
      have hn := mul_nonneg (show 0 ≤ d j - 221 / 1000 from sub_nonneg.mpr hj)
        (sq_nonneg (d j - a j))
      nlinarith only [hn]
    have hh := hupper.trans_lt (mul_lt_mul_of_pos_left hSq (by norm_num : (0 : ℝ) < 1000/221))
    rw [hMassSum] at hh
    linarith
  refine ⟨hzero, fun j => ?_⟩
  have hxj : x j = 0 := by
    have hu : ∑ i, x i ^ 2 ≤ 0 := by simpa [hzero] using hxSq
    have hnon := Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
    nlinarith only [hnon.trans hu, sq_nonneg (x j)]
  have hqj : q j = 0 := by
    apply le_antisymm ?_ (hq j)
    exact (Finset.single_le_sum (fun k _ => hq k) (Finset.mem_univ j)).trans
      (by simp [hQ, hzero])
  have haj : a j = 1/3 := by dsimp [x] at hxj; linarith
  have hdj : d j = 1/3 := by have := hSS j; rw [hqj, hzero, hxj] at this; linarith
  refine ⟨haj, hdj, ?_⟩
  have h := ha j
  rw [haj, hdj] at h
  nlinarith

end Tridisk

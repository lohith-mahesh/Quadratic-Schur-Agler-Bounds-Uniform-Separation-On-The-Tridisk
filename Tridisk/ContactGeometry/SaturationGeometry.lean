import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact arithmetic for the circumcircle and one-coordinate perturbation
in the saturated face estimate. -/

namespace Tridisk.ContactGeometry

open Complex
open scoped ComplexConjugate

private theorem norm_sq_coordinates (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]

/-- The oriented area determinant, with the factor of two omitted. -/
def circumcircleDet (z₀ z₁ z₂ : ℂ) : ℝ :=
  (z₁.re - z₀.re) * (z₂.im - z₀.im) - (z₂.re - z₀.re) * (z₁.im - z₀.im)

/-- A proper triangle of complex points has an equidistant center. -/
theorem exists_circumcircle_of_det_ne_zero (z₀ z₁ z₂ : ℂ)
    (h : circumcircleDet z₀ z₁ z₂ ≠ 0) :
    ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧ ‖z₀-c‖ = R ∧ ‖z₁-c‖ = R ∧ ‖z₂-c‖ = R := by
  let a₁ := z₁.re-z₀.re
  let a₂ := z₂.re-z₀.re
  let b₁ := z₁.im-z₀.im
  let b₂ := z₂.im-z₀.im
  let d₁ := (‖z₁‖^2-‖z₀‖^2)/2
  let d₂ := (‖z₂‖^2-‖z₀‖^2)/2
  let D := a₁*b₂-a₂*b₁
  have hD : D ≠ 0 := h
  let x := (d₁*b₂-d₂*b₁)/D
  let y := (a₁*d₂-a₂*d₁)/D
  let c : ℂ := ⟨x,y⟩
  have h₁ : a₁*x+b₁*y=d₁ := by dsimp [x,y]; field_simp [hD]; dsimp [D]; ring
  have h₂ : a₂*x+b₂*y=d₂ := by dsimp [x,y]; field_simp [hD]; dsimp [D]; ring
  have hd₁ : ‖z₁-c‖ = ‖z₀-c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sq_coordinates, Complex.sub_re, Complex.sub_im]
    dsimp [a₁,b₁,d₁] at h₁
    simp only [norm_sq_coordinates] at h₁
    change (z₁.re-x)^2+(z₁.im-y)^2=(z₀.re-x)^2+(z₀.im-y)^2
    linear_combination -2*h₁
  have hd₂ : ‖z₂-c‖ = ‖z₀-c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sq_coordinates, Complex.sub_re, Complex.sub_im]
    dsimp [a₂,b₂,d₂] at h₂
    simp only [norm_sq_coordinates] at h₂
    change (z₂.re-x)^2+(z₂.im-y)^2=(z₀.re-x)^2+(z₀.im-y)^2
    linear_combination -2*h₂
  refine ⟨c, ‖z₀-c‖, norm_pos_iff.mpr ?_, rfl, hd₁, hd₂⟩
  intro h0
  have h1 : z₁-c = 0 := norm_eq_zero.mp (by simp [hd₁,h0])
  have e : z₁ = z₀ := (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h0).symm
  simp [circumcircleDet, e] at h

/-- When the weighted mean is zero, a vanishing area determinant makes
every pairwise imaginary pairing vanish. -/
theorem im_pair_eq_zero_of_weighted_det_zero (z : Fin 3 → ℂ) (w : Fin 3 → ℝ)
    (hw : ∑ i, w i = 1) (hm : ∑ i, (w i : ℂ) * z i = 0)
    (hD : circumcircleDet (z 0) (z 1) (z 2) = 0) :
    ∀ i j, (z i * conj (z j)).im = 0 := by
  have hr := congrArg Complex.re hm
  have hi := congrArg Complex.im hm
  simp only [Fin.sum_univ_three, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
    Complex.zero_im, zero_mul, sub_zero, add_zero] at hr hi
  simp only [Fin.sum_univ_three] at hw
  unfold circumcircleDet at hD
  have h01 : (z 0).re * (z 1).im - (z 1).re * (z 0).im = 0 := by
    linear_combination
      w 2*hD + ((z 1).im-(z 0).im)*hr + ((z 0).re-(z 1).re)*hi -
      ((z 0).re*(z 1).im-(z 1).re*(z 0).im)*hw
  have h02 : (z 0).re * (z 2).im - (z 2).re * (z 0).im = 0 := by
    linear_combination
      -(w 1)*hD + ((z 2).im-(z 0).im)*hr + ((z 0).re-(z 2).re)*hi -
      ((z 0).re*(z 2).im-(z 2).re*(z 0).im)*hw
  have h12 : (z 1).re * (z 2).im - (z 2).re * (z 1).im = 0 := by
    linear_combination hD + h02 - h01
  intro i j
  fin_cases i <;> fin_cases j
  · rw [Complex.mul_conj, Complex.ofReal_im]
  · change (z 0 * conj (z 1)).im = 0
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination -h01
  · change (z 0 * conj (z 2)).im = 0
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination -h02
  · change (z 1 * conj (z 0)).im = 0
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination h01
  · rw [Complex.mul_conj, Complex.ofReal_im]
  · change (z 1 * conj (z 2)).im = 0
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination -h12
  · change (z 2 * conj (z 0)).im = 0
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination h02
  · change (z 2 * conj (z 1)).im = 0
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination h12
  · rw [Complex.mul_conj, Complex.ofReal_im]

/-- Exact arithmetic contradiction for the large Takagi value after rotating
one coordinate. No monotonicity estimate for rational functions is needed. -/
theorem saturation_perturbation_contradiction (r b : ℝ)
    (hr : 19 / 20 ≤ r) (hlo : 49 / 500 ≤ b) (hhi : b ≤ 1 / 19 + 1 / 10)
    (hc : r * (1 - b ^ 2 - 4 * (1 / 10) ^ 2) ≤ 1 - b) : False := by
  have hB : 0 ≤ 1 - b ^ 2 - 4 * (1 / 10) ^ 2 := by
    have hd : b ^ 2 ≤ (1 / 19 + 1 / 10 : ℝ) ^ 2 :=
      (sq_le_sq₀ (by linarith) (by norm_num)).mpr hhi
    linarith
  have h1 := (mul_le_mul_of_nonneg_right hr hB).trans hc
  have h2 : 0 ≤ (b - 49 / 500) * (1 - (19 / 20) * (b + 49 / 500)) :=
    mul_nonneg (sub_nonneg.mpr hlo) (by linarith)
  nlinarith only [h1, h2]

end Tridisk.ContactGeometry

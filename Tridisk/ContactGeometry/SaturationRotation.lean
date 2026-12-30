import Tridisk.ContactGeometry.SaturationGeometry

/-! A short opposite pair of one-coordinate rotations increases a small
linear value while leaving a controlled weighted displacement. -/

namespace Tridisk.ContactGeometry

open Complex
open scoped ComplexConjugate

private theorem norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]

private theorem norm_sq_add_pair (s p q : ℂ) :
    ‖s+p‖^2+‖s+q‖^2 =
      2*‖s‖^2 + ‖p‖^2 + ‖q‖^2 + 2*(conj s*(p+q)).re := by
  simp only [norm_sq_re_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- For a coordinate of weight at least one third, one of two rotations
with weighted step length one tenth increases the modulus to at least
49/500. -/
theorem exists_saturation_rotation (s z : ℂ) (w : ℝ) (hz : ‖z‖ = 1)
    (hw : 1 / 3 ≤ w) (hs : ‖s‖ ≤ 1 / 19) :
    ∃ ρ : ℂ, ‖ρ‖ = 1 ∧ w*‖ρ-1‖ = 1 / 10 ∧
      49 / 500 ≤ ‖s + (w : ℂ)*z*(ρ-1)‖ ∧
      ‖s + (w : ℂ)*z*(ρ-1)‖ ≤ 1 / 19 + 1 / 10 := by
  let t : ℝ := 1 / 10
  have hw0 : 0 < w := by linarith
  let x := 1 - t^2/(2*w^2)
  have hx1 : x ≤ 1 := by dsimp [x]; exact sub_le_self _ (by positivity)
  have hx0 : -1 ≤ x := by
    have hx : t ^ 2 / (2 * w ^ 2) ≤ 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hb := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/3) hw0.le).mpr hw
      dsimp [t]
      linarith
    dsimp [x]
    linarith
  let y := Real.sqrt (1-x^2)
  have hxy : x^2+y^2=1 := by
    have hx : x^2 ≤ 1 := by
      have hA : |x| ≤ (1:ℝ) := abs_le.mpr ⟨hx0,hx1⟩
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg x) zero_le_one).mpr hA
    dsimp [y]
    rw [Real.sq_sqrt (sub_nonneg.mpr hx)]
    ring
  let ρ : ℂ := ⟨x,y⟩
  have hn : ‖ρ‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_sq_re_im, one_pow]
    exact hxy
  have hn' : ‖conj ρ‖ = 1 := by simpa using hn
  have hE : 2 * w^2 * (1-x) = t^2 := by
    dsimp [x]
    field_simp [hw0.ne']
  have he : w * ‖ρ - 1‖ = t := by
    apply (sq_eq_sq₀ (mul_nonneg hw0.le (norm_nonneg _)) (by norm_num [t])).mp
    rw [mul_pow, norm_sq_re_im]
    change w^2 * ((x-1)^2 + (y-0)^2) = t^2
    linear_combination hE + w^2*hxy
  have he' : w * ‖conj ρ - 1‖ = t := by
    rw [← show conj (ρ-1) = conj ρ - 1 by simp, Complex.norm_conj, he]
  let δ (r : ℂ) := (w : ℂ)*z*(r-1)
  have hnormδ (r : ℂ) (hr : w * ‖r-1‖ = t) : ‖δ r‖ = t := by
    simpa [δ, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0] using hr
  have hδ : δ ρ + δ (conj ρ) = ((-(t^2/w) : ℝ) : ℂ)*z := by
    have hsum : (ρ - 1) + (conj ρ - 1) = ((2*(x-1) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [ρ, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re] <;> ring
    have hco : w*(2*(x-1)) = -(t^2/w) := by
      apply mul_right_cancel₀ hw0.ne'
      rw [← neg_div, div_mul_cancel₀ _ hw0.ne']
      linear_combination -hE
    calc
      _ = (w : ℂ)*z*((ρ-1)+(conj ρ-1)) := by dsimp [δ]; ring
      _ = ((w*(2*(x-1)) : ℝ) : ℂ)*z := by rw [hsum]; push_cast; ring
      _ = _ := by rw [hco]
  have hpair : 2*(‖s‖^2+t^2-3*‖s‖*t^2) ≤ ‖s+δ ρ‖^2+‖s+δ (conj ρ)‖^2 := by
    rw [norm_sq_add_pair, hnormδ ρ he, hnormδ (conj ρ) he', hδ]
    have hc : (conj s * z).re ≤ ‖s‖ := by
      simpa [norm_mul, hz] using Complex.re_le_norm (conj s * z)
    have hp : t^2/w ≤ 3*t^2 := by
      apply (div_le_iff₀ hw0).mpr
      have he := mul_le_mul_of_nonneg_left hw (show 0 ≤ 3*t^2 by positivity)
      nlinarith only [he]
    have h1 := mul_le_mul_of_nonneg_left hc (div_nonneg (sq_nonneg t) hw0.le)
    have h2 := mul_le_mul_of_nonneg_right hp (norm_nonneg s)
    rw [show conj s * (↑(-(t^2/w) : ℝ) * z) = ↑(-(t^2/w) : ℝ) * (conj s*z) by ring]
    rw [show ((↑(-(t^2/w) : ℝ):ℂ)*(conj s*z)).re =
      -(t^2/w)*(conj s*z).re by
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]]
    nlinarith only [h1,h2]
  have hex : 49 / 500 ≤ ‖s+δ ρ‖ ∨ 49 / 500 ≤ ‖s+δ (conj ρ)‖ := by
    by_cases ha : 49/500≤‖s+δ ρ‖
    · exact Or.inl ha
    by_cases hb : 49/500≤‖s+δ (conj ρ)‖
    · exact Or.inr hb
    exfalso
    have h₁ := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 49/500)).mpr (lt_of_not_ge ha)
    have h₂ := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 49/500)).mpr (lt_of_not_ge hb)
    have h₃ := sq_nonneg (‖s‖ - 3*t^2/2)
    norm_num [t] at hpair h₃
    nlinarith only [h₁,h₂,h₃,hpair]
  have hh (r : ℂ) (hr : w * ‖r-1‖ = t) : ‖s+δ r‖ ≤ 1/19+1/10 := by
    refine (norm_add_le _ _).trans ?_
    rw [hnormδ r hr]
    exact add_le_add_right hs _
  rcases hex with H | H
  · exact ⟨ρ,hn,he,H,hh ρ he⟩
  · exact ⟨conj ρ,hn',he',H,hh (conj ρ) he'⟩

end Tridisk.ContactGeometry

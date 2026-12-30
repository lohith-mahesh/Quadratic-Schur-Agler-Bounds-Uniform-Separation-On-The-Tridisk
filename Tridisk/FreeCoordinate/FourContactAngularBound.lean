import Tridisk.FreeCoordinate.FourContactAngularBudget

/-! Transfer angular curvature through the certified coefficient error. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped BigOperators ComplexConjugate

private theorem norm_product_difference (a b c d : ℂ) :
    ‖a*b-c*d‖ ≤ ‖a-c‖*‖b‖ + ‖c‖*‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  exact (norm_add_le _ _).trans_eq (by simp [norm_mul])

theorem angularSecond_perturbation (p : Fin 3 → ℂ) (v : Fin 3 → ℝ)
    (hp : ∀ j, ‖p j‖ = 1) :
    angularSecond exactCoefficient p v ≤ angularSecond scaledBaseCoefficient p v +
      (64 / 10 ^ 15 : ℝ) * ∑ j, (v j)^2 := by
  let C := exactCoefficient
  let B := scaledBaseCoefficient
  let R := angularSize v
  let δ : ℝ := 1 / 10 ^ 15
  let q (n : ℕ) := angularJetCurve C p v n 0
  let b (n : ℕ) := angularJetCurve B p v n 0
  have hR : 0 ≤ R := angularSize_nonneg v
  have hb0 : coefficientL1 B ≤ 2 := scaledBase_L1_le.trans (by norm_num)
  have hb1 : ∀ n, ‖b n‖ ≤ 2 * (2*R)^n := fun n =>
    (angularJetCurve_norm B p v hp n).trans
      (mul_le_mul_of_nonneg_right hb0 (by positivity))
  have hq1 : ∀ n, ‖q n‖ ≤ 2 * (2*R)^n := fun n =>
    (angularJetCurve_norm C p v hp n).trans
      (mul_le_mul_of_nonneg_right exactCoefficient_L1_le (by positivity))
  have he : coefficientL1 (C-B) ≤ δ := scaledBaseCoefficient_error.le
  have hd : ∀ n, ‖q n - b n‖ ≤ δ * (2*R)^n := by
    intro n
    dsimp only [q,b]
    rw [angularJetCurve_sub]
    exact (angularJetCurve_norm _ p v hp n).trans (mul_le_mul_of_nonneg_right he (by positivity))
  have h₁ := norm_product_difference (conj (q 1)) (q 1) (conj (b 1)) (b 1)
  simp only [← map_sub, Complex.norm_conj] at h₁
  have h₂ := norm_product_difference (conj (q 0)) (q 2) (conj (b 0)) (b 2)
  simp only [← map_sub, Complex.norm_conj] at h₂
  have h11 := mul_le_mul (hd 1) (hq1 1) (norm_nonneg _) (by positivity)
  have h12 := mul_le_mul (hb1 1) (hd 1) (norm_nonneg _) (by positivity)
  have h21 := mul_le_mul (hd 0) (hq1 2) (norm_nonneg _) (by positivity)
  have h22 := mul_le_mul (hb1 0) (hd 2) (norm_nonneg _) (by positivity)
  have h := (norm_add_le (conj (q 1) * q 1 - conj (b 1) * b 1)
    (conj (q 0) * q 2 - conj (b 0) * b 2)).trans (add_le_add h₁ h₂)
  have hRe := (Complex.re_le_norm _).trans h
  simp only [Complex.add_re, Complex.sub_re] at hRe
  change 2 * (conj (q 1) * q 1 + conj (q 0) * q 2).re ≤
    2 * (conj (b 1) * b 1 + conj (b 0) * b 2).re + (64 / 10 ^ 15 : ℝ) * ∑ j, (v j)^2
  rw [← angularSize_sq]
  rw [show (64 / 10 ^ 15 : ℝ) = 64 * δ by dsimp only [δ]; ring]
  change _ ≤ _ + (64 * δ) * R^2
  simp only [Complex.add_re] at *
  have hm := hRe.trans (add_le_add (add_le_add h11 h12) (add_le_add h21 h22))
  rw [show δ * (2 * R)^1 * (2 * (2 * R)^1) +
      2 * (2 * R)^1 * (δ * (2 * R)^1) +
      (δ * (2 * R)^0 * (2 * (2 * R)^2) + 2 * (2 * R)^0 * (δ * (2 * R)^2)) =
      32 * δ * R^2 by ring] at hm
  linarith only [hm]

theorem angularSecond_scaled_base (p : Fin 3 → ℂ) (v : Fin 3 → ℝ) :
    angularSecond scaledBaseCoefficient p v = baselineScale ^ 2 * angularSecond baseCoefficient p v := by
  have h (m : Fin 10) : complexCoefficient scaledBaseCoefficient m =
      (baselineScale : ℂ) * complexCoefficient baseCoefficient m := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, complexCoefficient, scaledBaseCoefficient]
  have h' (n : ℕ) : angularJetCurve scaledBaseCoefficient p v n 0 =
      (baselineScale : ℂ) * angularJetCurve baseCoefficient p v n 0 := by
    simp [angularJetCurve, h, Finset.mul_sum, mul_assoc]
  have heq (a b : ℂ) : conj ((baselineScale : ℂ) * a) * ((baselineScale : ℂ) * b) =
      ((baselineScale : ℂ)^2) * (conj a * b) := by
    simp only [map_mul, conj_ofReal]
    ring
  unfold angularSecond
  simp only [h', heq, ← mul_add, ← Complex.ofReal_pow, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  ring

end Tridisk.FreeCoordinate.FourContact

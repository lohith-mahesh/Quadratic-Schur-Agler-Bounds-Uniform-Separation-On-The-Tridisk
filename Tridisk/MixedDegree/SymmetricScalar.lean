import Tridisk.Homogeneous.CertifiedSharpBound
import Tridisk.MixedDegree.SymmetricEnvelope

/-! Torus probes for the permutation-symmetric, zero-constant family. -/

namespace Tridisk

open scoped ENNReal ComplexConjugate

noncomputable def symmetricMixedPolynomial (a b ℓ : ℂ) : Polynomial 3 :=
  quadraticPolynomial (symmetricCoefficients a b) +
    MvPolynomial.C ℓ * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)

theorem eval_symmetricMixedPolynomial (a b ℓ : ℂ) (z : Fin 3 → ℂ) :
    MvPolynomial.eval z (symmetricMixedPolynomial a b ℓ) =
      symmetricQuadratic a b (z 0) (z 1) (z 2) + ℓ * (z 0 + z 1 + z 2) := by
  simp only [symmetricMixedPolynomial, map_add, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, eval_symmetricCoefficients]

noncomputable def scalarNormReal {d : ℕ} (p : Polynomial d) : ℝ :=
  (polydiskNorm p).toReal

theorem ofReal_scalarNormReal {d : ℕ} (p : Polynomial d) :
    ENNReal.ofReal (scalarNormReal p) = polydiskNorm p := by
  apply ENNReal.ofReal_toReal
  rw [polydiskNorm_eq_torusNorm]
  exact (torusNorm_lt_top p).ne

theorem torus_eval_le_scalarNormReal {d : ℕ} (p : Polynomial d) (z : Torus d) :
    ‖MvPolynomial.eval z.val p‖ ≤ scalarNormReal p := by
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
  change _ ≤ ENNReal.ofReal (scalarNormReal p)
  rw [ofReal_scalarNormReal, polydiskNorm_eq_torusNorm]
  exact le_iSup (fun z : Torus d => ENNReal.ofReal ‖MvPolynomial.eval z.val p‖) z

private theorem align_complex (x y : ℂ) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ‖r * x + y‖ = ‖x‖ + ‖y‖ := by
  by_cases hx : x = 0
  · exact ⟨1, norm_one, by simp [hx]⟩
  by_cases hy : y = 0
  · exact ⟨1, norm_one, by simp [hy]⟩
  have hxn := norm_ne_zero_iff.mpr hx
  have hyn := norm_ne_zero_iff.mpr hy
  let r := ((‖x‖ : ℂ) * y) / ((‖y‖ : ℂ) * x)
  have he : r * x + y = (((‖x‖ + ‖y‖) / ‖y‖ : ℝ) : ℂ) * y := by
    dsimp [r]
    push_cast
    field_simp [hx, (Complex.ofReal_ne_zero.mpr hyn)]
    ring
  refine ⟨r, ?_, ?_⟩
  · rw [show r = ((‖x‖ : ℂ) * y) / ((‖y‖ : ℂ) * x) by rfl, norm_div,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y), mul_comm ‖y‖,
      div_self (mul_ne_zero hxn hyn)]
  · rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_mul_cancel₀ _ hyn]

theorem symmetricMixed_scalar_aligned (a b ℓ : ℂ) (z : Torus 3) :
    ‖symmetricQuadratic a b (z.val 0) (z.val 1) (z.val 2)‖ +
      ‖ℓ‖ * ‖z.val 0 + z.val 1 + z.val 2‖ ≤ scalarNormReal (symmetricMixedPolynomial a b ℓ) := by
  let q := symmetricQuadratic a b (z.val 0) (z.val 1) (z.val 2)
  let l := ℓ * (z.val 0 + z.val 1 + z.val 2)
  obtain ⟨r, hr, H⟩ := align_complex q l
  let w : Torus 3 := ⟨fun i => r * z.val i, fun i => by rw [norm_mul, hr, z.property, one_mul]⟩
  have hw := torus_eval_le_scalarNormReal (symmetricMixedPolynomial a b ℓ) w
  have he : MvPolynomial.eval w.val (symmetricMixedPolynomial a b ℓ) = r * (r * q + l) := by
    rw [eval_symmetricMixedPolynomial]
    dsimp [w, q, l, symmetricQuadratic]
    ring
  rw [he, norm_mul, hr, one_mul, H] at hw
  simpa only [q, l, norm_mul] using hw

private theorem symmetric_torus_pairs_norm (x y z : ℂ)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ‖x * y + x * z + y * z‖ = ‖x + y + z‖ := by
  have h (w : ℂ) (hw : ‖w‖ = 1) : w * conj w = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hw]
    norm_num
  have he : x * y + x * z + y * z = (x * y * z) * conj (x + y + z) := by
    rw [map_add, map_add, mul_add, mul_add]
    calc
      _ = y * z * (x * conj x) + x * z * (y * conj y) + x * y * (z * conj z) := by
        rw [h x hx, h y hy, h z hz]
        ring
      _ = _ := by ring
  rw [he, norm_mul, norm_mul, norm_mul, hx, hy, hz, Complex.norm_conj]
  norm_num

theorem symmetricQuadratic_scalar_estimate (a b : ℂ) (z : Torus 3) :
    let k := 3 * ‖a - b‖
    let h := 3 * ‖a + 2 * b‖
    let t := ‖z.val 0 + z.val 1 + z.val 2‖ / 3
    ‖symmetricQuadratic a b (z.val 0) (z.val 1) (z.val 2)‖ ≤
      (h + 2 * k) * t ^ 2 + 2 * k * t := by
  let s := z.val 0 + z.val 1 + z.val 2
  let p := z.val 0 * z.val 1 + z.val 0 * z.val 2 + z.val 1 * z.val 2
  have he : symmetricQuadratic a b (z.val 0) (z.val 1) (z.val 2) =
      a * s ^ 2 - 2 * (a - b) * p := by
    dsimp [s, p, symmetricQuadratic]
    ring
  have hp : ‖p‖ = ‖s‖ := symmetric_torus_pairs_norm _ _ _ (z.property 0) (z.property 1) (z.property 2)
  have ha : 3 * ‖a‖ ≤ ‖a + 2 * b‖ + 2 * ‖a - b‖ := by
    have H := norm_add_le (a + 2*b) (2*(a-b))
    rw [show a + 2*b + 2*(a-b) = 3*a by ring, norm_mul, norm_mul] at H
    norm_num at H
    exact H
  dsimp only
  change ‖_‖ ≤ (3 * ‖a + 2 * b‖ + 2 * (3 * ‖a - b‖)) * (‖s‖ / 3) ^ 2 +
    2 * (3 * ‖a - b‖) * (‖s‖ / 3)
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hp]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖s‖)]

theorem symmetricMixed_scalar_allEqual (a b ℓ : ℂ) :
    3 * ‖a + 2 * b‖ + 3 * ‖ℓ‖ ≤ scalarNormReal (symmetricMixedPolynomial a b ℓ) := by
  let z : Torus 3 := ⟨fun _ => 1, fun _ => norm_one⟩
  have H := symmetricMixed_scalar_aligned a b ℓ z
  have he : symmetricQuadratic a b 1 1 1 = 3 * (a + 2 * b) := by
    unfold symmetricQuadratic
    ring
  change ‖symmetricQuadratic a b 1 1 1‖ + ‖ℓ‖ * ‖(1 : ℂ) + 1 + 1‖ ≤ _ at H
  rw [he, norm_mul, show (1 : ℂ) + 1 + 1 = 3 by norm_num] at H
  norm_num at H
  linarith only [H]

theorem symmetricQuadratic_scalar_sign_probe (a b : ℂ) :
    (8 * (3 * ‖a - b‖) - 3 * ‖a + 2 * b‖) / 9 ≤
      scalarNormReal (quadraticPolynomial (symmetricCoefficients a b)) := by
  let z : Torus 3 := ⟨![1, 1, -1], by intro i; fin_cases i <;> simp⟩
  have H := torus_eval_le_scalarNormReal (quadraticPolynomial (symmetricCoefficients a b)) z
  rw [eval_symmetricCoefficients] at H
  change ‖symmetricQuadratic a b 1 1 (-1)‖ ≤ _ at H
  have he : (8 : ℂ) * (a - b) = 3 * symmetricQuadratic a b 1 1 (-1) - (a + 2 * b) := by
    unfold symmetricQuadratic
    ring
  have hb : 8 * ‖a-b‖ ≤ 3 * ‖symmetricQuadratic a b 1 1 (-1)‖ + ‖a+2*b‖ := by
    have Hb := norm_sub_le (3 * symmetricQuadratic a b 1 1 (-1)) (a + 2 * b)
    rw [← he, norm_mul, norm_mul] at Hb
    norm_num at Hb
    exact Hb
  linarith only [H, hb]


theorem symmetricQuadratic_scalar_lower (a b : ℂ) :
    rho * (3 * ‖a - b‖) ≤ scalarNormReal (quadraticPolynomial (symmetricCoefficients a b)) := by
  have hsym : Matrix.IsSymm (symmetricCoefficients a b) := by
    ext i j
    simp [symmetricCoefficients, eq_comm]
  have H := homogeneous_schurAgler_upper _ hsym
  rw [symmetricPolynomial_schurAgler_eq, ← ofReal_scalarNormReal, ← ENNReal.ofReal_mul gamma_pos.le] at H
  have H' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg gamma_pos.le ENNReal.toReal_nonneg)).1 H
  change 3 * max ‖a + 2 * b‖ ‖a - b‖ ≤ gamma * scalarNormReal _ at H'
  rw [rho, one_div, inv_mul_eq_div]
  apply (div_le_iff₀ gamma_pos).2
  linarith only [H', mul_le_mul_of_nonneg_left (le_max_right ‖a + 2 * b‖ ‖a - b‖)
    (by norm_num : 0 ≤ (3 : ℝ))]

theorem symmetricMixed_scalar_fourth (a b ℓ : ℂ) (hk : 0 < 3 * ‖a-b‖)
    (hh : ‖a+2*b‖ ≤ ‖a-b‖) :
    max (rho * (3 * ‖a-b‖)) ((8 * (3 * ‖a-b‖) - 3 * ‖a+2*b‖) / 9) + (3 * ‖ℓ‖) / 4 ≤
      scalarNormReal (symmetricMixedPolynomial a b ℓ) := by
  let p := quadraticPolynomial (symmetricCoefficients a b)
  let k := 3 * ‖a-b‖
  let h := 3 * ‖a+2*b‖
  let S := scalarNormReal p
  have hS1 : rho * k ≤ S := symmetricQuadratic_scalar_lower a b
  have hS2 : (8 * k - h) / 9 ≤ S := symmetricQuadratic_scalar_sign_probe a b
  obtain ⟨z, hz⟩ := exists_torus_norming_point p
  have he : S = ‖symmetricQuadratic a b (z.val 0) (z.val 1) (z.val 2)‖ := by
    simp only [S, scalarNormReal, polydiskNorm_eq_torusNorm, hz, p, eval_symmetricCoefficients,
      ENNReal.toReal_ofReal (norm_nonneg _)]
  let t := ‖z.val 0 + z.val 1 + z.val 2‖ / 3
  have ht : 1 / 4 < t := by
    have H := symmetricQuadratic_scalar_estimate a b z
    change ‖symmetricQuadratic a b (z.val 0) (z.val 1) (z.val 2)‖ ≤ (h + 2 * k) * t ^ 2 + 2 * k * t at H
    rw [← he] at H
    by_contra! hnot
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have hts : t ^ 2 ≤ 1 / 16 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hnot) (show 0 ≤ 1 / 4 + t by positivity)]
    have hhk : h ≤ k := by dsimp [h, k]; linarith only [hh]
    have h1 : S ≤ (11 / 16) * k := by
      have h0 : 0 ≤ h + 2 * k := by dsimp [h, k]; positivity
      linarith only [H, mul_le_mul_of_nonneg_left hts h0,
        mul_le_mul_of_nonneg_left hnot (show 0 ≤ 2 * k by positivity), hhk]
    have h2 : (11 / 16 : ℝ) * k < rho * k := mul_lt_mul_of_pos_right (show (11 : ℝ) / 16 < rho by linarith only [rho_bounds.1]) hk
    linarith only [hS1, h1, h2]
  have H := symmetricMixed_scalar_aligned a b ℓ z
  have H' := mul_le_mul_of_nonneg_left ht.le (show 0 ≤ 3 * ‖ℓ‖ by positivity)
  change max (rho * k) ((8 * k - h) / 9) + (3 * ‖ℓ‖) / 4 ≤ _
  rw [← he] at H
  have HH : ‖ℓ‖ * (3 * t) = ‖ℓ‖ * ‖z.val 0 + z.val 1 + z.val 2‖ := by
    dsimp [t]
    ring
  rw [← HH] at H
  linarith only [H, H', max_le hS1 hS2]

theorem symmetricMixed_scalar_envelope (a b ℓ : ℂ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    3 * ‖a - b‖ + (3 * ‖a + 2 * b‖ - 3 * ‖a - b‖) * t ^ 2 + 3 * ‖ℓ‖ * t ≤
      gamma * scalarNormReal (symmetricMixedPolynomial a b ℓ) := by
  let k := 3 * ‖a - b‖
  let h := 3 * ‖a + 2 * b‖
  let L := 3 * ‖ℓ‖
  let S := scalarNormReal (symmetricMixedPolynomial a b ℓ)
  change k + (h-k) * t ^ 2 + L * t ≤ gamma * S
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hS : h + L ≤ S := symmetricMixed_scalar_allEqual a b ℓ
  by_cases hkh : k ≤ h
  · have hg : 1 ≤ gamma := by linarith only [gamma_bounds.1]
    have htSq : t ^ 2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 1 + t by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left htSq (sub_nonneg.mpr hkh),
      mul_le_mul_of_nonneg_left ht1 hL, hS, le_mul_of_one_le_left
        (show 0 ≤ S by exact ENNReal.toReal_nonneg) hg]
  have hkh : h < k := lt_of_not_ge hkh
  have hk' : 0 < k := hh.trans_lt hkh
  have hx : 0 ≤ h / k := div_nonneg hh hk
  have hx' : h / k < 1 := (div_lt_iff₀ hk').2 (by linarith only [hkh])
  have hℓ : 0 ≤ L / k := div_nonneg hL hk
  have H := symmetricEnvelope_bound hx hx' hℓ ht1
  let X := max (h/k + L/k) (max (h/k) (max rho ((8-h/k)/9)) + (L/k)/4)
  change 1 + (h/k - 1) * t ^ 2 + (L/k) * t ≤ gamma * X at H
  have hd : k * X ≤ S := by
    dsimp only [X]
    simp only [mul_max_of_nonneg _ _ hk, mul_add]
    have e1 : k * (h/k) = h := by field_simp
    have e2 : k * (L/k) = L := by field_simp
    have e3 : k * ((8-h/k)/9) = (8*k-h)/9 := by field_simp; ring
    have e4 : k * (L/k/4) = L/4 := by field_simp; ring
    rw [e1, e2, e3, e4, mul_comm k rho]
    apply max_le hS
    rcases le_total h (max (rho * k) ((8 * k - h) / 9)) with he | he
    · rw [max_eq_right he]
      exact symmetricMixed_scalar_fourth a b ℓ hk' (by dsimp [h, k] at hkh; linarith only [hkh])
    · rw [max_eq_left he]
      linarith only [hS, hL]
  have he : k * (1 + (h/k - 1) * t ^ 2 + (L/k) * t) = k + (h-k) * t ^ 2 + L * t := by
    field_simp
  rw [← he]
  calc
    _ ≤ k * (gamma * X) := mul_le_mul_of_nonneg_left H hk
    _ = gamma * (k * X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd gamma_pos.le

end Tridisk

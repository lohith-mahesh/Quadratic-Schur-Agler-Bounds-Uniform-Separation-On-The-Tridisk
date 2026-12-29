import Tridisk.Foundations.Constants

/-! The scalar envelope in the permutation-symmetric mixed-degree bound. -/

namespace Tridisk

private theorem quadratic_secant {L u v D a b : ℝ} (hD : 0 < D)
    (hu : u ≤ L) (hv : L ≤ v)
    (hu' : 1 + u ^ 2 / D ≤ a + b * u)
    (hv' : 1 + v ^ 2 / D ≤ a + b * v) :
    1 + L ^ 2 / D ≤ a + b * L := by
  rcases eq_or_lt_of_le (hu.trans hv) with h | h
  · have : L = u := by linarith
    simpa [this] using hu'
  have hu'' : u ^ 2 ≤ (a + b * u - 1) * D :=
    (div_le_iff₀ hD).1 (by linarith only [hu'])
  have hv'' : v ^ 2 ≤ (a + b * v - 1) * D :=
    (div_le_iff₀ hD).1 (by linarith only [hv'])
  have H : L ^ 2 ≤ (a + b * L - 1) * D := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr h)
    calc
      0 ≤ (v - L) * ((a + b * u - 1) * D - u ^ 2) +
          (L - u) * ((a + b * v - 1) * D - v ^ 2) +
          (v - u) * (v - L) * (L - u) :=
        add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu''))
          (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv'')))
          (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hu.trans hv)) (sub_nonneg.mpr hv))
            (sub_nonneg.mpr hu))
      _ = ((a + b * L - 1) * D - L ^ 2) * (v - u) := by ring
  linarith only [(div_le_iff₀ hD).2 H]

theorem symmetricEnvelope_bound {h L t : ℝ} (hh0 : 0 ≤ h) (hh : h < 1)
    (hL : 0 ≤ L) (ht1 : t ≤ 1) :
    1 + (h - 1) * t ^ 2 + L * t ≤
      gamma * max (h + L) (max h (max rho ((8 - h) / 9)) + L / 4) := by
  let D := 1 - h
  let A := max h (max rho ((8 - h) / 9))
  let c := 4 * (A - h) / 3
  have hD : 0 < D := sub_pos.mpr hh
  have hA : h ≤ A := le_max_left _ _
  have hAr : rho ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hg : 1 ≤ gamma := by linarith only [gamma_bounds.1]
  have hgr : gamma * rho = 1 := by rw [rho, one_div, mul_inv_cancel₀ gamma_pos.ne']
  have h0 : 1 + (0 : ℝ) ^ 2 / (4 * D) ≤ gamma * A + (gamma / 4) * 0 := by
    norm_num

    nlinarith only [mul_le_mul_of_nonneg_left hAr gamma_pos.le, hgr]
  have h2aux : 1 + (2 * D) ^ 2 / (4 * D) = h + 2 * D := by
    field_simp [hD.ne']
    dsimp [D]
    ring
  have h2 : 1 + (2 * D) ^ 2 / (4 * D) ≤ gamma * h + gamma * (2 * D) := by
    rw [h2aux, ← mul_add]
    exact le_mul_of_one_le_left (by positivity) hg
  change 1 + (h - 1) * t ^ 2 + L * t ≤ gamma * max (h + L) (A + L / 4)
  have hleft : gamma * (h + L) ≤ gamma * max (h + L) (A + L / 4) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) gamma_pos.le
  have hright : gamma * (A + L / 4) ≤ gamma * max (h + L) (A + L / 4) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) gamma_pos.le
  by_cases hcut : 2 * D ≤ L
  · have H : 1 + (h - 1) * t ^ 2 + L * t ≤ h + L := by
      dsimp [D] at hcut
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht1)
        (show 0 ≤ L - (1 - h) * (1 + t) by
          nlinarith only [hcut, mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr ht1)])]
    exact H.trans ((le_mul_of_one_le_left (by positivity) hg).trans hleft)
  have hcut' : L ≤ 2 * D := (le_of_not_ge hcut)
  have hup : 1 + (h - 1) * t ^ 2 + L * t ≤ 1 + L ^ 2 / (4 * D) := by
    have H := sq_nonneg (2 * D * t - L)
    have H' : ((h - 1) * t ^ 2 + L * t) * (4 * D) ≤ L ^ 2 := by
      dsimp [D] at H ⊢
      nlinarith only [H]
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * D)).2 H']
  apply hup.trans
  have hcorner : 1 + c ^ 2 / (4 * D) ≤ gamma * A + (gamma / 4) * c := by
    rcases max_cases h (max rho ((8 - h) / 9)) with ⟨e, _⟩ | ⟨e, _⟩
    · have hc : c = 0 := by dsimp [c, A]; rw [e]; ring
      simpa only [hc] using h0
    rcases max_cases rho ((8 - h) / 9) with ⟨er, hr⟩ | ⟨er, hr⟩
    · have ea : A = rho := by dsimp [A]; rw [e, er]
      have hlow : 68 / 100 < h := by linarith only [hr, rho_bounds.2]
      have hcd : c ≤ D := by dsimp [c, D]; rw [ea]; linarith only [hlow, rho_bounds.2]
      have hdiv : c ^ 2 / (4 * D) ≤ c / 4 := by
        apply (div_le_iff₀ (by positivity : 0 < 4 * D)).2
        convert mul_le_mul_of_nonneg_left hcd hc0 using 1 <;> ring
      rw [ea, hgr]
      nlinarith only [hdiv, mul_le_mul_of_nonneg_right hg hc0]
    · have ea : A = (8 - h) / 9 := by dsimp [A]; rw [e, er]
      have hhi : h ≤ 7 / 10 := by linarith only [hr, rho_bounds.1]
      have hf : 0 ≤ 9884 * h ^ 2 - 40460 * h + 24176 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hhi)
          (show 0 ≤ 40460 - 9884 * (7 / 10 + h) by linarith only [hhi])]
      have hnum : 1 + c ^ 2 / (4 * D) ≤ (121 / 100) * (A + c / 4) := by
        have HH : c ^ 2 ≤ ((121 / 100) * (A + c / 4) - 1) * (4 * D) := by
          dsimp [c, D]
          rw [ea]
          nlinarith only [hf]
        linarith only [(div_le_iff₀ (by positivity : 0 < 4 * D)).2 HH]
      have hAn : 0 ≤ A := hh0.trans hA
      have H := mul_le_mul_of_nonneg_right covarianceCap_lt_gamma.le
        (show 0 ≤ A + c / 4 by positivity)
      linarith only [hnum, H]
  have hsame : gamma * A + (gamma / 4) * c = gamma * h + gamma * c := by
    dsimp [c]
    ring
  by_cases hcL : L ≤ c
  · by_cases hc2 : c ≤ 2 * D
    · have H := quadratic_secant (show 0 < 4 * D by positivity) hL hcL h0 hcorner
      linarith only [H, hright]
    · have hc2' : 2 * D ≤ c := le_of_not_ge hc2
      have h2' : 1 + (2 * D) ^ 2 / (4 * D) ≤ gamma * A + (gamma / 4) * (2 * D) := by
        have hb : h + 2 * D ≤ A + (2 * D) / 4 := by dsimp [c] at hc2'; linarith
        linarith only [h2, mul_le_mul_of_nonneg_left hb gamma_pos.le]
      have H := quadratic_secant (show 0 < 4 * D by positivity) hL hcut' h0 h2'
      linarith only [H, hright]
  · have hcL' : c ≤ L := le_of_not_ge hcL
    rw [hsame] at hcorner
    have H := quadratic_secant (show 0 < 4 * D by positivity) hcL' hcut' hcorner h2
    linarith only [H, hleft]

end Tridisk

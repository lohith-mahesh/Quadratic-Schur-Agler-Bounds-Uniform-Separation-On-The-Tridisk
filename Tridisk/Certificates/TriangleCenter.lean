import Tridisk.Certificates.TriangleDerivativeIdentification

/-! The exact value and first variation at the center of the triangle
probe. The identities use the radical equation, not a numerical enclosure. -/

namespace Tridisk.Certificates.TriangleDerivativeChecks

private noncomputable def probeSine : ℝ := Real.sqrt (2 * probeK - probeK ^ 2)

private theorem probeSine_pos : 0 < probeSine := by
  apply Real.sqrt_pos.2
  have hk : 0 < probeK ∧ probeK < 2 := by
    unfold probeK
    constructor <;> linarith [sqrtThirteen_bounds.1, sqrtThirteen_bounds.2]
  nlinarith only [mul_pos hk.1 (sub_pos.mpr hk.2)]

private theorem probeG_center_formula :
    probeG 0 0 = probeSine * (11 - Real.sqrt 13) / (3 * (Real.sqrt 13 - 2)) := by
  unfold probeG probeF probeMass probeSine probeK
  set r := Real.sqrt 13 with hr
  have hr₂ : 2 < r := by rw [hr]; linarith [sqrtThirteen_bounds.1]
  set k := (r - 3) / 4
  set l := Real.sqrt (2 * k - k ^ 2)
  have hd : (1 / 9 : ℝ) + 2 * (1 / 3) * (1 / 3) * k +
      2 * (1 / 3) ^ 2 * k = (r - 2) / 9 := by dsimp [k]; ring
  norm_num at hd ⊢
  rw [hd]
  dsimp only [k]
  field_simp [sub_ne_zero.mpr hr₂.ne']
  ring

theorem probeG_center_value : probeG 0 0 = rho := by
  have hp : 0 < probeG 0 0 := by
    rw [probeG_center_formula]
    exact div_pos (mul_pos probeSine_pos (by linarith [sqrtThirteen_bounds.2]))
      (by linarith [sqrtThirteen_bounds.1])
  have hr : 2 < Real.sqrt 13 := by linarith [sqrtThirteen_bounds.1]
  have hs : (Real.sqrt 13) ^ 2 = (13 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq : (probeG 0 0 * gamma) ^ 2 = 1 := by
    rw [probeG_center_formula, mul_pow, div_pow, mul_pow, gamma_sq, probeSine]
    rw [Real.sq_sqrt (Real.sqrt_pos.mp probeSine_pos).le]
    unfold probeK
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hr.ne')))).2
    linear_combination
      (-(13 * Real.sqrt 13 ^ 3 - 433 * Real.sqrt 13 ^ 2 + 4915 * Real.sqrt 13 - 13143) / 864) * hs
  have he : probeG 0 0 * gamma = 1 :=
    (sq_eq_sq₀ (mul_pos hp gamma_pos).le zero_le_one).mp (by simpa only [one_pow] using hsq)
  exact (eq_div_iff gamma_pos.ne').2 he

theorem probeGJet_center_dx : (probeGJet 0 0).dx = 0 := by
  change (realG ⟨0, 1, 0, 0, 0, 0⟩ ⟨0, 0, 1, 0, 0, 0⟩).dx = 0
  unfold realG realF
  set r := Real.sqrt 13 with hr
  have hs : r ^ 2 = 13 := by rw [hr]; exact Real.sq_sqrt (by norm_num)
  norm_num [TwoJet.const, TwoJet.add, TwoJet.neg, TwoJet.mul, TwoJet.recip]
  set k := (r - 3) / 4
  set l := Real.sqrt (2 * k - k ^ 2)
  rw [show (1 / 9 : ℝ) + 2 * k * (1 / 3) * (1 / 3) + 2 * k * (1 / 3) * (1 / 3) =
    (r - 2) / 9 by dsimp [k]; ring]
  have hi : ((r - 2) / 9)⁻¹ = r + 2 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith only [hs]
  simp only [← inv_pow, hi]
  dsimp only [k]
  linear_combination (l * (r + 2) * (r + 70) / 162) * hs

theorem probeGJet_center_value : (probeGJet 0 0).value = rho := by
  rw [probeGJet_value, probeG_center_value]

theorem probeG_center_deriv : HasDerivAt (fun x => probeG x 0) 0 0 := by
  have h : goodG 0 0 := by norm_num [goodG, Set.mem_Ioo]
  simpa only [probeGJet_center_dx] using (hasDerivAt_probeG_x (x := 0) (ε := 0) h)

end Tridisk.Certificates.TriangleDerivativeChecks

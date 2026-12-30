import Tridisk.FiniteMoments.GridDiagonal
import Tridisk.FiniteMoments.GridHilbert

/-! # The quantitative perturbation of a box moment metric -/

namespace Tridisk.FiniteMoments.Grid

open Matrix
open scoped Matrix BigOperators ComplexOrder

variable {m : ℕ} [NeZero m]

/-- Mix the old moment metric with the strictly feasible geometric diagonal. -/
noncomputable def mix (a η : ℝ) (G : Matrix (Box m) (Box m) ℂ) :
    Matrix (Box m) (Box m) ℂ :=
  ((1-η : ℝ) : ℂ) • G + (η : ℂ) • diagonalMetric a

omit [NeZero m] in
theorem energy_mix (a η : ℝ) (G : Matrix (Box m) (Box m) ℂ) (x : Box m → ℂ) :
    energy (mix a η G) x = (1-η) * energy G x + η * energy (diagonalMetric a) x := by
  simp only [mix, energy, form, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, dotProduct_add,
    dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem psd_scaled {ι : Type*} [Fintype ι] {G : Matrix ι ι ℂ} (hG : G.PosSemidef)
    (η : ℝ) (hη : 0 ≤ η) : ((η : ℂ) • G).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hG.isHermitian.eq]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr hη) (hG.2 x)

omit [NeZero m] in
theorem mix_psd (a η : ℝ) (G : Matrix (Box m) (Box m) ℂ) (hG : G.PosSemidef)
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη' : η ≤ 1) : (mix a η G).PosSemidef :=
  (psd_scaled hG _ (sub_nonneg.mpr hη')).add (psd_scaled (diagonalMetric_psd _ ha) _ hη)

omit [NeZero m] in
theorem mix_entry_le (a η : ℝ) (G : Matrix (Box m) (Box m) ℂ)
    (hG : ∀ b c, ‖G b c‖ ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) : ∀ b c, ‖mix a η G b c‖ ≤ 1 := by
  intro b c
  simp only [mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη,
    abs_of_nonneg (sub_nonneg.mpr hη')]
  calc
    (1-η)*‖G b c‖+η*‖diagonalMetric a b c‖ ≤ (1-η)*1+ η*1 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hG b c) (by linarith))
        (mul_le_mul_of_nonneg_left (diagonalMetric_entry_le a ha ha' b c) hη)
    _ = 1 := by ring

theorem mixed_wrap_contractive (hm : 2 ≤ m) (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hη : 256 * (m : ℝ)^4 * w ≤ 1) (G : Matrix (Box m) (Box m) ℂ)
    (hG : ∀ b c, ‖G b c‖ ≤ 1)
    (hdef : ∀ i x, energy G (wrap 0 i x) ≤ energy G x) (i : Fin 3) (x : Box m → ℂ) :
    energy (mix (1-1/(m : ℝ)) (256*(m : ℝ)^4*w) G) (wrap (w : ℂ) i x) ≤
    energy (mix (1-1/(m : ℝ)) (256*(m : ℝ)^4*w) G) x := by
  let a : ℝ := 1 - 1 / (m : ℝ)
  let η : ℝ := 256 * (m : ℝ)^4*w
  let M := mix a η G
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hdiv : (1 : ℝ)/(m : ℝ) ≤ 1 :=
    (div_le_iff₀ (show (0 : ℝ) < m by linarith)).mpr (by simpa only [one_mul] using hmR)
  have ha : 0 ≤ a := sub_nonneg.mpr hdiv
  have ha' : a ≤ 1 := by
    dsimp [a]
    have : (0 : ℝ) ≤ 1/(m : ℝ) := by positivity
    linarith
  have hM := mix_entry_le a η G hG ha ha' hη₀ hη
  have hcard : (Fintype.card (Box m) : ℝ) = (m : ℝ)^3 := by simp [Box, Fintype.card_fun]
  change energy M (wrap (w : ℂ) i x) ≤ energy M x
  rw [wrap_split]
  refine (energy_wrap_le hM w hw (wrapZero_sumNorm_le i x) (wrapEdge_sumNorm_le i x)).trans ?_
  have hstrict := mul_le_mul_of_nonneg_left (diagonalMetric_defect m hm i x) hη₀
  have hold := mul_le_mul_of_nonneg_left (hdef i x) (show 0 ≤ 1-η from sub_nonneg.mpr hη)
  have hbound := mul_le_mul_of_nonneg_right (wrapSlack m (by omega) w hw hw')
    (sumNormSq_nonneg x)
  rw [hcard]
  dsimp only [M]
  rw [energy_mix, energy_mix]
  change _ ≤ _
  have hrewrite : η * (sumNormSq x / (64*(m : ℝ))) =
      (256*(m : ℝ)^4*w)/(64*(m : ℝ)) * sumNormSq x := by
    dsimp [η]
    ring
  change η * (energy (diagonalMetric a) (wrap 0 i x) + _) ≤
    η * energy (diagonalMetric a) x at hstrict
  rw [mul_add, hrewrite] at hstrict
  linarith

end Tridisk.FiniteMoments.Grid

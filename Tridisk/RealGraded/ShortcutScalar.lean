import Tridisk.Foundations.QuadraticPolynomial
import Tridisk.Foundations.TorusMaximum
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! A disk substitution recovers the quadratic value and an independently
aligned contribution from every linear coefficient. -/

namespace Tridisk.RealGraded

open Complex Metric
open scoped ENNReal ComplexConjugate

noncomputable def mixedQuadratic {d : ℕ} (c : ℂ) (l : Fin d → ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) : Polynomial d :=
  MvPolynomial.C c + (∑ i, MvPolynomial.C (l i) * MvPolynomial.X i) + quadraticPolynomial A

theorem eval_mixedQuadratic {d : ℕ} (c : ℂ) (l : Fin d → ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) (z : Fin d → ℂ) :
    MvPolynomial.eval z (mixedQuadratic c l A) =
      c + (∑ i, l i * z i) + ∑ i, ∑ j, A i j * (z i * z j) := by
  simp [mixedQuadratic, eval_quadraticPolynomial]

private noncomputable def diskRemainder (a phase t : ℂ) : ℂ :=
  if ‖a‖ = 1 then 0 else ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * phase / (1 + conj a * (phase * t))

private theorem diskDenominator_ne {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + conj a * w ≠ 0 := by
  intro h
  have hn := congrArg norm (eq_neg_of_add_eq_zero_right h)
  simp only [norm_one, norm_neg, norm_mul, Complex.norm_conj] at hn
  nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hw)]

private theorem diskRemainder_diffOn (a phase : ℂ) (ha : ‖a‖ ≤ 1) (hphase : ‖phase‖ = 1) :
    DifferentiableOn ℂ (diskRemainder a phase) (closedBall (0 : ℂ) 1) := by
  unfold diskRemainder
  split_ifs with he
  · exact differentiableOn_const _
  apply (differentiableOn_const _).div
    ((differentiableOn_const _).add ((differentiableOn_const _).mul
      ((differentiableOn_const _).mul differentiableOn_id)))
  intro t ht
  apply diskDenominator_ne (lt_of_le_of_ne ha he)
  simpa [norm_mul, hphase, mem_closedBall_zero_iff] using ht

private theorem diskRemainder_zero (a phase : ℂ) :
    diskRemainder a phase 0 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * phase := by
  simp only [diskRemainder, mul_zero, add_zero, div_one]
  split_ifs with h <;> simp [h]

private theorem diskRemainder_norm (a phase t : ℂ) (ha : ‖a‖ ≤ 1) (hphase : ‖phase‖ = 1)
    (ht : ‖t‖ ≤ 1) : ‖a + t * diskRemainder a phase t‖ ≤ 1 := by
  by_cases he : ‖a‖ = 1
  · simp [diskRemainder, he]
  let w := phase * t
  have hw : ‖w‖ ≤ 1 := by simpa [w, norm_mul, hphase] using ht
  have hd := diskDenominator_ne (lt_of_le_of_ne ha he) hw
  have hquot : a + t * diskRemainder a phase t = (a + w) / (1 + conj a * w) := by
    simp only [diskRemainder, if_neg he]
    change a + t * (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * phase / (1 + conj a * w)) = _
    field_simp [hd]
    rw [mul_add, show a * (conj a * w) = ((‖a‖ ^ 2 : ℝ) : ℂ) * w by
      rw [← mul_assoc, Complex.mul_conj, ← Complex.sq_norm]]
    push_cast
    dsimp [w]
    ring
  rw [hquot, norm_div, div_le_one₀ (norm_pos_iff.mpr hd)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have hin : 0 ≤ (1 - Complex.normSq a) * (1 - Complex.normSq w) := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    exact mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg w])
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im] at hin ⊢
  nlinarith only [hin]

private theorem secondCoefficient_le (c b : ℂ) (H : ℂ → ℂ) (B : ℝ)
    (hH : DifferentiableOn ℂ H (closedBall (0 : ℂ) 1))
    (hB : ∀ t : ℂ, ‖t‖ = 1 → ‖c + t*b + t^2*H t‖ ≤ B) :
    ‖H 0‖ ≤ B := by
  let f (t : ℂ) := t⁻¹ ^ 3 * (c + t*b + t^2*H t)
  let f₀ (t : ℂ) := c * t ^ (-3 : ℤ)
  let f₁ (t : ℂ) := b * t ^ (-2 : ℤ)
  let f₂ (t : ℂ) := t⁻¹ * H t
  have hn (t : ℂ) (ht : t ∈ sphere (0 : ℂ) 1) : t ≠ 0 := by
    intro h
    subst t
    simp at ht
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hcauchy : (2 * Real.pi * I : ℂ)⁻¹ • (∮ t in C(0, 1), f₂ t) = H 0 := by
    simpa [f₂, smul_eq_mul] using (hH.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
  have h₀ : (∮ t in C(0, 1), f₀ t) = 0 := by
    rw [show (∮ t in C(0, 1), f₀ t) = c * (∮ t in C(0, 1), t ^ (-3 : ℤ)) from
      circleIntegral.integral_const_mul _ _ _ _]
    have h := circleIntegral.integral_sub_zpow_of_ne (n := -3) (by decide) (0 : ℂ) 0 1
    simpa using congrArg (c * ·) h
  have h₁ : (∮ t in C(0, 1), f₁ t) = 0 := by
    rw [show (∮ t in C(0, 1), f₁ t) = b * (∮ t in C(0, 1), t ^ (-2 : ℤ)) from
      circleIntegral.integral_const_mul _ _ _ _]
    have h := circleIntegral.integral_sub_zpow_of_ne (n := -2) (by decide) (0 : ℂ) 0 1
    simpa using congrArg (b * ·) h
  have hf₀ : CircleIntegrable f₀ 0 1 :=
    (continuousOn_const.mul (continuousOn_id.zpow₀ _ (fun t ht => Or.inl (hn t ht)))).circleIntegrable zero_le_one
  have hf₁ : CircleIntegrable f₁ 0 1 :=
    (continuousOn_const.mul (continuousOn_id.zpow₀ _ (fun t ht => Or.inl (hn t ht)))).circleIntegrable zero_le_one
  have hf₂ : CircleIntegrable f₂ 0 1 :=
    ((continuousOn_id.inv₀ hn).mul
      (hH.continuousOn.mono sphere_subset_closedBall)).circleIntegrable zero_le_one
  have heq : (∮ t in C(0, 1), f t) = ∮ t in C(0, 1), f₂ t := by
    have hp : Set.EqOn f (fun t => f₀ t + (f₁ t + f₂ t)) (sphere 0 1) := by
      intro t ht
      dsimp [f, f₀, f₁, f₂]
      rw [show (-3 : ℤ) = -(3 : ℤ) by decide, show (-2 : ℤ) = -(2 : ℤ) by decide,
        zpow_neg, zpow_neg]
      norm_cast
      field_simp [hn t ht]
      ring
    rw [circleIntegral.integral_congr zero_le_one hp]
    change (∮ t in C(0, 1), f₀ t + (f₁ + f₂) t) = _
    rw [circleIntegral.integral_add hf₀ (hf₁.add hf₂)]
    change ((∮ t in C(0, 1), f₀ t) + ∮ t in C(0, 1), f₁ t + f₂ t) = _
    rw [circleIntegral.integral_add hf₁ hf₂, h₀, h₁, zero_add, zero_add]
  rw [← hcauchy, ← heq]
  simpa only [one_mul] using circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := f) (c := (0 : ℂ)) (R := 1) (C := B) zero_le_one (fun t ht => by
      have h := mem_sphere_zero_iff_norm.mp ht
      simpa [f, norm_mul, norm_pow, norm_inv, h] using hB t h)

private noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

private theorem norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  unfold unitPhase
  split_ifs with hz
  · exact norm_one
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.mpr hz)

private theorem unitPhase_mul_norm (z : ℂ) : unitPhase z * (‖z‖ : ℂ) = z := by
  unfold unitPhase
  split_ifs with hz
  · simp [hz]
  · rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

theorem quadratic_value_add_linear_slack_le {d : ℕ} (c : ℂ) (l z : Fin d → ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) (hz : z ∈ ClosedPolydisk d) :
    ‖MvPolynomial.eval z (quadraticPolynomial A)‖ + ∑ i, ‖l i‖ * (1 - ‖z i‖ ^ 2) ≤
      (polydiskNorm (mixedQuadratic c l A)).toReal := by
  let q := MvPolynomial.eval z (quadraticPolynomial A)
  let phase (i : Fin d) := unitPhase q * conj (unitPhase (l i))
  have hphase (i : Fin d) : ‖phase i‖ = 1 := by simp [phase, norm_mul, norm_unitPhase]
  let g (t : ℂ) (i : Fin d) := z i + t * diskRemainder (z i) (phase i) t
  let H (t : ℂ) := (∑ i, l i * diskRemainder (z i) (phase i) t) +
    ∑ i, ∑ j, A i j * (g t i * g t j)
  have hdiff (i : Fin d) := diskRemainder_diffOn (z i) (phase i) (hz i) (hphase i)
  have hg (i : Fin d) : DifferentiableOn ℂ (fun t => g t i) (closedBall (0 : ℂ) 1) :=
    (differentiableOn_const _).add (differentiableOn_id.mul (hdiff i))
  have hH : DifferentiableOn ℂ H (closedBall (0 : ℂ) 1) := by
    apply DifferentiableOn.add
    · exact DifferentiableOn.sum (fun i _ => (differentiableOn_const _).mul (hdiff i))
    · exact DifferentiableOn.sum (fun i _ => DifferentiableOn.sum (fun j _ =>
        (differentiableOn_const _).mul ((hg i).mul (hg j))))
  have hB := secondCoefficient_le c (∑ i, l i * z i) H
    (polydiskNorm (mixedQuadratic c l A)).toReal hH (fun t ht => by
      let w (i : Fin d) := t * g t i
      have hw : w ∈ ClosedPolydisk d := by
        intro i
        simpa only [w, norm_mul, ht, one_mul] using
          diskRemainder_norm (z i) (phase i) t (hz i) (hphase i) ht.le
      have ha : c + t * (∑ i, l i * z i) + t^2 * H t =
          MvPolynomial.eval w (mixedQuadratic c l A) := by
        have hl : (∑ i, l i * w i) = t * (∑ i, l i * z i) +
            t^2 * (∑ i, l i * diskRemainder (z i) (phase i) t) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          dsimp [w, g]
          ring
        have hq : (∑ i, ∑ j, A i j * (w i * w j)) =
            t^2 * (∑ i, ∑ j, A i j * (g t i * g t j)) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          dsimp [w]
          ring
        rw [eval_mixedQuadratic, hl, hq]
        dsimp only [H]
        ring
      rw [ha]
      have hb : ENNReal.ofReal ‖MvPolynomial.eval w (mixedQuadratic c l A)‖ ≤
          polydiskNorm (mixedQuadratic c l A) :=
        le_iSup (fun x : ClosedPolydisk d => ENNReal.ofReal
          ‖MvPolynomial.eval x.val (mixedQuadratic c l A)‖) ⟨w, hw⟩
      simpa using ENNReal.toReal_mono
        (by rw [polydiskNorm_eq_torusNorm]; exact (torusNorm_lt_top _).ne) hb)
  have hmul (i : Fin d) : l i * phase i = unitPhase q * (‖l i‖ : ℂ) := by
    have h := Complex.mul_conj (unitPhase (l i))
    rw [← Complex.sq_norm, norm_unitPhase] at h
    push_cast at h
    calc
      l i * phase i = unitPhase q *
          ((unitPhase (l i) * conj (unitPhase (l i))) * (‖l i‖ : ℂ)) := by
        rw [show l i * phase i = (unitPhase (l i) * (‖l i‖ : ℂ)) * phase i by
          rw [unitPhase_mul_norm]]
        dsimp [phase]
        ring
      _ = _ := by rw [h, one_pow, one_mul]
  have hval : H 0 = unitPhase q * ((‖q‖ + ∑ i, ‖l i‖ * (1 - ‖z i‖ ^ 2) : ℝ) : ℂ) := by
    have hsum : (∑ i, l i * diskRemainder (z i) (phase i) 0) =
        unitPhase q * ((∑ i, ‖l i‖ * (1 - ‖z i‖ ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [diskRemainder_zero]
      push_cast
      rw [mul_left_comm, hmul]
      ring
    simp only [H, g, zero_mul, add_zero]
    rw [hsum, ← eval_quadraticPolynomial, ← show q = MvPolynomial.eval z (quadraticPolynomial A) from rfl]
    push_cast
    rw [mul_add, unitPhase_mul_norm, add_comm]
  have hnonneg : 0 ≤ ‖q‖ + ∑ i, ‖l i‖ * (1 - ‖z i‖ ^ 2) :=
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (by nlinarith [hz i, norm_nonneg (z i)]))
  simpa only [hval, norm_mul, norm_unitPhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hnonneg] using hB

end Tridisk.RealGraded

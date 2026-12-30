import Tridisk.ContactGeometry.LocalKernelEnergy

/-! The kernel's scalar second variation on the six norming points.
Both conjugate singleton phases have the same exact coefficient bounds. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset

noncomputable def orbitEnergy (p : Polynomial 3) : ℝ :=
  (∑ t : Fin 3 × Bool, ‖eval (orbitPoint t.1 t.2).val p‖^2)/6

private theorem kernel_orbit_evaluation (a : Fin 3 → ℝ) (i : Fin 3) (e : Bool) :
    eval (orbitPoint i e).val (contactPolynomial (chartVector (Real.sqrt 13) a)) =
      realForm a (kernelMixed (Real.sqrt 13) a) (singleExceptional (orbitPhase e) i) := by
  have hz : (orbitPoint i e).val = singleExceptional (orbitPhase e) i := by
    funext j
    by_cases h : i=j
    · subst j
      simp [orbitPoint,singleExceptional]
    · simp [orbitPoint,singleExceptional,h,Ne.symm h]
  have he (t : ℝ) (p : Polynomial 3) :
      eval (singleExceptional (orbitPhase e) i) (t • p) =
        (t : ℂ)*eval (singleExceptional (orbitPhase e) i) p := by
    change eval _ ((t : ℂ) • p) = _
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,eval_C]
  rw [contactPolynomial_eq_coeff_sum, hz]
  simp [map_sum, map_smul, contactMonomial, chartCoefficient, chartVector, Fin.sum_univ_succ,
    realForm, smul_eq_mul,he]
  ring

private theorem orbitPhase_form (e : Bool) :
    ∃ b : ℝ, b^2=(7*Real.sqrt 13-23)/8 ∧ orbitPhase e = exceptionalPoint (Real.sqrt 13) b := by
  let b := Real.sqrt (1 - ((Real.sqrt 13-7)/4)^2)
  have ha : 0 ≤ 1 - ((Real.sqrt 13-7)/4)^2 := by
    have hu : (-(1:ℝ)) ≤ (Real.sqrt 13-7)/4 ∧ (Real.sqrt 13-7)/4 ≤ 1 := by
      constructor <;> linarith [sqrtThirteen_bounds.1,sqrtThirteen_bounds.2]
    nlinarith only [mul_nonneg (by linarith only [hu.1] : 0 ≤ 1 + (Real.sqrt 13-7)/4)
      (by linarith only [hu.2] : 0 ≤ 1 - (Real.sqrt 13-7)/4)]
  have hb : b^2 = (7*Real.sqrt 13-23)/8 := by
    dsimp [b]
    rw [Real.sq_sqrt ha]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  cases e
  · exact ⟨b,hb,rfl⟩
  · exact ⟨-b,by simpa using hb,rfl⟩

private theorem kernel_one_conjugate_energy (a : Fin 3 → ℝ) (e : Bool) :
    3*(squareMean a)^2+100*centerEnergy a ≤
      gamma^2*((∑ i : Fin 3, ‖eval (orbitPoint i e).val
        (contactPolynomial (chartVector (Real.sqrt 13) a))‖^2)/3) := by
  let r := Real.sqrt 13
  let χ := contactChi r
  let κ := contactSlope r
  let w := orbitPhase e
  have hc : χ*κ = 1 := contactChi_mul_contactSlope
  obtain ⟨b,hb,hw⟩ := orbitPhase_form e
  have hCoef := exact_contact_variation_coefficients b hb
  change gamma^2*(Complex.normSq (exceptionalPoint r b+2))^2 ≥ 3 ∧
    gamma^2 * Complex.normSq ((χ : ℂ)*(exceptionalPoint r b ^2-1)+2*(1-exceptionalPoint r b))/3 ≥ 100 at hCoef
  rw [← hw] at hCoef
  obtain ⟨hB,hV⟩ := hCoef
  simp_rw [kernel_orbit_evaluation, ← Complex.normSq_eq_norm_sq]
  rw [contact_variation_mean]
  let f : ℂ := w^2-1+(κ : ℂ)*(2*(1-w))
  have hMul : (χ : ℂ)*f = (χ : ℂ)*(w^2-1)+2*(1-w) := by
    dsimp [f]
    have he : (χ : ℂ)*(κ : ℂ) = 1 := by exact_mod_cast hc
    calc
      _ = (χ : ℂ)*(w^2-1)+((χ : ℂ)*(κ : ℂ))*(2*(1-w)) := by ring
      _ = _ := by rw [he,one_mul]
  change 3*(squareMean a)^2+100*centerEnergy a ≤
    gamma^2*(Complex.normSq ((w+2)^2)*(squareMean a)^2+
      Complex.normSq f * (∑ j, (a j-squareMean a)^2)/3)
  have hdiag (i : Fin 3) : a i-squareMean a = χ*centerMixed a i :=
    (centerMixed_diag a i).symm
  have hcenter : (∑ j, (a j-squareMean a)^2) = χ^2*centerEnergy a := by
    simp_rw [hdiag,mul_pow,← mul_sum,centerEnergy]
  have hNorm : Complex.normSq ((w+2)^2) = (Complex.normSq (w+2))^2 := by
    simp only [pow_two,Complex.normSq_mul]
  rw [hcenter,hNorm]
  rw [← hMul,Complex.normSq_mul,Complex.normSq_ofReal] at hV
  have h₁ := mul_le_mul_of_nonneg_right hB (sq_nonneg (squareMean a))
  have h₂ := mul_le_mul_of_nonneg_right hV (show 0 ≤ centerEnergy a from sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith only [h₁,h₂]

theorem kernel_orbit_energy_lower (a : Fin 3 → ℝ) :
    3*(squareMean a)^2+100*centerEnergy a ≤
      gamma^2*orbitEnergy (contactPolynomial (chartVector (Real.sqrt 13) a)) := by
  have hFalse := kernel_one_conjugate_energy a false
  have hTrue := kernel_one_conjugate_energy a true
  unfold orbitEnergy
  rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_bool]
  linarith only [hFalse,hTrue]

end Tridisk.ContactGeometry

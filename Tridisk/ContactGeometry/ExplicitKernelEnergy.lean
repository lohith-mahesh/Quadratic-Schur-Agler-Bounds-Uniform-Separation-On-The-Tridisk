import Tridisk.ContactGeometry.LocalOrbitEnergy

/-! Rationally certified scalar energy margins in the explicit rigidity collar. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset

theorem explicit_contactChi_bounds : (-22 : ℝ) ≤ contactChi (Real.sqrt 13) ∧
    contactChi (Real.sqrt 13) ≤ -109/5 := by
  obtain ⟨h₁,h₂⟩ := sqrtThirteen_bounds
  have hd : 0 < 25*Real.sqrt 13-86 := by linarith
  unfold contactChi
  constructor
  · apply (le_div_iff₀ hd).2
    linarith
  · apply (div_le_iff₀ hd).2
    linarith

theorem explicit_contact_variation_coefficients (b : ℝ)
    (hb : b^2 = (7*Real.sqrt 13-23)/8) :
    let w := exceptionalPoint (Real.sqrt 13) b
    gamma^2 * (Complex.normSq (w+2))^2 ≥ 15/4 ∧
      gamma^2 * Complex.normSq
        ((contactChi (Real.sqrt 13) : ℂ)*(w^2-1)+2*(1-w))/3 ≥ 300 := by
  let r := Real.sqrt 13
  let χ := contactChi r
  let w := exceptionalPoint r b
  change gamma^2 * (Complex.normSq (w+2))^2 ≥ 15/4 ∧
    gamma^2 * Complex.normSq ((χ : ℂ)*(w^2-1)+2*(1-w))/3 ≥ 300
  have hr : r^2 = 13 := Real.sq_sqrt (by norm_num)
  have hg : (379/250 : ℝ) ≤ gamma^2 := by
    rw [gamma_sq]
    linarith only [sqrtThirteen_bounds.1]
  have hlo : (36055 : ℝ)/10000 ≤ r := sqrtThirteen_bounds.1.le
  have hhi : r ≤ (36056 : ℝ)/10000 := sqrtThirteen_bounds.2.le
  have hb' : b^2 = (7*r-23)/8 := hb
  have h₁ : Complex.normSq (w+2) = r-2 := by
    simp [w, exceptionalPoint, Complex.normSq_apply]
    linear_combination hb' + (1/16 : ℝ)*hr
  have h₂ : Complex.normSq (w-1) = (11-r)/2 := by
    simp [w, exceptionalPoint, Complex.normSq_apply]
    linear_combination hb' + (1/16 : ℝ)*hr
  have h₃ : Complex.normSq ((χ : ℂ)*(w+1)-2) = (r-3)/2*χ^2 - (r-3)*χ + 4 := by
    simp [w, exceptionalPoint, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    linear_combination χ^2*hb' + (χ^2/16)*hr
  have hmul : (χ : ℂ)*(w^2-1)+2*(1-w) = (w-1)*((χ : ℂ)*(w+1)-2) := by ring
  have h₁' : (64/25 : ℝ) ≤ (r-2)^2 := by
    have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 8/5) (by linarith : 0 ≤ r-2)).2
      (by linarith : (8/5 : ℝ) ≤ r-2)
    norm_num at h
    exact h
  have h₂' : (9243/2500 : ℝ) ≤ (11-r)/2 := by linarith
  have hχ : χ ≤ -109/5 := explicit_contactChi_bounds.2
  have hχ2 : (11881/25 : ℝ) ≤ χ^2 := by
    have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 109/5) (by linarith : 0 ≤ -χ)).2
      (by linarith : (109/5 : ℝ) ≤ -χ)
    nlinarith only [h]
  have hr' : (1211/2000 : ℝ) ≤ r-3 := by linarith
  have hr₀ : 0 ≤ r-3 := by linarith
  have h₃' : (161 : ℝ) ≤ (r-3)/2*χ^2 - (r-3)*χ + 4 := by
    have h := mul_le_mul (show (1211/4000 : ℝ) ≤ (r-3)/2 by linarith) hχ2
      (by norm_num : (0 : ℝ) ≤ 11881/25) (show 0 ≤ (r-3)/2 by linarith)
    have hn := mul_le_mul hr' (show (109/5 : ℝ) ≤ -χ by linarith) (by norm_num) hr₀
    nlinarith only [h,hn]
  constructor
  · rw [h₁]
    have h := mul_le_mul hg h₁' (by norm_num : (0 : ℝ) ≤ 64/25) (sq_nonneg gamma)
    linarith only [h]
  · rw [hmul, Complex.normSq_mul, h₂, h₃]
    have h : (9243/2500 : ℝ)*161 ≤ ((11-r)/2)*((r-3)/2*χ^2 - (r-3)*χ + 4) :=
      mul_le_mul h₂' h₃' (by norm_num) (by linarith)
    have h' := mul_le_mul hg h (by norm_num : (0 : ℝ) ≤ 9243/2500*161) (sq_nonneg gamma)
    linarith only [h']

theorem explicit_kernel_orbit_evaluation (a : Fin 3 → ℝ) (i : Fin 3) (e : Bool) :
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

theorem explicit_orbitPhase_form (e : Bool) :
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

private theorem explicit_kernel_one_conjugate_energy (a : Fin 3 → ℝ) (e : Bool) :
    (15/4)*(squareMean a)^2+300*centerEnergy a ≤
      gamma^2*((∑ i : Fin 3, ‖eval (orbitPoint i e).val
        (contactPolynomial (chartVector (Real.sqrt 13) a))‖^2)/3) := by
  let r := Real.sqrt 13
  let χ := contactChi r
  let κ := contactSlope r
  let w := orbitPhase e
  have hc : χ*κ = 1 := contactChi_mul_contactSlope
  obtain ⟨b,hb,hw⟩ := explicit_orbitPhase_form e
  have hCoef := explicit_contact_variation_coefficients b hb
  change gamma^2*(Complex.normSq (exceptionalPoint r b+2))^2 ≥ 15/4 ∧
    gamma^2 * Complex.normSq ((χ : ℂ)*(exceptionalPoint r b ^2-1)+2*(1-exceptionalPoint r b))/3 ≥ 300 at hCoef
  rw [← hw] at hCoef
  obtain ⟨hB,hV⟩ := hCoef
  simp_rw [explicit_kernel_orbit_evaluation, ← Complex.normSq_eq_norm_sq]
  rw [contact_variation_mean]
  let f : ℂ := w^2-1+(κ : ℂ)*(2*(1-w))
  have hMul : (χ : ℂ)*f = (χ : ℂ)*(w^2-1)+2*(1-w) := by
    dsimp [f]
    have he : (χ : ℂ)*(κ : ℂ) = 1 := by exact_mod_cast hc
    calc
      _ = (χ : ℂ)*(w^2-1)+((χ : ℂ)*(κ : ℂ))*(2*(1-w)) := by ring
      _ = _ := by rw [he,one_mul]
  change (15/4)*(squareMean a)^2+300*centerEnergy a ≤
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

theorem explicit_kernel_orbit_energy_lower (a : Fin 3 → ℝ) :
    (15/4)*(squareMean a)^2+300*centerEnergy a ≤
      gamma^2*orbitEnergy (contactPolynomial (chartVector (Real.sqrt 13) a)) := by
  have hFalse := explicit_kernel_one_conjugate_energy a false
  have hTrue := explicit_kernel_one_conjugate_energy a true
  unfold orbitEnergy
  rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_bool]
  linarith only [hFalse,hTrue]

theorem explicit_kernel_energy_margin (a : Fin 3 → ℝ) :
    (chartDistance (chartVector (Real.sqrt 13) a))^2/4+145*centerEnergy a ≤
      gamma^2*orbitEnergy (contactPolynomial (chartVector (Real.sqrt 13) a))-33*centerEnergy a := by
  have hχ := abs_le.mpr ⟨explicit_contactChi_bounds.1,
    explicit_contactChi_bounds.2.trans (by norm_num : (-109/5 : ℝ) ≤ 22)⟩
  have hχ' := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 22)).2 hχ
  rw [sq_abs] at hχ'
  have hv : 0 ≤ centerEnergy a := sum_nonneg fun _ _ => sq_nonneg _
  have h := mul_le_mul_of_nonneg_right hχ' hv
  rw [kernel_distance_sq]
  nlinarith only [h,explicit_kernel_orbit_energy_lower a,hv]

/-- The contact norm controls both centered coefficients needed for the
sharp cross term. -/
theorem explicit_contact_cross_constants (b : ℝ)
    (hb : b^2 = (7*Real.sqrt 13-23)/8) :
    let w := exceptionalPoint (Real.sqrt 13) b
    ‖w^2-1‖ ≤ (11/10 : ℝ) ∧
      ‖(contactChi (Real.sqrt 13) : ℂ)*(w^2-1)+2*(1-w)‖ ≤ 26 := by
  let r := Real.sqrt 13
  let χ := contactChi r
  let w := exceptionalPoint r b
  change ‖w^2-1‖ ≤ (11/10 : ℝ) ∧ ‖(χ : ℂ)*(w^2-1)+2*(1-w)‖ ≤ 26
  have hr : r^2 = 13 := Real.sq_sqrt (by norm_num)
  have hb' : b^2 = (7*r-23)/8 := hb
  have hlo : (36055 : ℝ)/10000 ≤ r := sqrtThirteen_bounds.1.le
  have hhi : r ≤ (36056 : ℝ)/10000 := sqrtThirteen_bounds.2.le
  have h₁ : Complex.normSq (w+1) = (r-3)/2 := by
    simp [w, exceptionalPoint, Complex.normSq_apply]
    linear_combination hb' + (1/16 : ℝ)*hr
  have h₂ : Complex.normSq (w-1) = (11-r)/2 := by
    simp [w, exceptionalPoint, Complex.normSq_apply]
    linear_combination hb' + (1/16 : ℝ)*hr
  have h₃ : Complex.normSq ((χ : ℂ)*(w+1)-2) = (r-3)/2*χ^2 - (r-3)*χ + 4 := by
    simp [w, exceptionalPoint, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    linear_combination χ^2*hb' + (χ^2/16)*hr
  have hb1 : (r-3)/2 ≤ (303/1000 : ℝ) := by linarith
  have hb2 : (11-r)/2 ≤ (37/10 : ℝ) := by linarith
  have hχ := abs_le.mpr ⟨explicit_contactChi_bounds.1,
    explicit_contactChi_bounds.2.trans (by norm_num : (-109/5 : ℝ) ≤ 22)⟩
  have hχ' := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 22)).2 hχ
  rw [sq_abs] at hχ'
  have hχ'' : -χ ≤ 22 := by linarith only [explicit_contactChi_bounds.1]
  have h₃' : (r-3)/2*χ^2 - (r-3)*χ + 4 ≤ 165 := by
    have h := mul_le_mul hb1 hχ' (sq_nonneg χ) (by norm_num : (0 : ℝ) ≤ 303/1000)
    have h' := mul_le_mul (show r-3 ≤ (303/500 : ℝ) by linarith) hχ''
      (show 0 ≤ -χ by linarith only [explicit_contactChi_bounds.2])
      (by norm_num : (0 : ℝ) ≤ 303/500)
    nlinarith only [h,h']
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 11/10)).1
    rw [← Complex.normSq_eq_norm_sq, show w^2-1 = (w-1)*(w+1) by ring, Complex.normSq_mul, h₂, h₁]
    have h := mul_le_mul hb2 hb1 (by linarith : 0 ≤ (r-3)/2) (by norm_num : (0 : ℝ) ≤ 37/10)
    linarith only [h]
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 26)).1
    rw [← Complex.normSq_eq_norm_sq,
      show (χ : ℂ)*(w^2-1)+2*(1-w) = (w-1)*((χ : ℂ)*(w+1)-2) by ring,
      Complex.normSq_mul]
    have h := mul_le_mul (show Complex.normSq (w-1) ≤ 37/10 by rw [h₂]; exact hb2)
      (show Complex.normSq ((χ : ℂ)*(w+1)-2) ≤ 165 by rw [h₃]; exact h₃')
      (Complex.normSq_nonneg _) (by norm_num : (0 : ℝ) ≤ 37/10)
    linarith only [h]

/-- The mean part of a kernel vector contributes nothing against centered
square corrections. This bound is for the cross term in the three-contact
average, after the imaginary correction has canceled by conjugation. -/
theorem centered_contact_cross_bound (B : ℝ) (b e : Fin 3 → ℝ) (U V W : ℂ)
    (he : ∑ i, e i = 0) (hV : ‖V‖ ≤ 26) (hW : ‖W‖ ≤ 11/10) :
    |gamma^2*((2/3)*∑ i, (star ((B : ℂ)*U+(b i : ℂ)*V)*((e i : ℂ)*W)).re)| ≤
      (29 : ℝ)*Real.sqrt (∑ i, (b i)^2)*Real.sqrt (∑ i, (e i)^2) := by
  let L := (star V*W).re
  let R := ∑ i, b i*e i
  have hs (i : Fin 3) :
      (star ((B : ℂ)*U+(b i : ℂ)*V)*((e i : ℂ)*W)).re =
      (B*(star U*W).re)*e i + L*(b i*e i) := by
    simp [L, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, star_add, star_mul]
    ring
  simp_rw [hs, sum_add_distrib, ← mul_sum,he,mul_zero,zero_add]
  change |gamma^2*(2/3*(L*R))| ≤ _
  have hL : |L| ≤ 26*(11/10) := by
    change |(star V*W).re| ≤ _
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_star]
    exact mul_le_mul hV hW (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 26)
  have hR : |R| ≤ Real.sqrt (∑ i, (b i)^2)*Real.sqrt (∑ i, (e i)^2) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
    rw [sq_abs,mul_pow,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact sum_mul_sq_le_sq_mul_sq univ b e
  have hG : gamma^2 ≤ (1517/1000 : ℝ) := by
    rw [gamma_sq]
    linarith only [sqrtThirteen_bounds.2]
  have ha : (|L| * |R|) ≤ (26*(11/10))*
      (Real.sqrt (∑ i, (b i)^2)*Real.sqrt (∑ i, (e i)^2)) :=
    mul_le_mul hL hR (abs_nonneg _) (by norm_num)
  have hb := mul_le_mul hG ha (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num : (0 : ℝ) ≤ 1517/1000)
  simp only [abs_mul, abs_of_nonneg (sq_nonneg gamma), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2/3)]
  nlinarith only [hb, mul_nonneg
    (Real.sqrt_nonneg (∑ i, (b i)^2)) (Real.sqrt_nonneg (∑ i, (e i)^2))]

/-- The conjugate contact has the conjugate real response and the
opposite conjugate imaginary response. Consequently the average squared
energy loses at most the centered cross bound. -/
theorem paired_contact_cross_energy (B : ℝ) (b e : Fin 3 → ℝ) (U V W : ℂ)
    (Y : Fin 3 → ℂ) (he : ∑ i, e i = 0) (hV : ‖V‖ ≤ 26) (hW : ‖W‖ ≤ 11/10) :
    let K (i : Fin 3) := (B : ℂ)*U+(b i : ℂ)*V
    let R (i : Fin 3) := (e i : ℂ)*W
    gamma^2*((∑ i, ‖K i‖^2)/3) -
      (29 : ℝ)*Real.sqrt (∑ i, (b i)^2)*Real.sqrt (∑ i, (e i)^2) ≤
      gamma^2*((∑ i, (‖K i+R i+Complex.I*Y i‖^2+
        ‖star (K i+R i)+Complex.I*star (Y i)‖^2))/6) := by
  dsimp only
  let K (i : Fin 3) := (B : ℂ)*U+(b i : ℂ)*V
  let R (i : Fin 3) := (e i : ℂ)*W
  have hpoint (i : Fin 3) :
      2*‖K i‖^2+4*(star (K i)*R i).re ≤
        ‖K i+R i+Complex.I*Y i‖^2+‖star (K i+R i)+Complex.I*star (Y i)‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    rw [show star (K i+R i)+Complex.I*star (Y i) =
        star (K i+R i-Complex.I*Y i) by
        simp [star_sub,star_mul,Complex.star_def]; ring,
      show Complex.normSq (star (K i+R i-Complex.I*Y i)) =
        Complex.normSq (K i+R i-Complex.I*Y i) by exact Complex.normSq_conj _]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      Complex.star_def]
    nlinarith only [sq_nonneg (R i).re,sq_nonneg (R i).im,
      sq_nonneg (Y i).re,sq_nonneg (Y i).im]
  have hs := sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => hpoint i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  have hg := mul_le_mul_of_nonneg_left hs (sq_nonneg gamma)
  have hab : -(29 : ℝ)*Real.sqrt (∑ i, (b i)^2)*Real.sqrt (∑ i, (e i)^2) ≤
    gamma^2*(2/3*∑ i, (star (K i)*R i).re) := by
    simpa only [neg_mul] using
      (abs_le.mp (centered_contact_cross_bound B b e U V W he hV hW)).1
  change gamma^2*((∑ i, ‖K i‖^2)/3) -
      (29 : ℝ)*Real.sqrt (∑ i, (b i)^2)*Real.sqrt (∑ i, (e i)^2) ≤
      gamma^2*((∑ i, (‖K i+R i+Complex.I*Y i‖^2+
        ‖star (K i+R i)+Complex.I*star (Y i)‖^2))/6)
  nlinarith only [hg,hab]

end Tridisk.ContactGeometry

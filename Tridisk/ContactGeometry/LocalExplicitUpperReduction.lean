import Tridisk.ContactGeometry.PinnedPooledCorner
import Tridisk.ContactGeometry.ExplicitQuadraticContacts
import Tridisk.FiniteMoments.PinnedNormingCorner
import Tridisk.FiniteMoments.PinnedNormAlgebra
import Tridisk.ContactGeometry.LocalChartDistance

/-! Ordinary-coefficient pairings used by the explicit local pinned estimate.
The off-diagonal coefficients are counted once, with the factor two
converting from the real matrix chart to the ordinary monomial chart. -/

namespace Tridisk.ContactGeometry

open Finset MvPolynomial Tridisk.FiniteMoments
open scoped ENNReal InnerProductSpace

noncomputable def explicitLinearCoeff (a : Fin 17 → ℝ) : Fin 3 → ℂ :=
  ![chartCoefficient a 1,chartCoefficient a 2,chartCoefficient a 3]

private noncomputable def squares (a : Fin 17 → ℝ) : Fin 3 → ℝ := ![a 4,a 5,a 6]
private noncomputable def rMix (a : Fin 17 → ℝ) : Fin 3 → ℝ := ![a 9/2,a 8/2,a 7/2]
private noncomputable def iMix (a : Fin 17 → ℝ) : Fin 3 → ℝ := ![a 16/2,a 15/2,a 14/2]
private noncomputable def fullMix (a : Fin 17 → ℝ) : Fin 3 → ℂ :=
  fun i => 2*((rMix a i : ℂ)+Complex.I*(iMix a i : ℂ))

/-- Off-diagonal corner errors in the opposite-coordinate ordering. -/
noncomputable def explicitMixedError (F : Polynomial 3 →ₗ[ℂ] ℂ) : Fin 3 → ℂ :=
  ![F (X 1*X 2)+1/2,F (X 0*X 2)+1/2,F (X 0*X 1)+1/2]
noncomputable def explicitDiagonalError (F : Polynomial 3 →ₗ[ℂ] ℂ) : Fin 3 → ℂ :=
  fun i => F (X i*X i)-1

private noncomputable def c₂ (v : Fin 3 → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖^2)
private noncomputable def r₂ (v : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, (v i)^2)
private noncomputable def cp (v w : Fin 3 → ℂ) : ℝ := ∑ i, (v i*w i).re
private noncomputable def rp (v w : Fin 3 → ℝ) : ℝ := ∑ i, v i*w i

private theorem cp_bound (v w : Fin 3 → ℂ) : cp v w ≤ c₂ v*c₂ w := by
  unfold cp c₂
  exact (sum_le_sum fun i _ => (Complex.re_le_norm _).trans_eq (norm_mul _ _)).trans
    (Real.sum_mul_le_sqrt_mul_sqrt univ _ _)

private theorem r₂_ofReal (v : Fin 3 → ℝ) : c₂ (fun i => (v i : ℂ)) = r₂ v := by
  simp [c₂,r₂,Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem rp_im_neg_bound (v : Fin 3 → ℝ) (w : Fin 3 → ℂ) :
    -rp v (fun i => (w i).im) ≤ r₂ v*c₂ w := by
  have h := cp_bound (fun i => (v i : ℂ)*Complex.I) w
  have he : c₂ (fun i => (v i : ℂ)*Complex.I) = r₂ v := by
    simp [c₂,r₂,Complex.norm_real,Real.norm_eq_abs,norm_mul,sq_abs]
  rw [he] at h
  simpa only [cp,rp,← sum_neg_distrib, Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im, mul_one,mul_zero,zero_mul,add_zero,
    zero_add,sub_zero,zero_sub] using h

private theorem rp_re_nonpos_bound (v : Fin 3 → ℝ) (w : Fin 3 → ℂ) {A D : ℝ}
    (hA : 0 ≤ A) (hv : ∀ i, |v i| ≤ A)
    (hw : ∀ i, (w i).re ≤ 0) (hD : ∑ i, -(w i).re ≤ D) :
    rp v (fun i => (w i).re) ≤ A*D := by
  unfold rp
  calc
    _ ≤ ∑ i, A*(-(w i).re) := by
      apply sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hv i)) (neg_nonneg.mpr (hw i))
      simpa only [neg_mul_neg] using h
    _ = A*(∑ i, -(w i).re) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hA

private theorem c₂_sq (v : Fin 3 → ℂ) : (c₂ v)^2 = ∑ i, ‖v i‖^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
private theorem r₂_sq (v : Fin 3 → ℝ) : (r₂ v)^2 = ∑ i, (v i)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

private theorem chart_energy_identity (a : Fin 17 → ℝ) :
    ‖chartCoefficient a 0‖^2+(c₂ (explicitLinearCoeff a))^2+(r₂ (squares a))^2+
      (c₂ (fullMix a))^2 = (chartDistance a)^2 := by
  rw [c₂_sq,c₂_sq,r₂_sq]
  rw [show (chartDistance a)^2 = ∑ j, (a j)^2 from
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← chart_coefficient_sum_sq]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Fin.sum_univ_succ, explicitLinearCoeff,squares,fullMix,rMix,iMix,chartCoefficient,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im]
  ring

private theorem chart_error (F : Polynomial 3 →ₗ[ℂ] ℂ) (a : Fin 17 → ℝ) :
    (F (contactPolynomial a)).re =
      (chartCoefficient a 0*F 1).re+(modelChartValue a).re+
      cp (explicitLinearCoeff a) (fun i => F (X i))+
      rp (squares a) (fun i => (explicitDiagonalError F i).re)+
      cp (fullMix a) (explicitMixedError F) := by
  rw [contactPolynomial_eq_coeff_sum,map_sum,modelChartValue_six]
  simp [cp,rp,explicitLinearCoeff,squares,fullMix,rMix,iMix,explicitDiagonalError,
    explicitMixedError,contactMonomial,chartCoefficient,Fin.sum_univ_succ,
    map_smul,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  ring

private theorem mean_and_center (a : Fin 17 → ℝ) :
    let B := squareMean (rMix a)
    let U := fun i => fullMix a i-(2*(B : ℂ))
    (c₂ U)^2+12*B^2 = (c₂ (fullMix a))^2 := by
  simp only [c₂_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Fin.sum_univ_three,fullMix,rMix,iMix,squareMean,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

private theorem mix_split (F : Polynomial 3 →ₗ[ℂ] ℂ) (a : Fin 17 → ℝ) :
    cp (fullMix a) (explicitMixedError F) =
      2*squareMean (rMix a)*(∑ i, (explicitMixedError F i).re) +
      cp (fun i => fullMix a i-(2*(squareMean (rMix a) : ℂ))) (explicitMixedError F) := by
  simp [cp,Fin.sum_univ_three,Complex.mul_re,Complex.sub_re,Complex.sub_im]
  ring

private theorem centered_pairing (F : Polynomial 3 →ₗ[ℂ] ℂ) (a : Fin 17 → ℝ) :
    cp (fun i => fullMix a i-(2*(squareMean (rMix a) : ℂ))) (explicitMixedError F) =
      rp (fun i => 2*(rMix a i-squareMean (rMix a))) (fun i => (explicitMixedError F i).re) -
      rp (fun i => 2*iMix a i) (fun i => (explicitMixedError F i).im) := by
  simp [cp,rp,Fin.sum_univ_three,fullMix,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

private theorem rp_re_bound (v : Fin 3 → ℝ) (w : Fin 3 → ℂ) :
    rp v (fun i => (w i).re) ≤ r₂ v*c₂ w := by
  have h := cp_bound (fun i => (v i : ℂ)) w
  simpa only [cp,rp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,r₂_ofReal] using h

private theorem c₂_nonneg (v : Fin 3 → ℂ) : 0 ≤ c₂ v := Real.sqrt_nonneg _
private theorem r₂_nonneg (v : Fin 3 → ℝ) : 0 ≤ r₂ v := Real.sqrt_nonneg _

private theorem abs_entry (v : Fin 3 → ℝ) (i : Fin 3) : |v i| ≤ r₂ v := by
  apply (sq_le_sq₀ (abs_nonneg _) (r₂_nonneg _)).mp
  rw [sq_abs,r₂_sq]
  exact single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i)

/-- Sharp pooled moment pairing bounds (R2 and R3) for the actual monomial
coefficient chart. No occurrence of the pinned norm is assumed here. -/
theorem explicit_chart_moment_pairings
    (F : Polynomial 3 →ₗ[ℂ] ℂ) (a : Fin 17 → ℝ) (d δ s : ℝ)
    (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hg : (modelChartValue a).re = 0)
    (hconst : ‖F 1‖ ≤ 1)
    (hL : c₂ (fun i => F (X i)) ≤ 19*Real.sqrt d)
    (hD : c₂ (explicitDiagonalError F) ≤ 3*Real.sqrt d)
    (hM : c₂ (explicitMixedError F) ≤ (711/100)*Real.sqrt d)
    (hNeg : ∀ i, (explicitDiagonalError F i).re ≤ 0)
    (hRealD : (∑ i, -(explicitDiagonalError F i).re) ≤ 5*d)
    (hRealM : |∑ i, (explicitMixedError F i).re| ≤ 6*d)
    (hl : c₂ (explicitLinearCoeff a) ≤ δ/(109/500))
    (hi : r₂ (fun i => 2*iMix a i) ≤ 6*δ)
    (hb : r₂ (fun i => rMix a i-squareMean (rMix a)) ≤ s) :
    (F (contactPolynomial a)).re ≤ ‖chartCoefficient a 0‖+
      Real.sqrt 482 * chartDistance a * Real.sqrt d ∧
    (F (contactPolynomial a)).re ≤ ‖chartCoefficient a 0‖+
      9*chartDistance a*d+(10*chartDistance a+88*δ)*Real.sqrt d ∧
    (F (contactPolynomial a)).re ≤ ‖chartCoefficient a 0‖+
      9*chartDistance a*d+(20*s+148*δ)*Real.sqrt d := by
  let ε := chartDistance a
  let B := squareMean (rMix a)
  let U := fun i => fullMix a i-(2*(B : ℂ))
  have he := chart_energy_identity a
  have hε := chartDistance_nonneg a
  have hεA : r₂ (squares a) ≤ ε := by
    apply (sq_le_sq₀ (r₂_nonneg _) hε).mp
    dsimp [ε]
    nlinarith only [he,sq_nonneg ‖chartCoefficient a 0‖,sq_nonneg (c₂ (explicitLinearCoeff a)),
      sq_nonneg (c₂ (fullMix a))]
  have hεM : c₂ (fullMix a) ≤ ε := by
    apply (sq_le_sq₀ (c₂_nonneg _) hε).mp
    dsimp [ε]
    nlinarith only [he,sq_nonneg ‖chartCoefficient a 0‖,sq_nonneg (c₂ (explicitLinearCoeff a)),
      sq_nonneg (r₂ (squares a))]
  have hU : c₂ U ≤ c₂ (fullMix a) := by
    apply (sq_le_sq₀ (c₂_nonneg _) (c₂_nonneg _)).mp
    dsimp [U,B]
    nlinarith only [mean_and_center a,sq_nonneg (squareMean (rMix a))]
  have hB : 3*|B| ≤ ε := by
    apply (sq_le_sq₀ (by positivity) hε).mp
    have h := (sq_le_sq₀ (c₂_nonneg _) hε).mpr hεM
    have he' : (c₂ U)^2+12*B^2 = (c₂ (fullMix a))^2 := mean_and_center a
    rw [mul_pow,sq_abs]
    nlinarith only [h,he',sq_nonneg (c₂ U),sq_nonneg B]
  have hc : (chartCoefficient a 0*F 1).re ≤ ‖chartCoefficient a 0‖ :=
    (Complex.re_le_norm _).trans (by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hconst (norm_nonneg _) |>.trans_eq (mul_one _))
  have hLin := (cp_bound (explicitLinearCoeff a) (fun i => F (X i))).trans
    (mul_le_mul_of_nonneg_left hL (c₂_nonneg _))
  have hLin' : cp (explicitLinearCoeff a) (fun i => F (X i)) ≤ 88*δ*Real.sqrt d := by
    have hh := mul_le_mul_of_nonneg_right hl (show 0 ≤ 19*Real.sqrt d by positivity)
    nlinarith only [hLin,hh,mul_nonneg hδ (Real.sqrt_nonneg d)]
  have hDRe := rp_re_nonpos_bound (squares a) (explicitDiagonalError F) hε
    (fun i => (abs_entry _ i).trans hεA) hNeg hRealD
  have hMean : 2*B*(∑ i, (explicitMixedError F i).re) ≤ 4*ε*d := by
    have h := le_abs_self (2*B*(∑ i, (explicitMixedError F i).re))
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    have hh := mul_le_mul_of_nonneg_left hRealM (show 0 ≤ 2*|B| by positivity)
    have hbb := mul_le_mul_of_nonneg_right hB hd
    nlinarith only [h,hh,hbb]
  have hMixedCoarse := (cp_bound U (explicitMixedError F)).trans
    (mul_le_mul (hU.trans hεM) hM (c₂_nonneg _) hε)
  have hRe0 := (rp_re_bound (fun i => 2*(rMix a i-B)) (explicitMixedError F))
  have hScale : r₂ (fun i => 2*(rMix a i-B)) ≤ 2*s := by
    have hh : r₂ (fun i => 2*(rMix a i-B)) = 2*r₂ (fun i => rMix a i-B) := by
      simp_rw [r₂,mul_pow,← mul_sum]
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2^2),Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
    rw [hh]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have hRe' := hRe0.trans (mul_le_mul hScale hM (c₂_nonneg _) (by positivity : 0 ≤ 2*s))
  have hIm' := (rp_im_neg_bound (fun i => 2*iMix a i) (explicitMixedError F)).trans
    (mul_le_mul hi hM (c₂_nonneg _) (by positivity : 0 ≤ 6*δ))
  have hD0 := (rp_re_bound (squares a) (explicitDiagonalError F)).trans
    (mul_le_mul_of_nonneg_left hD (r₂_nonneg _))
  have hM0 := (cp_bound (fullMix a) (explicitMixedError F)).trans
    (mul_le_mul_of_nonneg_left hM (c₂_nonneg _))
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3))
    (![c₂ (explicitLinearCoeff a),r₂ (squares a),c₂ (fullMix a)])
    (![19,3,(711/100 : ℝ)])
  simp only [Fin.sum_univ_three] at hCS
  have hFirst : Real.sqrt ((c₂ (explicitLinearCoeff a))^2+(r₂ (squares a))^2+
      (c₂ (fullMix a))^2) ≤ ε := by
    rw [show ε = Real.sqrt (ε^2) from (Real.sqrt_sq hε).symm]
    apply Real.sqrt_le_sqrt
    nlinarith only [he,sq_nonneg ‖chartCoefficient a 0‖]
  have hSecond : Real.sqrt ((19:ℝ)^2+3^2+(711/100)^2) ≤ Real.sqrt 482 :=
    Real.sqrt_le_sqrt (by norm_num)
  have hProduct := mul_le_mul hFirst hSecond (by positivity) hε
  have hsum : c₂ (explicitLinearCoeff a)*19+r₂ (squares a)*3+
      c₂ (fullMix a)*(711/100) ≤ ε*Real.sqrt 482 := hCS.trans hProduct
  have hsum' := mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg d)
  have hFormula := chart_error F a
  rw [hg,add_zero] at hFormula
  change _ ≤ _ ∧ _ ≤ ‖chartCoefficient a 0‖+9*ε*d+_ ∧
    _ ≤ ‖chartCoefficient a 0‖+9*ε*d+_
  constructor
  · nlinarith only [hFormula,hc,hLin,hD0,hM0,hsum']
  constructor
  · rw [mix_split] at hFormula
    change _ = _+rp _ _+(2*B*(∑ i, (explicitMixedError F i).re)+cp U _) at hFormula
    nlinarith only [hFormula,hc,hLin',hDRe,hMean,hMixedCoarse,mul_nonneg hε (Real.sqrt_nonneg d)]
  · rw [mix_split,centered_pairing F a] at hFormula
    nlinarith only [hFormula,hc,hLin',hDRe,hMean,hRe',hIm',
      mul_nonneg hs (Real.sqrt_nonneg d),mul_nonneg hδ (Real.sqrt_nonneg d)]


/-- The linear and real/imaginary quadratic corrections at the same corner.
The centered real square correction uses the linear-in-defect real moments. -/
theorem explicit_chart_correction_pairing
    (F : Polynomial 3 →ₗ[ℂ] ℂ) (a : Fin 17 → ℝ) (k e : Fin 3 → ℝ)
    (d δ : ℝ) (_hd : 0 ≤ d) (hδ : 0 ≤ δ) (hg : (modelChartValue a).re = 0)
    (hconst : ‖F 1‖ ≤ 1)
    (hA : ∀ i, squares a i = k i+e i)
    (hB : rMix a = kernelMixed (Real.sqrt 13) k)
    (he : r₂ e ≤ 16*δ)
    (hl : c₂ (explicitLinearCoeff a) ≤ δ/(109/500))
    (hi : r₂ (fun i => 2*iMix a i) ≤ 6*δ)
    (hL : c₂ (fun i => F (X i)) ≤ 19*Real.sqrt d)
    (hM : c₂ (explicitMixedError F) ≤ (711/100)*Real.sqrt d)
    (hNeg : ∀ i, (explicitDiagonalError F i).re ≤ 0)
    (hRealD : (∑ i, -(explicitDiagonalError F i).re) ≤ 5*d) :
    (F (contactPolynomial a)).re ≤
      (F (contactPolynomial (chartVector (Real.sqrt 13) k))).re+
        ‖chartCoefficient a 0‖+80*δ*d+148*δ*Real.sqrt d := by
  let K := chartVector (Real.sqrt 13) k
  have hK : (modelChartValue K).re = 0 := by
    rw [modelChartValue_six]
    simp [K,chartCoefficient,chartVector,kernelMixed,squareMean,
      Complex.add_re,Complex.sub_re,Complex.div_re,Complex.div_im,Complex.normSq_apply]
    ring
  have hcK : chartCoefficient K 0 = 0 := by simp [K,chartCoefficient,chartVector]
  have hlK : explicitLinearCoeff K = 0 := by
    ext i; fin_cases i <;> simp [K,explicitLinearCoeff,chartCoefficient,chartVector]
  have hsK : squares K = k := by
    funext i; fin_cases i <;> simp [K,squares,chartVector]
  have hrK : rMix K = rMix a := by
    rw [hB]
    funext i; fin_cases i <;> simp [K,rMix,chartVector]
  have hiK : iMix K = 0 := by
    funext i; fin_cases i <;> simp [K,iMix,chartVector]
  have hDiag : rp (squares a) (fun i => (explicitDiagonalError F i).re) =
      rp (squares K) (fun i => (explicitDiagonalError F i).re)+
        rp e (fun i => (explicitDiagonalError F i).re) := by
    simp only [rp,hsK,hA,add_mul,sum_add_distrib]
  have hMixed : cp (fullMix a) (explicitMixedError F) =
      cp (fullMix K) (explicitMixedError F)-rp (fun i => 2*iMix a i)
        (fun i => (explicitMixedError F i).im) := by
    simp [cp,rp,fullMix,hrK,hiK,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Fin.sum_univ_three]
  have hDiagBound := rp_re_nonpos_bound e (explicitDiagonalError F)
    (show 0 ≤ 16*δ by positivity) (fun i => (abs_entry e i).trans he) hNeg hRealD
  have hLin := (cp_bound (explicitLinearCoeff a) (fun i => F (X i))).trans
    (mul_le_mul hl hL (c₂_nonneg _) (by positivity : 0 ≤ δ/(109/500)))
  have hIm := (rp_im_neg_bound (fun i => 2*iMix a i) (explicitMixedError F)).trans
    (mul_le_mul hi hM (c₂_nonneg _) (by positivity : 0 ≤ 6*δ))
  have hC : (chartCoefficient a 0*F 1).re ≤ ‖chartCoefficient a 0‖ :=
    (Complex.re_le_norm _).trans (by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hconst (norm_nonneg _)).trans_eq (mul_one _))
  have ha' := chart_error F a
  rw [hg,add_zero,hDiag,hMixed] at ha'
  have hk' := chart_error F K
  have hz : cp (explicitLinearCoeff K) (fun i => F (X i)) = 0 := by
    simp [hlK,cp]
  simp only [hK,hcK,zero_mul,Complex.zero_re,zero_add,hz,add_zero] at hk'
  change _ ≤ (F (contactPolynomial K)).re + ‖chartCoefficient a 0‖+80*δ*d+148*δ*Real.sqrt d
  nlinarith only [hDiagBound,hLin,hIm,hC,ha',hk',mul_nonneg hδ (Real.sqrt_nonneg d)]


set_option maxHeartbeats 1000000 in
/-- A single maximizing pinned corner yields all three defect inequalities
and the correction bound, with the same defect throughout. -/
theorem pinned_explicit_R234
    (a : Fin 17 → ℝ) (k e : Fin 3 → ℝ)
    (hg : (modelChartValue a).re = 0)
    (hbad : gamma*(polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal ≤
      (pinnedNorm 2 (equilateralPolynomial+contactPolynomial a)).toReal)
    (hA : ∀ i, chartSquares a i = k i+e i)
    (hB : chartMixedRe a = kernelMixed (Real.sqrt 13) k)
    (he : Real.sqrt (∑ i, (e i)^2) ≤
      16*((polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize))
    (hi : Real.sqrt (4*(∑ i, (chartMixedIm a i)^2)) ≤
      6*((polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize)) :
    let ε := chartDistance a
    let δ := (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize
    let s := Real.sqrt (centerEnergy k)
    ∃ d : ℝ, 0 ≤ d ∧
      d+(gamma-1)*δ ≤ Real.sqrt 482*ε*Real.sqrt d ∧
      (1-9*ε)*d+(gamma-1)*δ ≤ (10*ε+88*δ)*Real.sqrt d ∧
      (1-9*ε)*d+(gamma-1)*δ ≤ (20*s+148*δ)*Real.sqrt d ∧
      (pinnedNorm 2 (equilateralPolynomial+contactPolynomial a)).toReal ≤
        (pinnedNorm 2 (equilateralPolynomial+contactPolynomial (chartVector (Real.sqrt 13) k))).toReal+
          ‖chartCoefficient a 0‖+80*δ*d+148*δ*Real.sqrt d := by
  let p := equilateralPolynomial+contactPolynomial a
  let pk := equilateralPolynomial+contactPolynomial (chartVector (Real.sqrt 13) k)
  let T := (polydiskNorm p).toReal
  let B := (pinnedNorm 2 p).toReal
  let ε := chartDistance a
  let δ := T-equilateralSize
  let s := Real.sqrt (centerEnergy k)
  let M : ℝ := 3*(alpha+1)
  have hMc : gamma*equilateralSize = M := by
    unfold M equilateralSize
    field_simp [gamma_pos.ne']
  have hBad : gamma*T ≤ B := hbad
  have hTlocal : equilateralSize+‖chartCoefficient a 0‖ ≤ T := local_chart_lower hg
  have hCδ : ‖chartCoefficient a 0‖ ≤ δ := by dsimp [δ]; linarith only [hTlocal]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hCδ
  have hp : pinnedNorm 2 p ≠ 0 := by
    intro hp
    have hB0 : B = 0 := by simp [B,hp]
    have ht : 0 < T := by linarith only [hTlocal,equilateralSize_pos,norm_nonneg (chartCoefficient a 0)]
    exact (not_le_of_gt (mul_pos gamma_pos ht)) (hBad.trans_eq hB0)
  obtain ⟨G,hG,y,hy,hyw⟩ := exists_pinned_norming_corner 2 p hp
  let F : Polynomial 3 →ₗ[ℂ] ℂ :=
    (innerSL ℂ y).toLinearMap.comp (polynomialMomentLinear hG.posSemidef)
  let d := M-(F equilateralPolynomial).re
  obtain ⟨hd,hL,hD,hW,hNeg,hReD,hReW⟩ := pinned_equilateral_pooled_corner hG y hy
  have hD' : c₂ (explicitDiagonalError F) ≤ 3*Real.sqrt d := hD
  have hL' : c₂ (fun i => F (X i)) ≤ 19*Real.sqrt d := hL
  have hW' : c₂ (explicitMixedError F) ≤ (711/100)*Real.sqrt d := by
    unfold c₂ explicitMixedError
    rw [Fin.sum_univ_three]
    change Real.sqrt (‖F (X 1*X 2)+1/2‖^2+‖F (X 0*X 2)+1/2‖^2+
      ‖F (X 0*X 1)+1/2‖^2) ≤ _
    rw [show ‖F (X 1*X 2)+1/2‖^2+‖F (X 0*X 2)+1/2‖^2+‖F (X 0*X 1)+1/2‖^2 =
      ‖F (X 0*X 1)+1/2‖^2+‖F (X 0*X 2)+1/2‖^2+‖F (X 1*X 2)+1/2‖^2 by ring]
    change Real.sqrt (‖F (X 0*X 1)-(-1/2)‖^2+‖F (X 0*X 2)-(-1/2)‖^2+
      ‖F (X 1*X 2)-(-1/2)‖^2) ≤ (711/100)*Real.sqrt d at hW
    simpa only [neg_div,sub_neg_eq_add] using hW
  have hNeg' (i : Fin 3) : (explicitDiagonalError F i).re ≤ 0 := by
    have H := hNeg i
    change (F (X i*X i) - (if i=i then 1 else -1/2)).re ≤ 0 at H
    simpa only [if_pos rfl,explicitDiagonalError] using H
  have hReD' : (∑ i, -(explicitDiagonalError F i).re) ≤ 5*d := hReD
  have hReW' : |∑ i, (explicitMixedError F i).re| ≤ 6*d := by
    rw [Fin.sum_univ_three]
    change |(F (X 1*X 2)+1/2).re+(F (X 0*X 2)+1/2).re+(F (X 0*X 1)+1/2).re| ≤ _
    rw [show (F (X 1*X 2)+1/2).re+(F (X 0*X 2)+1/2).re+(F (X 0*X 1)+1/2).re =
      (F (X 0*X 1)+1/2).re+(F (X 0*X 2)+1/2).re+(F (X 1*X 2)+1/2).re by ring]
    change |(F (X 0*X 1)-(-1/2)).re+(F (X 0*X 2)-(-1/2)).re+
      (F (X 1*X 2)-(-1/2)).re| ≤ 6*d at hReW
    simpa only [neg_div,sub_neg_eq_add] using hReW
  have hConst : ‖F 1‖ ≤ 1 := by
    have h1 : pinnedMomentVector hG 1 = pinnedUnit hG := by
      simpa only [map_one, one_smul] using pinnedMomentVector_C hG (1 : ℂ)
    change ‖⟪y,pinnedMomentVector hG 1⟫_ℂ‖ ≤ 1
    rw [h1]
    exact (norm_inner_le_norm _ _ (𝕜 := ℂ)).trans (by rw [hy,pinnedUnit_norm,one_mul])
  have hlin : c₂ (explicitLinearCoeff a) ≤ δ/(109/500) :=
    explicit_linear_conditioning a hg
  have hi' : r₂ (fun i => 2*iMix a i) ≤ 6*δ := by
    unfold r₂
    simp_rw [mul_pow, ← mul_sum]
    simpa only [show (2:ℝ)^2=4 by norm_num] using hi
  have hb : r₂ (fun i => rMix a i-squareMean (rMix a)) ≤ s := by
    have hmean : squareMean (rMix a) = squareMean k := by
      rw [show rMix a = kernelMixed (Real.sqrt 13) k from hB]
      simp [kernelMixed,squareMean]; ring
    have heq (i : Fin 3) : rMix a i-squareMean (rMix a) = centerMixed k i := by
      rw [hmean,show rMix a = kernelMixed (Real.sqrt 13) k from hB]
      simp [centerMixed,kernelMixed]
    simp [r₂,s,centerEnergy,heq]
  obtain ⟨hR₂,hR₃c,hR₃f⟩ := explicit_chart_moment_pairings F a d δ s hd hδ
    (by positivity) hg hConst hL' hD' hW' hNeg' hReD' hReW' hlin hi' hb
  have hR₄ := explicit_chart_correction_pairing F a k e d δ hd hδ hg hConst hA hB he
    hlin hi' hL' hW' hNeg' hReD'
  have hBase : M-d = (F equilateralPolynomial).re := by dsimp only [d]; ring
  have hEq : B = M-d+(F (contactPolynomial a)).re := by
    rw [hBase]
    have h : (F p).re = B := hyw
    change (F (equilateralPolynomial+contactPolynomial a)).re = B at h
    rw [map_add,Complex.add_re] at h
    exact h.symm
  have hP : (F pk).re ≤ (pinnedNorm 2 pk).toReal := by
    change (⟪y,pinnedMomentVector hG pk⟫_ℂ).re ≤ (pinnedNorm 2 pk).toReal
    have h := ENNReal.toReal_mono (pinnedNorm_ne_top 2 pk) (pinnedMoment_le_pinnedNorm hG pk)
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h
    have hn := norm_inner_le_norm y (pinnedMomentVector hG pk) (𝕜 := ℂ)
    rw [hy,one_mul] at hn
    exact (Complex.re_le_norm (⟪y,pinnedMomentVector hG pk⟫_ℂ)).trans (hn.trans h)
  have hP' : B ≤ (pinnedNorm 2 pk).toReal+‖chartCoefficient a 0‖+80*δ*d+148*δ*Real.sqrt d := by
    let R : ℝ := ‖chartCoefficient a 0‖+80*δ*d+148*δ*Real.sqrt d
    have hFpk : (F pk).re = (F equilateralPolynomial).re +
        (F (contactPolynomial (chartVector (Real.sqrt 13) k))).re := by
      change (F (_+_)).re = _
      rw [map_add,Complex.add_re]
    have hCorr : (F (contactPolynomial a)).re ≤
        (F (contactPolynomial (chartVector (Real.sqrt 13) k))).re + R := by
      dsimp only [R]
      simpa [add_assoc] using hR₄
    calc
      B = M-d+(F (contactPolynomial a)).re := hEq
      _ ≤ M-d+((F (contactPolynomial (chartVector (Real.sqrt 13) k))).re+R) :=
        add_le_add_left hCorr _
      _ = (F pk).re+R := by rw [hBase,hFpk,add_assoc]
      _ ≤ (pinnedNorm 2 pk).toReal+R := add_le_add_right hP _
      _ = _ := by dsimp only [R]; ring
  have hsT : gamma*T = M+gamma*δ := by dsimp [δ]; linarith only [hMc]
  rw [hsT] at hBad
  refine ⟨d,hd,?_,?_,?_,hP'⟩
  · change d+(gamma-1)*δ ≤ Real.sqrt 482*ε*Real.sqrt d
    linarith only [hBad,hEq,hCδ,hR₂]
  · change (1-9*ε)*d+(gamma-1)*δ ≤ (10*ε+88*δ)*Real.sqrt d
    linarith only [hBad,hEq,hCδ,hR₃c]
  · change (1-9*ε)*d+(gamma-1)*δ ≤ (20*s+148*δ)*Real.sqrt d
    linarith only [hBad,hEq,hCδ,hR₃f]

end Tridisk.ContactGeometry

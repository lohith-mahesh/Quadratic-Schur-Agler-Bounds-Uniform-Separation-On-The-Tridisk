import Tridisk.ContactGeometry.WeightedCircumcircle
import Tridisk.ContactGeometry.TakagiMaximum
import Tridisk.ContactGeometry.SaturationRotation

/-! The exact strict 19/20 cap for the centered matrix on a saturated face. -/

namespace Tridisk.ContactGeometry

open Matrix MvPolynomial Complex
open scoped Matrix Matrix.L2OpNorm ComplexConjugate

private theorem weightedMean_sub {ι : Type*} [Fintype ι] (w : ι → ℝ) (x z : ι → ℂ) :
    weightedMean w (x-z)=weightedMean w x-weightedMean w z := by
  simp [weightedMean,Pi.sub_apply,mul_sub,smul_eq_mul,Finset.sum_sub_distrib]

private theorem weightedCenter_sub {ι : Type*} [Fintype ι] (w : ι → ℝ) (x z : ι → ℂ) :
    weightedCenter w (x-z)=weightedCenter w x-weightedCenter w z := by
  ext i
  simp only [weightedCenter,weightedMean_sub,Pi.sub_apply,smul_eq_mul]
  ring

private theorem exists_large_weight (w : Fin 3 → ℝ) (hW : ∑ i,w i=1) :
    ∃ j, 1/3≤w j := by
  by_contra! h
  simp only [Fin.sum_univ_three] at hW
  linarith [h 0,h 1,h 2]

private theorem perturb_center_variance (w : Fin 3 → ℝ) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (z : Torus 3) (j : Fin 3) (r : ℂ) (hr : ‖r‖=1) (hj : 1/3≤w j)
    (ht : w j * ‖r-1‖ = 1/10) :
    ∃ z' : Torus 3,
      weightedMean w z'.val = weightedMean w z.val + (w j : ℂ)*z.val j*(r-1) ∧
      ‖(weightedCenterEuclidean w z'.val-weightedCenterEuclidean w z.val)‖^2 ≤ 2*(1/10)^2 := by
  let z' : Torus 3 := ⟨Function.update z.val j (z.val j*r), by
    intro i
    by_cases he : i=j
    · subst i
      simp [norm_mul,z.property j,hr]
    · simp [Function.update_of_ne he,z.property i]⟩
  let δ := z.val j*(r-1)
  have hδ : z'.val-z.val=Pi.single j δ := by
    ext i
    by_cases he : i=j
    · subst i
      simp [z',δ]
      ring
    · simp [z',Function.update_of_ne he,Pi.single_apply,he]
  have hm : weightedMean w (Pi.single j δ)= (w j : ℂ)*δ := by
    simp [weightedMean,smul_eq_mul,Pi.single_apply,Finset.sum_ite_eq',mul_ite]
  refine ⟨z',?_,?_⟩
  · have H := weightedMean_sub w z'.val z.val
    rw [hδ,hm] at H
    dsimp [δ] at H
    linear_combination -H
  have hw' : 0≤w j := hw j
  have hn : ‖δ‖=‖r-1‖ := by simp [δ,norm_mul,z.property j]
  change ‖(WithLp.equiv 2 (Fin 3 → ℂ)).symm
    (weightedCenter w z'.val-weightedCenter w z.val)‖^2≤_
  rw [← weightedCenter_sub,hδ,PiLp.norm_sq_eq_of_L2]
  change (∑ i, ‖weightedCenter w (Pi.single j δ) i‖^2) ≤ _
  rw [weightedCenter_sum_norm_sq w hw hW]
  have hx : (∑ i,w i*‖(Pi.single j δ : Fin 3 → ℂ) i‖^2)=w j*‖r-1‖^2 := by
    rw [Finset.sum_eq_single j]
    · simp [hn]
    · intro i _ hi
      simp [Pi.single_apply,hi]
    · simp
  rw [hx,hm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw',hn,mul_pow]
  have hb : w j*(1-w j)≤2*(w j)^2 := by nlinarith [mul_le_mul_of_nonneg_right hj hw']
  calc
    _ = (w j*(1-w j))*‖r-1‖^2 := by ring
    _ ≤ 2*(w j)^2*‖r-1‖^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = _ := by rw [mul_assoc,← mul_pow,ht]

/-- Weighted-centered quadratics under a saturated torus scalar bound have
strictly smaller Euclidean operator norm than 19/20. -/
theorem saturated_centered_matrix_cap (w : Fin 3 → ℝ) (hw : ∀ i,0<w i)
    (hW : ∑ i,w i=1) (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm)
    (he : A *ᵥ (fun i => (Real.sqrt (w i) : ℂ))=0)
    (hreal : ∀ v : Fin 3 → ℝ, ‖matrixQuadratic A (fun i => (v i : ℂ))‖ ≤ (∑ i,(v i)^2)/2)
    (hs : ∀ z : Torus 3,
      ‖weightedMean w z.val‖ + ‖matrixQuadratic A (weightedCenter w z.val)‖ ≤ 1) :
    ‖A‖ < 19/20 := by
  by_contra! hR
  let r := ‖A‖
  have hR' : 19/20≤r := hR
  have hr : 0≤r := norm_nonneg _
  obtain ⟨x,hx,hAx⟩ := exists_takagiNorm_vector A hA
  obtain ⟨z,t,ht,hz⟩ := weighted_torus_of_takagi w hw hW A hA he hreal x hx (by linarith) hAx
  let u := weightedCenterEuclidean w z.val
  let m := weightedMean w z.val
  have hu : u=(t : ℂ) • x := hz
  have hU : A *ᵥ (u : Fin 3 → ℂ) = (r : ℂ) • pointwiseConj u := by
    rw [hu]
    rw [Matrix.mulVec_smul,hAx]
    ext i
    simp [pointwiseConj,smul_eq_mul]
    ring
  have huN : ‖u‖=t := by
    simp [hu,norm_smul,hx,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hv : ‖u‖^2=1-‖m‖^2 := weightedCenter_torus_norm_sq w (fun i => (hw i).le) hW z
  have hm : ‖m‖≤1/19 := by
    have hm1 : ‖m‖<1 := by rw [huN] at hv; nlinarith [sq_pos_of_pos ht,norm_nonneg m]
    have hh := hs z
    change ‖m‖+‖matrixQuadratic A u‖≤1 at hh
    rw [matrixQuadratic_takagi A u r hU,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr (sq_nonneg _)),hv] at hh
    have H : r*(1+‖m‖)≤1 := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hm1)
      have H : r*(1-‖m‖^2)≤1-‖m‖ := by linarith
      convert H using 1 <;> ring
    have hB := (mul_le_mul_of_nonneg_right hR' (by positivity : 0≤1+‖m‖)).trans H
    linarith only [hB]
  obtain ⟨j,hj⟩ := exists_large_weight w hW
  obtain ⟨ρ,hρ,heq,hlo,hhi⟩ := exists_saturation_rotation m (z.val j) (w j) (z.property j) hj hm
  obtain ⟨z',hm',hh⟩ := perturb_center_variance w (fun i => (hw i).le) hW z j ρ hρ hj heq
  let u' := weightedCenterEuclidean w z'.val
  let b := ‖weightedMean w z'.val‖
  have hbLo : 49/500≤b := by simpa [b,hm',m] using hlo
  have hbHi : b≤1/19+1/10 := by simpa [b,hm',m] using hhi
  have hu' : ‖u'‖^2=1-b^2 := weightedCenter_torus_norm_sq w (fun i => (hw i).le) hW z'
  have hh' : ‖u'-u‖^2≤2*(1/10)^2 := hh
  have hk : r*(‖u'‖^2-2*‖u'-u‖^2)≤‖matrixQuadratic A u'‖ := by
    simpa [r,add_sub_cancel_left] using matrixQuadratic_takagi_perturb_le A hA u (u'-u) hU
  have hScalar : ‖matrixQuadratic A u'‖≤1-b := by
    have H := hs z'
    change b + ‖matrixQuadratic A u'‖≤1 at H
    linarith only [H]
  have hf : r*(1-b^2-4*(1/10)^2)≤1-b := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hr) (hk.trans hScalar)
    rw [hu']
    linarith only [hh']
  exact saturation_perturbation_contradiction r b hR' hbLo hbHi hf

end Tridisk.ContactGeometry

import Tridisk.FreeCoordinate.LocalFreeScalar
import Tridisk.Homogeneous.EquilateralGram
import Tridisk.Foundations.QuadraticRealization
import Tridisk.MixedDegree.HomogeneousLift
import Mathlib.Algebra.MvPolynomial.Funext

/-! The free fourth coordinate exceeds the sharp homogeneous constant
arbitrarily close to the equilateral polynomial. -/

namespace Tridisk.FreeCoordinate

open MvPolynomial Filter
open scoped ENNReal Topology

private theorem quad_homogeneous {d : ℕ} (A : Fin d → Fin d → ℂ) :
    (quadraticPolynomial A).IsHomogeneous 2 := by
  unfold quadraticPolynomial
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact (isHomogeneous_C _ _).mul ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

theorem localFreePath_totalDegree_le (t : ℝ) : (localFreePath t).totalDegree ≤ 2 := by
  unfold localFreePath
  refine (totalDegree_add _ _).trans (max_le ((quad_homogeneous _).totalDegree_le) ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  unfold localFreeDirection
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (show (X (0 : Fin 3) - X 1 : Polynomial 3).IsHomogeneous 1 from
      (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)).totalDegree_le.trans (by decide)
  · have hi (i : Fin 3) : (X i ^ 2 : Polynomial 3).IsHomogeneous 2 :=
      isHomogeneous_X_pow i 2
    have hc (c : ℂ) : (C c : Polynomial 3).IsHomogeneous 0 :=
      isHomogeneous_C _ c
    exact ((hc 4).mul (((hi 0).neg.sub (hi 1)).add ((hc 2).mul (hi 2)))).totalDegree_le

theorem localFreePath_linear_coefficient (t : ℝ) :
    coeff (Finsupp.single (0 : Fin 3) 1) (localFreePath t) = (t : ℂ) := by
  let m : Fin 3 →₀ ℕ := Finsupp.single 0 1
  have hm : m.degree = 1 := Finsupp.degree_single _ _
  have hq : coeff m equilateralPolynomial = 0 :=
    (quad_homogeneous _).coeff_eq_zero (by simpa only [hm] using (by decide : (1:ℕ) ≠ 2))
  change coeff m (equilateralPolynomial + C (t : ℂ) * localFreeDirection) = _
  rw [coeff_add, hq, zero_add, coeff_C_mul]
  have hh : coeff m localFreeDirection = 1 := by
    have hX (i : Fin 3) : IsHomogeneous (X i ^ 2 : Polynomial 3) 2 :=
      isHomogeneous_X_pow i 2
    have hC (c : ℂ) : IsHomogeneous (C c : Polynomial 3) 0 := isHomogeneous_C _ c
    have hQ : IsHomogeneous (C 4 * (-(X 0)^2 - (X 1)^2 + C 2 * (X 2)^2) : Polynomial 3) 2 :=
      (hC 4).mul (((hX 0).neg.sub (hX 1)).add ((hC 2).mul (hX 2)))
    have hQzero := hQ.coeff_eq_zero (d := m) (by rw [hm]; decide)
    rw [localFreeDirection, coeff_add, hQzero, add_zero, coeff_sub]
    simp [m, coeff_X', Finsupp.single_eq_single_iff]
  rw [hh, mul_one]

theorem localFreePath_not_homogeneous {t : ℝ} (ht : t ≠ 0) :
    ¬(localFreePath t).IsHomogeneous 2 := by
  intro h
  have hzero := h.coeff_eq_zero (d := Finsupp.single 0 1)
    (by rw [Finsupp.degree_single]; decide)
  rw [localFreePath_linear_coefficient] at hzero
  exact ht (Complex.ofReal_eq_zero.mp hzero)

private noncomputable def localFreeMatrix (t : ℝ) : Fin 4 → Fin 4 → ℂ :=
  let u : ℂ := t
  ![![0, u/2, -u/2, 0],
    ![u/2, (alpha : ℂ) - 4*u, -1, -1],
    ![-u/2, -1, (alpha : ℂ) - 4*u, -1],
    ![0, -1, -1, (alpha : ℂ) + 8*u]]

private theorem pin_localFreeMatrix (t : ℝ) :
    pinLift (quadraticPolynomial (localFreeMatrix t)) = localFreePath t := by
  apply MvPolynomial.funext
  intro z
  rw [eval_pinLift, eval_quadraticPolynomial, localFreePath, map_add, map_mul, eval_C,
    equilateralPolynomial, eval_symmetricCoefficients]
  simp [localFreeMatrix, Fin.sum_univ_succ, symmetricQuadratic, localFreeDirection]
  ring

private theorem eval_quad_scale {d : ℕ} {q : Polynomial d} (hq : q.IsHomogeneous 2)
    (u : ℂ) (z : Fin d → ℂ) : eval (fun i => u*z i) q = u^2*eval z q := by
  obtain ⟨A, _, rfl⟩ := exists_symmetric_quadraticPolynomial q hq
  simp only [eval_quadraticPolynomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem pin_homogeneousLift_unique {d : ℕ} {p : Polynomial d}
    (hp : p.totalDegree ≤ 2) {q : Polynomial (d+1)} (hq : q.IsHomogeneous 2)
    (hpin : pinLift q = p) : homogeneousLift p = q := by
  apply MvPolynomial.funext
  intro z
  have h (w : Fin (d+1) → ℂ) (hw : w 0 ≠ 0) :
      eval w (homogeneousLift p) = eval w q := by
    rw [eval_homogeneousLift p hp w hw, ← hpin, eval_pinLift,
      ← eval_quad_scale hq]
    have harg : (fun i => w 0 * Fin.cases 1 (fun j => w j.succ / w 0) i) = w := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.cases_succ]
        field_simp
    rw [harg]
  by_cases hz : z 0 = 0
  · let f (a : ℂ) := eval (Function.update z 0 a) (homogeneousLift p)
    let g (a : ℂ) := eval (Function.update z 0 a) q
    have hu : Continuous (fun a : ℂ => Function.update z (0 : Fin (d+1)) a) :=
      continuous_const.update _ continuous_id
    have hf : Continuous f := (continuous_scalar_eval _).comp hu
    have hg : Continuous g := (continuous_scalar_eval _).comp hu
    have he : f =ᶠ[𝓝[≠] (0 : ℂ)] g := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact h _ (by simpa only [Function.update_self] using ha)
    have hzero := ((hf.continuousAt.eventuallyEq_nhd_iff_eventuallyEq_nhdNE
      hg.continuousAt).mp he).eq_of_nhds
    simpa only [f, g, ← hz, Function.update_eq_self] using hzero
  · exact h z hz

private theorem homogeneousLift_localFreePath (t : ℝ) :
    homogeneousLift (localFreePath t) = quadraticPolynomial (localFreeMatrix t) := by
  exact pin_homogeneousLift_unique (localFreePath_totalDegree_le t)
    (quad_homogeneous _) (pin_localFreeMatrix t)

private noncomputable def localFreeColumns : Fin 4 → Fin 2 → ℂ :=
  Fin.cases ![((Real.sqrt 3 / 2 : ℝ) : ℂ), -(1/2)]
    (fun i j => (equilateralVector i j : ℂ))

private theorem localFreeColumns_norm (i : Fin 4) :
    ∑ k, ‖localFreeColumns i k‖ ^ 2 ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [localFreeColumns, Fin.cases_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num [norm_neg, norm_div]
    nlinarith only [hs]
  · have h := equilateralGram_entry j j
    rw [if_pos rfl, equilateralGram] at h
    simp only [localFreeColumns, Fin.cases_succ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa only [pow_two] using h.le

private theorem localFreePairing (t : ℝ) :
    quadraticPairing (localFreeMatrix t) localFreeColumns =
      ((3 * (alpha+1) + Real.sqrt 3 * t : ℝ) : ℂ) := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  simp [quadraticPairing, localFreeMatrix, localFreeColumns, equilateralVector,
    Fin.sum_univ_succ, Fin.sum_univ_two]
  linear_combination ((alpha : ℂ)/2 + 1/2 + (t : ℂ)) * hs

private theorem localFreePath_freeNorm_ge (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (3*(alpha+1)+Real.sqrt 3*t) ≤ schurAglerNorm (homogeneousLift (localFreePath t)) := by
  have h := quadraticPairing_le_schurAglerNorm (localFreeMatrix t) localFreeColumns localFreeColumns_norm
  rw [← homogeneousLift_localFreePath, localFreePairing, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by
      have ha : 0 < alpha+1 := by linarith only [alpha_bounds.1]
      positivity)] at h
  exact h

/-- For every positive scale there is a shorter positive step on the explicit
affine coefficient path at which the free lift violates the gamma bound.
The fourth operator is free, not pinned. -/
theorem local_free_obstruction (η : ℝ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < η ∧ (localFreePath t).totalDegree ≤ 2 ∧
      ENNReal.ofReal gamma * polydiskNorm (localFreePath t) <
        schurAglerNorm (homogeneousLift (localFreePath t)) := by
  obtain ⟨ε,hε,hsmall⟩ := localFreePath_polydiskNorm_le
  let t := min (η / 2) ε
  have ht : 0 < t := lt_min (by linarith only [hη]) hε
  have htη : t < η := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hη])
  have hscalar := hsmall t ht.le (min_le_right _ _)
  have hslope : gamma * (7/5) < Real.sqrt 3 := by
    have hs : (173/100 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith only [gamma_bounds.2, hs]
  have hS : gamma * (3*(alpha+1)/gamma) = 3*(alpha+1) := by field_simp [gamma_pos.ne']
  refine ⟨t,ht,htη,localFreePath_totalDegree_le _,?_⟩
  calc
    _ ≤ ENNReal.ofReal gamma *
        ENNReal.ofReal (3*(alpha+1)/gamma+(7/5)*t) := mul_le_mul_left' hscalar _
    _ < ENNReal.ofReal (3*(alpha+1)+Real.sqrt 3*t) := by
      rw [← ENNReal.ofReal_mul gamma_pos.le]
      apply (ENNReal.ofReal_lt_ofReal_iff
        (by
          have ha : 0 < alpha+1 := by linarith only [alpha_bounds.1]
          positivity : 0 < 3*(alpha+1)+Real.sqrt 3*t)).2
      rw [mul_add, hS]
      linarith only [mul_lt_mul_of_pos_right hslope ht]
    _ ≤ _ := localFreePath_freeNorm_ge t ht.le

/-- A version in ordinary coefficient neighborhoods (the same radius may
be imposed on every monomial coefficient). -/
theorem local_free_obstruction_coefficients (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Polynomial 3, p.totalDegree ≤ 2 ∧ ¬p.IsHomogeneous 2 ∧
      (∀ m, ‖coeff m p - coeff m equilateralPolynomial‖ < ε) ∧
      ENNReal.ofReal gamma * polydiskNorm p < schurAglerNorm (homogeneousLift p) := by
  let D : ℝ := ∑ m ∈ localFreeDirection.support, ‖coeff m localFreeDirection‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD₁ : 0 < D+1 := by positivity
  obtain ⟨t,ht,htε,hd,hl⟩ := local_free_obstruction (ε/(D+1)) (div_pos hε hD₁)
  refine ⟨localFreePath t, hd, localFreePath_not_homogeneous ht.ne', ?_, hl⟩
  intro m
  have hc : ‖coeff m localFreeDirection‖ ≤ D := by
    by_cases hm : m ∈ localFreeDirection.support
    · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) hm
    · rw [not_mem_support_iff.mp hm, norm_zero]
      exact hD
  rw [localFreePath, coeff_add, coeff_C_mul, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left (hc.trans (by linarith)) ht.le).trans_lt
    ((lt_div_iff₀ hD₁).mp htε)

end Tridisk.FreeCoordinate

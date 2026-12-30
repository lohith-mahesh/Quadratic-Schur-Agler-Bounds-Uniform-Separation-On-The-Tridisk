import Tridisk.ContactGeometry.NormingAxisCoefficients
import Tridisk.ContactGeometry.NormingAxisSaturatedOperator
import Tridisk.MixedDegree.HomogeneousLift
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-! The middle-degree norming axis gives a saturated three-weight
homogeneous scalar model on the constant coordinate and the two
transverse coordinates. -/

namespace Tridisk.ContactGeometry

open Complex MvPolynomial
open scoped ENNReal

noncomputable def axisMiddlePolynomial
    (w : Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℂ) : Polynomial 3 :=
  X 0 * axisSaturatedLinear w + rename Fin.succ (pinLift (quadraticPolynomial B))

private theorem exists_unit_norm_add (a b : ℂ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖ζ*a+b‖ = ‖a‖+‖b‖ := by
  by_cases ha : a = 0
  · exact ⟨1,norm_one,by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨1,norm_one,by simp [hb]⟩
  have Ha : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ha)
  have Hb : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hb)
  let ζ : ℂ := (‖a‖ : ℂ)*b / ((‖b‖ : ℂ)*a)
  refine ⟨ζ, ?_, ?_⟩
  · dsimp [ζ]
    rw [norm_div,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _),
      mul_comm ‖b‖ ‖a‖,div_self (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb))]
  · rw [show ζ*a+b = (((‖a‖/‖b‖ + 1 : ℝ):ℂ))*b by
        dsimp [ζ]
        push_cast
        field_simp [Ha,Hb,ha]
        ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [add_mul,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hb),one_mul]

private noncomputable def transverseHomogeneousPart (A : Fin 3 → Fin 3 → ℂ) : Polynomial 3 :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    C (A i.succ j.succ) * (X i.succ - X 0) * (X j.succ - X 0)

private theorem transverseHomogeneousPart_homogeneous (A : Fin 3 → Fin 3 → ℂ) :
    (transverseHomogeneousPart A).IsHomogeneous 2 := by
  unfold transverseHomogeneousPart
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  have hi : (X i.succ - X 0 : Polynomial 3).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)
  have hj : (X j.succ - X 0 : Polynomial 3).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)
  exact ((isHomogeneous_C (Fin 3) _).mul hi).mul hj

theorem eval_axisSaturatedLinear (w : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    eval z (axisSaturatedLinear w) = (w 0 : ℂ) + ∑ i : Fin 2, (w i.succ : ℂ)*z i.succ := by
  rw [axisSaturatedLinear, Fin.sum_univ_succ]
  simp [transverseCoordinates]

theorem axisMiddleChart_of_degreeOne
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) (hA : ∀ i j, A i j = A j i)
    (hb : b 0 = 1) (h00 : A 0 0 = 0)
    (hbA : ∀ i : Fin 2, 2*A 0 i.succ = b i.succ ∧ (b i.succ).im = 0 ∧ 0 ≤ (b i.succ).re)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val (centeredQuadratic b A)‖ ≤ 1) :
    ∃ (w : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ), B.IsSymm ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ z : Torus 3,
        ‖∑ i, (w i : ℂ) * z.val i‖ + ‖eval z.val (quadraticPolynomial B)‖ ≤ 1) ∧
      centeredQuadratic b A = axisMiddlePolynomial w B := by
  let w : Fin 3 → ℝ := Fin.cases (1-∑ i : Fin 2, (b i.succ).re)
    (fun i => (b i.succ).re)
  obtain ⟨B, hBsym, hB⟩ := exists_symmetric_quadraticPolynomial (transverseHomogeneousPart A)
    (transverseHomogeneousPart_homogeneous A)
  have hbReal (i : Fin 2) : ((b i.succ).re : ℂ) = b i.succ := by
    apply Complex.ext <;> simp [(hbA i).2.1]
  have hform (z : Fin 3 → ℂ) :
      eval z (centeredQuadratic b A) =
        z 0*((w 0 : ℂ) + ∑ i : Fin 2, (w i.succ : ℂ)*z i.succ) +
        ∑ i : Fin 2, ∑ j : Fin 2, A i.succ j.succ * (z i.succ-1)*(z j.succ-1) := by
    rw [eval_centeredQuadratic]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hb,h00, zero_mul,zero_add,
      hA 1 0,hA 2 0,w, Fin.cases_zero,Fin.cases_succ]
    push_cast
    have hr1 : ((b 1).re : ℂ) = b 1 := hbReal 0
    have hr2 : ((b 2).re : ℂ) = b 2 := hbReal 1
    have h01 : b 1 = 2*A 0 1 := (hbA 0).1.symm
    have h02 : b 2 = 2*A 0 2 := (hbA 1).1.symm
    simp only [hr1,hr2]
    simp only [h01,h02,hA 1 0,hA 2 0]
    ring
  have hscalar (z : Fin 2 → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
      ‖(w 0 : ℂ)+∑ i : Fin 2, (w i.succ : ℂ)*z i‖ +
      ‖∑ i : Fin 2, ∑ j : Fin 2, A i.succ j.succ*(z i-1)*(z j-1)‖ ≤ 1 := by
    obtain ⟨ζ,hζ,hNorm⟩ := exists_unit_norm_add
      ((w 0 : ℂ)+∑ i : Fin 2, (w i.succ : ℂ)*z i)
      (∑ i : Fin 2, ∑ j : Fin 2, A i.succ j.succ*(z i-1)*(z j-1))
    let v : ClosedPolydisk 3 := ⟨Fin.cases ζ z,
      fun i => Fin.cases hζ.le (fun j => (hz j).le) i⟩
    have hh := h v
    rw [hform] at hh
    simpa only [v, Fin.cases_zero, Fin.cases_succ, hNorm] using hh
  have hwNonneg (i : Fin 3) : 0 ≤ w i := by
    refine Fin.cases ?_ (fun j => (hbA j).2.2) i
    have ht := hscalar (fun _ => -1) (by simp)
    have h1 : ‖(w 0 : ℂ)+∑ i : Fin 2, (w i.succ : ℂ)*(-1)‖ ≤ 1 :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans ht
    simp only [w,Fin.cases_zero,Fin.cases_succ] at h1 ⊢
    push_cast at h1
    rw [show (1-(∑ i : Fin 2, ((b i.succ).re : ℂ))) +
        (∑ i : Fin 2, ((b i.succ).re : ℂ)*(-1)) =
      ((1-2*∑ i : Fin 2, (b i.succ).re : ℝ) : ℂ) by
        push_cast; simp [Fin.sum_univ_succ]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le] at h1
    linarith [h1.1]
  have hwSum : (∑ i, w i) = 1 := by rw [Fin.sum_univ_succ]; simp [w]
  refine ⟨w,B,hBsym,hwNonneg,hwSum,fun z => ?_,?_⟩
  · let Z (i : Fin 2) := z.val i.succ / z.val 0
    have hz0 : z.val 0 ≠ 0 := by
      intro hz
      have hh := z.property 0
      rw [hz,norm_zero] at hh
      norm_num at hh
    have hZ (i : Fin 2) : ‖Z i‖ = 1 := by
      dsimp only [Z]
      rw [norm_div,z.property,z.property,div_one]
    have eqZ (i : Fin 2) : z.val i.succ = z.val 0 * Z i := by
      dsimp only [Z]
      rw [mul_comm,div_mul_cancel₀ _ hz0]
    have hL : (∑ i, (w i : ℂ)*z.val i) =
      z.val 0 * ((w 0 : ℂ)+∑ i : Fin 2, (w i.succ : ℂ)*Z i) := by
      rw [Fin.sum_univ_succ,mul_add,Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by rw [eqZ i]; ring
    have hQ : eval z.val (quadraticPolynomial B) =
      (z.val 0)^2 * ∑ i : Fin 2, ∑ j : Fin 2, A i.succ j.succ*(Z i-1)*(Z j-1) := by
      rw [hB]
      simp only [transverseHomogeneousPart,map_sum,map_mul,map_sub,eval_C,eval_X,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [eqZ i,eqZ j]
        ring
    rw [hL,hQ,norm_mul,norm_mul,norm_pow,z.property,one_pow,one_mul,one_mul]
    exact hscalar Z hZ
  · apply MvPolynomial.funext
    intro z
    rw [hform,axisMiddlePolynomial,map_add,map_mul,eval_X,eval_axisSaturatedLinear,
      eval_rename,eval_pinLift,hB]
    simp only [transverseHomogeneousPart,map_sum,map_mul,map_sub,eval_C,eval_X,
      Fin.cases_succ,Fin.cases_zero,Function.comp_apply]

end Tridisk.ContactGeometry


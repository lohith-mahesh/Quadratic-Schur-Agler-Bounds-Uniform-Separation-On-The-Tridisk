import Tridisk.FreeCoordinate.FourContactComparisonData
import Tridisk.FreeCoordinate.FourContactUnitContacts
import Tridisk.FreeCoordinate.PlanarWitness
import Tridisk.Foundations.TorusMaximum

/-! The exact four-contact coefficients retain a strict real planar corner
on the same free-coordinate contraction tuple. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped ENNReal

noncomputable def freeLiftMatrix (c : Fin 10 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![c 0, c 1 / 2, c 2 / 2, c 3 / 2],
    ![c 1 / 2, c 4, c 7 / 2, c 8 / 2],
    ![c 2 / 2, c 7 / 2, c 5, c 9 / 2],
    ![c 3 / 2, c 8 / 2, c 9 / 2, c 6]]

noncomputable def exactFreeLift : Polynomial 4 :=
  quadraticPolynomial (freeLiftMatrix (complexCoefficient exactCoefficient))

theorem planarCorner (c : Fin 10 → ℂ) :
    quadraticPairing (freeLiftMatrix c) planarWitness =
      c 0 - (c 1 + c 2 + c 7) / 2 + c 4 + c 5 + c 6 +
        (c 8 - c 9) * ((Real.sqrt 3 : ℂ) / 2) := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [quadraticPairing, freeLiftMatrix, planarWitness, Fin.sum_univ_succ]
  linear_combination ((c 4 + c 5 - c 7) / 4) * hs

theorem exact_planar_corner_gt :
    (1241 : ℝ) / 1000 <
      (quadraticPairing (freeLiftMatrix (complexCoefficient exactCoefficient)) planarWitness).re := by
  let D : ℝ := coefficientDenominator
  let n : Fin 20 → ℝ := fun j => scaledCoefficient j
  have hD : 0 < D := by
    change (0 : ℝ) < (coefficientDenominator : ℝ)
    exact_mod_cast coefficientDenominator_pos
  have hlo : (1732 : ℝ) / 1000 < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hn : (1241 : ℝ) * D < (cornerLowerNumerator : ℝ) := by
    change (1241 : ℝ) * (coefficientDenominator : ℝ) < (cornerLowerNumerator : ℝ)
    exact_mod_cast planar_corner_lower_exact.1
  have h89 : n 9 < n 8 := by
    change (scaledCoefficient 9 : ℝ) < (scaledCoefficient 8 : ℝ)
    exact_mod_cast planar_corner_lower_exact.2
  have hC (j : Fin 10) :
      (complexCoefficient exactCoefficient j).re = n (Fin.castAdd 10 j) / D := rfl
  have hleft (j : Fin 10) : (j.val : ℕ) < 20 := j.isLt.trans (by decide)
  have q (j : Fin 10) :
      (complexCoefficient exactCoefficient j).re = n ⟨j.val, hleft j⟩ / D := hC j
  have hn' : (1241 : ℝ) * D <
      1000 * n 0 - 500 * (n 1 + n 2 + n 7) +
      1000 * (n 4 + n 5 + n 6) + 866 * (n 8 - n 9) := by
    simpa only [cornerLowerNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat] using hn
  have hs := mul_lt_mul_of_pos_left hlo (sub_pos.mpr h89)
  rw [planarCorner]
  simp only [← Complex.ofReal_ofNat, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_div, mul_zero, sub_zero, q]
  change (1241 : ℝ) / 1000 <
    n 0 / D - (n 1 / D + n 2 / D + n 7 / D) / 2 +
    n 4 / D + n 5 / D + n 6 / D +
    (n 8 / D - n 9 / D) * (Real.sqrt 3 / 2)
  have he :
      n 0 / D - (n 1 / D + n 2 / D + n 7 / D) / 2 +
          n 4 / D + n 5 / D + n 6 / D +
          (n 8 / D - n 9 / D) * (Real.sqrt 3 / 2) =
        (n 0 - (n 1 + n 2 + n 7) / 2 + n 4 + n 5 + n 6 +
          (n 8 - n 9) * (Real.sqrt 3 / 2)) / D := by ring
  rw [he, lt_div_iff₀ hD]
  nlinarith only [hn', hs]

theorem exactFreeLift_agler_lower :
    ENNReal.ofReal (1241 / 1000 : ℝ) < schurAglerNorm exactFreeLift := by
  have h := quadraticPairing_le_schurAglerNorm
    (freeLiftMatrix (complexCoefficient exactCoefficient)) planarWitness planarWitness_subunit
  have hl : (1241 : ℝ) / 1000 <
      ‖quadraticPairing (freeLiftMatrix (complexCoefficient exactCoefficient)) planarWitness‖ :=
    exact_planar_corner_gt.trans_le (Complex.re_le_norm _)
  have hpos : 0 < ‖quadraticPairing (freeLiftMatrix (complexCoefficient exactCoefficient)) planarWitness‖ :=
    (by norm_num : (0 : ℝ) < 1241 / 1000).trans hl
  exact ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hl).trans_le h

theorem freeLift_eval (c : Fin 20 → ℝ) (z : Fin 4 → ℂ) (h₀ : z 0 ≠ 0) :
    MvPolynomial.eval z (quadraticPolynomial (freeLiftMatrix (complexCoefficient c))) =
      z 0 ^ 2 * evalQuadratic c ![z 1 / z 0, z 2 / z 0, z 3 / z 0] := by
  rw [eval_quadraticPolynomial]
  have h₁ := mul_div_cancel₀ (z 1) h₀
  have h₂ := mul_div_cancel₀ (z 2) h₀
  have h₃ := mul_div_cancel₀ (z 3) h₀
  generalize z 1 / z 0 = a at h₁ ⊢
  generalize z 2 / z 0 = b at h₂ ⊢
  generalize z 3 / z 0 = d at h₃ ⊢
  simp [freeLiftMatrix, evalQuadratic, pointMonomial, exponent, Fin.sum_univ_succ]
  rw [← h₁, ← h₂, ← h₃]
  ring

theorem exactFreeLift_scalar_le
    (h : ∀ p : Fin 3 → ℂ, (∀ j, ‖p j‖ = 1) → ‖evalQuadratic exactCoefficient p‖ ≤ 1) :
    polydiskNorm exactFreeLift ≤ 1 := by
  rw [polydiskNorm_eq_torusNorm]
  unfold torusNorm
  apply iSup_le
  intro z
  have h₀ : z.val 0 ≠ 0 := by
    intro hz
    simpa only [hz, norm_zero, zero_ne_one] using z.property 0
  rw [exactFreeLift, freeLift_eval _ _ h₀, norm_mul, norm_pow, z.property 0, one_pow, one_mul]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply h
  intro j
  have hn (i : Fin 4) : ‖z.val i‖ = 1 := z.property i
  fin_cases j <;> simp [norm_div, hn]

theorem exactFreeLift_separation
    (h : ∀ p : Fin 3 → ℂ, (∀ j, ‖p j‖ = 1) → ‖evalQuadratic exactCoefficient p‖ ≤ 1) :
    ENNReal.ofReal gamma * polydiskNorm exactFreeLift < schurAglerNorm exactFreeLift := by
  calc
    _ ≤ ENNReal.ofReal gamma * 1 := mul_le_mul_left' (exactFreeLift_scalar_le h) _
    _ < ENNReal.ofReal (1241 / 1000 : ℝ) := by
      rw [mul_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1241 / 1000)]
      linarith only [gamma_bounds.2]
    _ < _ := exactFreeLift_agler_lower

end Tridisk.FreeCoordinate.FourContact

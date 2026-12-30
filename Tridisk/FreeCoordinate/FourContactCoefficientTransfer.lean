import Tridisk.FreeCoordinate.FourContactComparisonData
import Tridisk.FreeCoordinate.FourContactUnitContacts

/-! The exact coefficient error transfers the base estimates of B.1
to the small-tilt stationary quadratic. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex
open scoped BigOperators

theorem sum_abs_divisions_lt {n : ℕ} (a b : Fin n → ℤ) (D S T : ℤ)
    (hD : 0 < D) (hS : 0 < S) (h : ∑ j, |S * a j - D * b j| < D * T) :
    ∑ j, |(a j : ℝ) / (D : ℝ) - (b j : ℝ) / (S : ℝ)| < (T : ℝ) / (S : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hR : ∑ j, |(S : ℝ) * a j - (D : ℝ) * b j| < (D : ℝ) * T := by exact_mod_cast h
  have hterm (j : Fin n) :
      |(a j : ℝ) / (D : ℝ) - (b j : ℝ) / (S : ℝ)| =
        |(S : ℝ) * a j - (D : ℝ) * b j| / ((D : ℝ) * S) := by
    rw [← abs_of_pos (mul_pos hD' hS'), ← abs_div]
    congr 1
    field_simp [hD'.ne', hS'.ne'] <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_div]
  apply (div_lt_iff₀ (mul_pos hD' hS')).2
  have he : (T : ℝ) / (S : ℝ) * ((D : ℝ) * S) = (D : ℝ) * T := by
    field_simp [hS'.ne'] <;> ring
  rw [he]
  exact hR

theorem evaluation_coefficient_distance (a b : Fin 20 → ℝ) (p : Fin 3 → ℂ)
    (hp : ∀ j, ‖p j‖ = 1) :
    ‖evalQuadratic a p - evalQuadratic b p‖ ≤ ∑ j, |a j - b j| := by
  unfold evalQuadratic
  rw [← Finset.sum_sub_distrib, Fin.sum_univ_add (a := 10) (b := 10), ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← sub_mul, norm_mul]
  have hm : ‖pointMonomial p m‖ = 1 := by
    simp [pointMonomial, norm_mul, norm_pow, hp]
  rw [hm, mul_one]
  simpa [complexCoefficient] using
    Complex.norm_le_abs_re_add_abs_im (complexCoefficient a m - complexCoefficient b m)

noncomputable def baseCoefficient (j : Fin 20) : ℝ :=
  (baseCoordinate j : ℝ) / 1000

noncomputable def baselineScale : ℝ := (transferNumerator : ℝ) / (transferScale : ℝ)

noncomputable def scaledBaseCoefficient (j : Fin 20) : ℝ := baselineScale * baseCoefficient j

theorem scaledBaseCoefficient_error :
    ∑ j, |exactCoefficient j - scaledBaseCoefficient j| < (1 : ℝ) / 10 ^ 15 := by
  have h := transfer_error_exact
  rw [finRange_sum, mul_comm transferErrorScale] at h
  have h' := sum_abs_divisions_lt scaledCoefficient (fun j => transferNumerator * baseCoordinate j)
    coefficientDenominator (1000 * transferScale) transferErrorScale coefficientDenominator_pos
    (by norm_num [transferScale])
    (by simpa only [transferErrorNumerator, mul_assoc] using h)
  have he (j : Fin 20) : ((transferNumerator * baseCoordinate j : ℤ) : ℝ) /
      ((1000 * transferScale : ℤ) : ℝ) = scaledBaseCoefficient j := by
    norm_num [scaledBaseCoefficient, baseCoefficient, baselineScale, transferScale, transferNumerator] <;> ring
  simp only [he] at h'
  change (∑ j, |exactCoefficient j - scaledBaseCoefficient j|) < _ at h'
  norm_num [transferErrorScale, transferScale] at h' ⊢
  exact h'

end Tridisk.FreeCoordinate.FourContact

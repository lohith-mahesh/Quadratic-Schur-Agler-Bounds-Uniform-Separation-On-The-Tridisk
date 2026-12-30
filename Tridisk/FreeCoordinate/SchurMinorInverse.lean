import Tridisk.FreeCoordinate.SchurDerivativeData
import Tridisk.FreeCoordinate.JetMinorCertificate

/-! The certified selected inverse discharges the last enclosure input
in the original complementary derivative calculation. -/

namespace Tridisk.FreeCoordinate.SchurDerivativeReplay

open Certificates SchurJetEnclosures
open SchurIntervalMatrices (Encloses)
open scoped Matrix BigOperators

private theorem inverse_error {n : ℕ} (hn : n ≠ 0) {A C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i, ∑ j, |C i j| ≤ (167 : ℝ))
    (hR : ∀ i, ∑ j, |(1 - C*A) i j| ≤ (1/(10^30 : ℝ))) (i j : Fin n) :
    |A⁻¹ i j - C i j| ≤ (168 : ℝ)/10^30 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hA := determinant_and_inverse_enclosure (n := k) (A := A) (C := C) (r := 167)
    (δ := 1 / 10^30) (by norm_num) (by norm_num) (by norm_num) hC hR
  exact (hA.2 i j).trans (by norm_num)

theorem inverseMinorBox_sound {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i-peakRationalCenter i| < 1 / (10^55 : ℝ)) :
    Encloses S inverseMinorBox (selectedJetMinor t)⁻¹ := by
  intro i j
  have h := abs_le.mp (inverse_error (n := 18) (A := selectedJetMinor t) (C := jetMinorApproxInverse)
      (by decide) selectedJetMinor_inverse_norm
    (selectedJetMinor_residual_norm ht) i j)
  have hc := Interval.encloses_rational S (jetMinorInverseInt i j) (10^35) (by norm_num)
  have h1 := Interval.encloses_rational S (-168) (10^30) (by norm_num)
  have h2 := Interval.encloses_rational S 168 (10^30) (by norm_num)
  have hS : (0 : ℝ) ≤ S := by exact_mod_cast (le_of_lt scale_pos)
  have hl := mul_le_mul_of_nonneg_left h.1 hS
  have hu := mul_le_mul_of_nonneg_left h.2 hS
  dsimp [jetMinorApproxInverse] at hl hu
  constructor
  · simp only [inverseMinorBox,Int.cast_add]; linarith only [hc.1,h1.1,hl]
  · simp only [inverseMinorBox,Int.cast_add]; linarith only [hc.2,h2.2,hu]

end Tridisk.FreeCoordinate.SchurDerivativeReplay

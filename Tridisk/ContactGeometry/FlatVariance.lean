import Tridisk.Foundations.QuadraticVariational
import Tridisk.ContactGeometry.SaturatedVariance
import Mathlib.Tactic.GCongr

/-! The weighted-variance quadratic is contractive at the full
Schur--Agler norm, before pinning any coordinate. -/

namespace Tridisk.ContactGeometry

open scoped ENNReal ComplexConjugate

variable {ι : Type*} [Fintype ι]

private theorem weightedVarianceScalar (w : ι → ℝ) (u : ι → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) :
    ‖2 * (∑ i, (w i : ℂ)*u i)^2 - ∑ i, (w i : ℂ)*(u i)^2‖ ≤
      ∑ i, w i * ‖u i‖^2 := by
  classical
  let s : ℂ := ∑ i, (w i : ℂ)*u i
  have hWc : ∑ i, (w i : ℂ) = 1 := by exact_mod_cast hW
  have hq : (∑ i, (w i : ℂ)*(u i - s)^2) = ∑ i, (w i : ℂ)*(u i)^2 - s^2 := by
    simp_rw [show ∀ i, (w i : ℂ)*(u i-s)^2 =
      (w i : ℂ)*(u i)^2 - ((w i : ℂ)*u i)*(2*s) + (w i : ℂ)*s^2 by intro i; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hWc]
    change _ - s*(2*s) + 1*s^2 = _ - s^2
    ring
  have hC (i : ι) : ‖weightedCenter w u i‖^2 = w i * ‖u i-s‖^2 := by
    simp [weightedCenter, weightedMean, smul_eq_mul, s, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw i)]
  have hN : ‖s‖^2 + ∑ i, w i * ‖u i-s‖^2 = ∑ i, w i * ‖u i‖^2 := by
    have hV := weightedCenter_sum_norm_sq w hw hW u
    have hs : weightedMean w u = s := by simp [weightedMean, s, smul_eq_mul]
    rw [hs] at hV
    simp_rw [hC] at hV
    linarith
  change ‖2*s^2 - ∑ i, (w i : ℂ)*(u i)^2‖ ≤ _
  rw [show 2*s^2 - ∑ i, (w i : ℂ)*(u i)^2 =
    s^2 - ∑ i, (w i : ℂ)*(u i-s)^2 by rw [hq]; ring, ← hN]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow]
  gcongr
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)])

noncomputable def weightedVarianceMatrix {d : ℕ} (w : Fin d → ℝ) (i j : Fin d) : ℂ :=
  2 * (w i : ℂ) * (w j : ℂ) - if i = j then (w i : ℂ) else 0

theorem weightedVariance_schurAgler_le_one {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) :
    schurAglerNorm (quadraticPolynomial (weightedVarianceMatrix w)) ≤ 1 := by
  classical
  rw [schurAglerNorm_quadraticPolynomial]
  apply sSup_le
  rintro _ ⟨κ, hκ, u, hu, rfl⟩
  letI : Fintype κ := hκ
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have heq (k : κ) :
      (∑ i, ∑ j, weightedVarianceMatrix w i j * (u i k*u j k)) =
      2 * (∑ i, (w i : ℂ)*u i k)^2 - ∑ i, (w i : ℂ)*(u i k)^2 := by
    simp_rw [weightedVarianceMatrix, sub_mul, Finset.sum_sub_distrib]
    have hd (i : Fin d) : (∑ j, (if i = j then (w i : ℂ) else 0) * (u i k*u j k)) =
        (w i : ℂ)*(u i k)^2 := by
      simp [Finset.sum_ite_eq, ite_mul, ← pow_two]
    simp_rw [hd, show ∀ i j, 2 * (w i : ℂ) * (w j : ℂ) * (u i k*u j k) =
      (2*((w i : ℂ)*u i k))*((w j : ℂ)*u j k) by intros; ring, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two]
    ring
  have hsum : quadraticPairing (weightedVarianceMatrix w) u =
      ∑ k, ∑ i, ∑ j, weightedVarianceMatrix w i j * (u i k*u j k) := by
    calc
      _ = ∑ i, ∑ j, ∑ k, weightedVarianceMatrix w i j * (u i k*u j k) := by
        simp only [quadraticPairing, Finset.mul_sum]
      _ = ∑ i, ∑ k, ∑ j, weightedVarianceMatrix w i j * (u i k*u j k) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, ∑ i, w i * ‖u i k‖^2 := Finset.sum_le_sum fun k _ => by
      rw [heq]
      exact weightedVarianceScalar w (fun i => u i k) hw hW
    _ = ∑ i, w i * (∑ k, ‖u i k‖^2) := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ i, w i := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu i) (hw i)
    _ = 1 := hW

end Tridisk.ContactGeometry


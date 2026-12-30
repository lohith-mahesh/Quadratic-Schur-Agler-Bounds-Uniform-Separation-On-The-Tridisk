import Tridisk.Certificates.PinnedDualPositive
import Mathlib.Data.Matrix.Basic

/-! The integer certificate computes exactly the real weak-duality residual.
The tightened constant is 1.2321 minus one unit of the common decimal scale. -/

namespace Tridisk.Certificates.PinnedDual

open Matrix
open scoped BigOperators Matrix

def initialIndex (i : Fin 4) : Fin 10 := Fin.castLE (by decide) i

def shiftedIndex (k : Fin 3) : Fin 4 → Fin 10 :=
  ![![1, 4, 7, 8], ![2, 7, 5, 9], ![3, 8, 9, 6]] k

def placement (R : Type*) [Zero R] [One R] (f : Fin 4 → Fin 10) : Matrix (Fin 10) (Fin 4) R :=
  fun i j => if i = f j then 1 else 0

def scaledUnit (i j : Fin 10) : ℤ := if i = 0 ∧ j = 0 then 1 else 0

def placed {R : Type*} [Semiring R] (f : Fin 4 → Fin 10) (Q : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 10) (Fin 10) R :=
  placement R f * Q * (placement R f)ᵀ

def integerDefect (flat : Bool) (i j : Fin 10) : ℤ :=
  ∑ k : Fin 3, (placed (shiftedIndex k) (integerDual flat k) -
    placed initialIndex (integerDual flat k)) i j

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem integerResidual_formula (flat : Bool) : ∀ i j : Fin 10,
    integerStrictResidual flat i j =
      (12321 * 10 ^ 6 - 1) * parameterDenominator flat ^ 2 * scaledUnit i j -
      10 ^ 4 * baseCoefficientNumerator flat i * baseCoefficientNumerator flat j +
      parameterDenominator flat ^ 2 * integerDefect flat i j := by
  cases flat <;> decide +kernel

theorem parameterDenominator_pos (flat : Bool) : 0 < parameterDenominator flat := by
  cases flat <;> decide

noncomputable def certificateCoefficient (flat : Bool) (i : Fin 10) : ℝ :=
  (baseCoefficientNumerator flat i : ℝ) / (1000 * (parameterDenominator flat : ℝ))

noncomputable def certificateDual (flat : Bool) (k : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((1 / 10 ^ 10 : ℝ)) • realEntries (integerDual flat k)

noncomputable def certificateBound : ℝ := 12321 / 10000 - 1 / 10 ^ 10

noncomputable def certificateResidual (flat : Bool) : Matrix (Fin 10) (Fin 10) ℝ :=
  certificateBound • diagonal (Pi.single (0 : Fin 10) (1 : ℝ)) -
    vecMulVec (certificateCoefficient flat) (certificateCoefficient flat) +
    ∑ k : Fin 3, (placed (shiftedIndex k) (certificateDual flat k) -
      placed initialIndex (certificateDual flat k))

private theorem cast_placed (f : Fin 4 → Fin 10) (Q : IntegerMatrix 4) (i j : Fin 10) :
    ((placed f Q i j : ℤ) : ℝ) = placed f (realEntries Q) i j := by
  simp only [placed, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  · apply Finset.sum_congr rfl
    intro v _
    by_cases h : i = f v <;> simp [placement, realEntries, h]
  · simp [placement, apply_ite]

private theorem placed_smul (f : Fin 4 → Fin 10) (Q : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) :
    placed f (c • Q) = c • placed f Q := by
  simp [placed, Matrix.mul_smul, Matrix.smul_mul]

theorem certificateResidual_eq (flat : Bool) :
    certificateResidual flat =
      (1 / (10 ^ 10 * (parameterDenominator flat : ℝ) ^ 2)) •
        realEntries (integerStrictResidual flat) := by
  ext i j
  have hD : (0 : ℝ) < parameterDenominator flat := by exact_mod_cast parameterDenominator_pos flat
  have he := congrArg (fun v : ℤ => (v : ℝ)) (integerResidual_formula flat i j)
  simp only [realEntries, certificateResidual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, certificateDual, placed_smul,
    certificateCoefficient, certificateBound]
  dsimp only at he
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_one, integerDefect, Int.cast_sum, Matrix.sub_apply, cast_placed] at he
  rw [he]
  simp_rw [← mul_sub, ← Finset.mul_sum]
  have hdiag : diagonal (Pi.single (0 : Fin 10) (1 : ℝ)) i j = (scaledUnit i j : ℝ) := by
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simp [Matrix.diagonal_apply, Pi.single_apply, scaledUnit]
      · simp [Matrix.diagonal_apply, Pi.single_apply, scaledUnit, hj, Ne.symm hj]
    · simp [Matrix.diagonal_apply, Pi.single_apply, scaledUnit, hi]
  rw [hdiag]
  field_simp [hD.ne']
  ring

theorem psd_smul_real {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) : (r • A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have h := congrArg (fun X : Matrix ι ι ℝ => X i j) hA.1
    change A j i = A i j at h
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, h]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hr (hA.2 x)

theorem certificateDual_psd (flat : Bool) (k : Fin 3) : (certificateDual flat k).PosSemidef :=
  psd_smul_real (dualBlock_psd flat k) (by positivity)

theorem certificateResidual_psd (flat : Bool) : (certificateResidual flat).PosSemidef := by
  rw [certificateResidual_eq]
  exact psd_smul_real (strictResidual_psd flat) (by positivity)

end Tridisk.Certificates.PinnedDual


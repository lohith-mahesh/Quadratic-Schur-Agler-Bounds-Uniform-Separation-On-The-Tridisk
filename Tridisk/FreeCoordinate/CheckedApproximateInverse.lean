import Tridisk.Certificates.ContactMinorEstimate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A rational approximate inverse with small row residual certifies
both invertibility and entrywise bounds for the exact inverse. -/

namespace Tridisk.FreeCoordinate

open Finset Matrix Certificates.ContactMinor
open scoped Matrix

theorem determinant_and_inverse_enclosure {n : ℕ}
    {A C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} {r δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hC : ∀ i, ∑ j, |C i j| ≤ r)
    (hR : ∀ i, ∑ j, |(1-C*A) i j| ≤ δ) :
    A.det ≠ 0 ∧ ∀ i j, |A⁻¹ i j-C i j| ≤ δ*(r/(1-δ)) := by
  have hp : 0 < 1-δ := sub_pos.mpr hδ₁
  have hinj : Function.Injective A.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change A *ᵥ x = 0 at hx
    have h := residual_estimate hC hR x
    rw [hx,maxAbs_zero,mul_zero] at h
    exact maxAbs_eq_zero (le_antisymm (nonpos_of_mul_nonpos_right h hp) (maxAbs_nonneg _))
  have hsurj : Function.Surjective A.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  choose w hw using hsurj
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => w (Pi.single j 1) i
  have hAB : A*B = 1 := by
    ext i j
    have h := congrFun (hw (Pi.single j 1)) i
    simpa [B,Matrix.mul_apply,Matrix.mulVecLin,Matrix.mulVec,dotProduct,Matrix.one_apply,
      Pi.single_apply,eq_comm] using h
  have hdet := Matrix.det_ne_zero_of_right_inverse hAB
  refine ⟨hdet,fun i j => ?_⟩
  let e : Fin (n+1) → ℝ := Pi.single j 1
  let x := A⁻¹ *ᵥ e
  have hx : A *ᵥ x = e := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mulVec]
  have he : maxAbs e ≤ 1 := (maxAbs_le_iff _ _).2 fun k => by
    by_cases h : k = j <;> simp [e,Pi.single_apply,h]
  have hmax : maxAbs x ≤ r/(1-δ) := by
    have h := residual_estimate hC hR x
    rw [hx] at h
    apply (le_div_iff₀ hp).2
    simpa only [mul_comm (maxAbs x),mul_one] using h.trans (mul_le_mul_of_nonneg_left he hr)
  have hcol (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : (D *ᵥ e) i = D i j := by
    change (D *ᵥ Pi.single j (1 : ℝ)) i = D i j
    rw [Matrix.mulVec_single_one,Matrix.transpose_apply]
  have hs : ((1-C*A) *ᵥ x) i = A⁻¹ i j-C i j := by
    have heq : (1-C*A) *ᵥ x = x-C *ᵥ (A *ᵥ x) := by
      rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec x C A]
    rw [heq,hx,Pi.sub_apply,hcol C]
    change (A⁻¹ *ᵥ e) i-C i j = _
    rw [hcol]
  rw [← hs]
  exact ((abs_le_maxAbs _ _).trans (maxAbs_matrix hR x)).trans
    (mul_le_mul_of_nonneg_left hmax hδ)

end Tridisk.FreeCoordinate

import Tridisk.Certificates.ContactMinorEstimate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Bounds for the two right-hand-side solves used in the contact
Schur derivative, followed by its two-by-two determinant sign test. -/
namespace Tridisk.FreeCoordinate

open Certificates.ContactMinor Finset
open scoped Matrix

theorem solve_error_of_residual {n : ℕ}
    {A C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} {r δ ε : ℝ}
    (hr : 0 ≤ r) (hδ : δ < 1)
    (hC : ∀ i, ∑ j, |C i j| ≤ r)
    (hR : ∀ i, ∑ j, |(1-C*A) i j| ≤ δ)
    {x y v : Fin (n+1) → ℝ} (hx : A *ᵥ x = y)
    (hv : maxAbs (y-A *ᵥ v) ≤ ε) :
    maxAbs (x-v) ≤ r*ε/(1-δ) := by
  have h := residual_estimate hC hR (x-v)
  rw [Matrix.mulVec_sub,hx] at h
  apply (le_div_iff₀ (sub_pos.mpr hδ)).2
  simpa only [mul_comm (maxAbs (x-v))] using h.trans (mul_le_mul_of_nonneg_left hv hr)

/-- Entry bounds sufficient for the Appendix B.2 Schur determinant test. -/
theorem schurDet_of_entry_bounds (S : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : (20183/10000 : ℝ) ≤ S 0 0 ∧ S 0 0 ≤ 20185/10000)
    (h10 : (20183/10000 : ℝ) ≤ S 1 0 ∧ S 1 0 ≤ 20185/10000)
    (h01 : (9211/10000 : ℝ) ≤ S 0 1 ∧ S 0 1 ≤ 9213/10000)
    (h11 : (9211/10000 : ℝ) ≤ -S 1 1 ∧ -S 1 1 ≤ 9213/10000) :
    -(372/100 : ℝ) < S.det ∧ S.det < -(371/100 : ℝ) := by
  have h₀ := mul_le_mul h00.1 h11.1 (by norm_num : (0:ℝ) ≤ 9211/10000)
    (by linarith only [h00.1] : 0 ≤ S 0 0)
  have h₁ := mul_le_mul h10.1 h01.1 (by norm_num : (0:ℝ) ≤ 9211/10000)
    (by linarith only [h10.1] : 0 ≤ S 1 0)
  have h₂ := mul_le_mul h00.2 h11.2 (by linarith only [h11.1] : 0 ≤ -S 1 1)
    (by norm_num : (0:ℝ) ≤ 20185/10000)
  have h₃ := mul_le_mul h10.2 h01.2 (by linarith only [h01.1] : 0 ≤ S 0 1)
    (by norm_num : (0:ℝ) ≤ 20185/10000)
  rw [Matrix.det_fin_two]
  constructor <;> nlinarith only [h₀,h₁,h₂,h₃]

end Tridisk.FreeCoordinate

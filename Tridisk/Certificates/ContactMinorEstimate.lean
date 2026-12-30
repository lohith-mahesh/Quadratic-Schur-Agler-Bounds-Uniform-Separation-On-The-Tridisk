import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! A finite maximum-coordinate estimate for a rational approximate inverse.
The certificate needs a residual bound, not the exact inverse. -/

namespace Tridisk.Certificates.ContactMinor

open Finset
open scoped Matrix

variable {n : ℕ}

noncomputable def maxAbs (x : Fin (n + 1) → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => |x i|)

theorem abs_le_maxAbs (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    |x i| ≤ maxAbs x :=
  le_sup' (s := univ) (fun j => |x j|) (mem_univ i)

theorem maxAbs_le_iff (x : Fin (n + 1) → ℝ) (t : ℝ) :
    maxAbs x ≤ t ↔ ∀ i, |x i| ≤ t := by
  classical
  simp [maxAbs]

theorem maxAbs_nonneg (x : Fin (n + 1) → ℝ) : 0 ≤ maxAbs x :=
  (abs_nonneg _).trans (abs_le_maxAbs x 0)

theorem maxAbs_zero : maxAbs (0 : Fin (n + 1) → ℝ) = 0 :=
  le_antisymm ((maxAbs_le_iff _ _).2 fun _ => by simp) (maxAbs_nonneg _)

theorem maxAbs_eq_zero {x : Fin (n + 1) → ℝ} (h : maxAbs x = 0) : x = 0 := by
  funext i
  exact abs_eq_zero.mp (le_antisymm (h ▸ abs_le_maxAbs x i) (abs_nonneg _))

theorem maxAbs_matrix {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {r : ℝ} (h : ∀ i, ∑ j, |D i j| ≤ r) (x : Fin (n + 1) → ℝ) :
    maxAbs (D *ᵥ x) ≤ r * maxAbs x := by
  refine (maxAbs_le_iff _ _).2 fun i => ?_
  change |∑ j, D i j * x j| ≤ _
  calc
    _ ≤ ∑ j, |D i j * x j| := abs_sum_le_sum_abs .. 
    _ ≤ ∑ j, |D i j| * maxAbs x := by
      simp_rw [abs_mul]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (abs_le_maxAbs x j) (abs_nonneg _)
    _ = (∑ j, |D i j|) * maxAbs x := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (h i) (maxAbs_nonneg x)

theorem residual_estimate {A C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {r δ : ℝ} (hC : ∀ i, ∑ j, |C i j| ≤ r)
    (hR : ∀ i, ∑ j, |(1 - C * A) i j| ≤ δ) (x : Fin (n + 1) → ℝ) :
    (1 - δ) * maxAbs x ≤ r * maxAbs (A *ᵥ x) := by
  have he : ∀ i, x i = (C *ᵥ (A *ᵥ x)) i + ((1 - C * A) *ᵥ x) i := by
    intro i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    simp
  have h := (maxAbs_le_iff x _).2 fun i =>
    calc
      |x i| ≤ |(C *ᵥ (A *ᵥ x)) i| + |((1 - C * A) *ᵥ x) i| := by
        rw [he i]
        exact abs_add_le _ _
      _ ≤ r * maxAbs (A *ᵥ x) + δ * maxAbs x :=
        add_le_add ((abs_le_maxAbs _ _).trans (maxAbs_matrix hC _))
          ((abs_le_maxAbs _ _).trans (maxAbs_matrix hR _))
  linarith

end Tridisk.Certificates.ContactMinor

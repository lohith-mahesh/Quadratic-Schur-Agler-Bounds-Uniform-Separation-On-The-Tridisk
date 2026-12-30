import Tridisk.FreeCoordinate.LaurentCertificate
import Tridisk.Foundations.TorusMaximum
import Tridisk.FreeCoordinate.PlanarWitness
import Tridisk.FreeCoordinate.ContactSymmetry

/-! Proposition 9.2: allowing the added coordinate to vary as an independent
contraction gives a strict obstruction. This statement says nothing about
evaluation with the added coordinate pinned to the identity. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped ENNReal

theorem eval_freeFamily_twentyTwo_at_torus (z : Fin 4 → ℂ) (hz : z ∈ Torus 4) :
    ‖MvPolynomial.eval z (freeFamily 22)‖ < (1007 : ℝ) / 1000 := by
  have h₀ : z 0 ≠ 0 := by
    intro he
    simpa [he] using hz 0
  have heval : MvPolynomial.eval z (freeFamily 22) =
      z 0 ^ 2 * (pinnedValue (manuscriptCoefficients 22) (z 1 / z 0) (z 2 / z 0) (z 3 / z 0) /
        1000) := by
    rw [eval_freeFamily, manuscriptPinned_eval]
    have h₁ := mul_div_cancel₀ (z 1) h₀
    have h₂ := mul_div_cancel₀ (z 2) h₀
    have h₃ := mul_div_cancel₀ (z 3) h₀
    generalize z 1 / z 0 = a at h₁ ⊢
    generalize z 2 / z 0 = b at h₂ ⊢
    generalize z 3 / z 0 = c at h₃ ⊢
    rw [← h₁, ← h₂, ← h₃]
    norm_num
    ring
  have hunit (i : Fin 4) : ‖z i / z 0‖ = 1 := by rw [norm_div, hz i, hz 0, div_one]
  have hb := pinnedValue_norm_lt (z 1 / z 0) (z 2 / z 0) (z 3 / z 0) (hunit 1) (hunit 2)
    (hunit 3)
  rw [heval, Complex.norm_mul, norm_pow, hz 0, one_pow, one_mul, norm_div]
  norm_num
  exact div_lt_div_of_pos_right hb (by norm_num)

theorem freeFamily_twentyTwo_scalar_lt :
    polydiskNorm (freeFamily 22) < ENNReal.ofReal ((1007 : ℝ) / 1000) := by
  rw [polydiskNorm_eq_torusNorm]
  obtain ⟨z, hz⟩ := exists_torus_norming_point (freeFamily 22)
  rw [hz, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  exact eval_freeFamily_twentyTwo_at_torus z z.property

theorem freeFamily_twentyTwo_strict :
    ENNReal.ofReal gamma * polydiskNorm (freeFamily 22) <
      schurAglerNorm (freeFamily 22) := by
  calc
    _ ≤ ENNReal.ofReal gamma * ENNReal.ofReal ((1007 : ℝ) / 1000) :=
      mul_le_mul_left' freeFamily_twentyTwo_scalar_lt.le _
    _ < ENNReal.ofReal ((1817 / 2 + 22 + 180 * Real.sqrt 3) / 1000) := by
      rw [← ENNReal.ofReal_mul gamma_pos.le]
      have hroot : (1732 : ℝ) / 1000 < Real.sqrt 3 :=
        (Real.lt_sqrt (by norm_num)).2 (by norm_num)
      apply ENNReal.ofReal_lt_ofReal_iff'.mpr
      constructor
      · linarith only [hroot, gamma_bounds.2]
      · linarith only [hroot]
    _ ≤ _ := freeFamily_operator_lower 22

/-- A real symmetric four-variable coefficient matrix gives the strict separation. -/
theorem exists_real_freeCoordinate_separation :
    ∃ A : Fin 4 → Fin 4 → ℝ, (∀ i j, A i j = A j i) ∧
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial fun i j => (A i j : ℂ)) <
        schurAglerNorm (quadraticPolynomial fun i j => (A i j : ℂ)) :=
  ⟨freeMatrix 22, freeMatrix_symmetric 22, freeFamily_twentyTwo_strict⟩

end Tridisk.FreeCoordinate

import Tridisk.RealGraded.WeightedCompression

/-! The complete comparison needs only the constant, linear, and quadratic
moments that can reach the indicated grades. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open Matrix

noncomputable section

variable {n a s : Type*} [Fintype n] [Fintype a] [Fintype s]
  [DecidableEq n] [DecidableEq a] [DecidableEq s]

/-- A certificate can be checked on three small sets of entries, one set per degree. -/
theorem graded_bound_from_moments (p : a → a → Polynomial 3) (u v : Fin 3 → n → ℂ)
    (U W : Matrix s (Grade n) ℂ) (z : s → Fin 3 → ℂ) (hz : ∀ t, z t ∈ ClosedPolydisk 3)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hp : ∀ x ∈ ClosedPolydisk 3, ‖scalarEval p x‖ ≤ r)
    (hU : (1 - gradeDiagonal (Uᴴ * U)).PosSemidef)
    (hW : (1 - gradeDiagonal (Wᴴ * W)).PosSemidef)
    (h₀ : gradeDiagonal (Uᴴ * W) = ((B : ℂ)⁻¹) • 1)
    (h₁u : ∀ i j, u i j = (B : ℂ) * ∑ t, star (U t (middle j)) * z t i * W t bottom)
    (h₁v : ∀ i j, v i j = (B : ℂ) * ∑ t, star (U t top) * z t i * W t (middle j))
    (h₂ : ∀ i j, (∑ k, v i k * u j k) =
      (B : ℂ) * ∑ t, star (U t top) * (z t i * z t j) * W t bottom)
    (hpos : 0 < B) :
    ‖gradedEval p u v‖ ≤ B * r := by
  apply weighted_compression_bound p u v U W z hz hB hr hp hU hW
  intro b c l hh
  rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
  · have hb : (B : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hentry := congrArg (fun A : Matrix (Grade n) (Grade n) ℂ => A b c) h₀
    simp only [gradeDiagonal, List.length_nil, add_zero] at hh hentry
    simp only [Matrix.smul_apply, smul_eq_mul, hh, if_true] at hentry
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hentry
    rw [show (∑ t, star (U t b) * wordValue (z t) [] * W t c) =
      ∑ t, star (U t b) * W t c by simp [wordValue], hentry]
    simp [wordBlock, ← mul_assoc, hb]
  · rcases b with b | (b | b) <;> rcases c with c | (c | c) <;>
      simp_all [grade, wordValue, wordBlock, gradedBlock]
  · rcases b with b | (b | b) <;> rcases c with c | (c | c) <;>
      simp_all [grade, wordValue, wordBlock, cornerBlock]
  · have hmax := grade_le_two b
    simp only [List.length_cons] at hh
    omega

end

end Tridisk.RealGraded

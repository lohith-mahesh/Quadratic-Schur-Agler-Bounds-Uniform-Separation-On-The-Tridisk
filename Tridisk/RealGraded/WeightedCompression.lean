import Tridisk.RealGraded.CircleCompression
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! A finite torus compression certificate, valid simultaneously at all matrix sizes. -/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open Matrix

noncomputable section

variable {a b s n : Type*} [Fintype a] [Fintype b] [Fintype s] [Fintype n]
  [DecidableEq a] [DecidableEq b] [DecidableEq s] [DecidableEq n]

omit [DecidableEq b] [DecidableEq s] in
theorem gram_quad (U : Matrix s b ℂ) (x : b → ℂ) :
    dotProduct (star x) ((Uᴴ * U) *ᵥ x) = ((∑ i, ‖(U *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp [dotProduct, mul_comm, Complex.mul_conj']

omit [DecidableEq s] in
theorem norm_le_one_of_gram (U : Matrix s b ℂ) (hU : (1 - Uᴴ * U).PosSemidef) :
    ‖U‖ ≤ 1 := by
  apply opNorm_le_of_sq _ (by norm_num)
  intro x
  have h := hU.re_dotProduct_nonneg x
  simp only [sub_mulVec, one_mulVec, dotProduct_sub, gram_quad,
    RCLike.ofReal_re, one_pow, one_mul] at h ⊢
  have hx : (dotProduct (star x) x).re = ∑ i, ‖x i‖ ^ 2 := by
    simp [dotProduct, mul_comm, Complex.mul_conj', Complex.re_sum, ← Complex.ofReal_pow]
  change 0 ≤ (dotProduct (star x) x).re - ∑ i, ‖(U *ᵥ x) i‖ ^ 2 at h
  linarith

/-- The matrices already include square roots of the sample weights. The
circle variable orthogonalizes the grade cross-terms in their own Grams.
Only word moments with the correct grade difference are required. -/
theorem weighted_compression_bound (p : a → a → Polynomial 3)
    (u v : Fin 3 → n → ℂ) (U W : Matrix s (Grade n) ℂ)
    (z : s → Fin 3 → ℂ) (hz : ∀ t, z t ∈ ClosedPolydisk 3)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hp : ∀ x ∈ ClosedPolydisk 3, ‖scalarEval p x‖ ≤ r)
    (hU : (1 - gradeDiagonal (Uᴴ * U)).PosSemidef)
    (hW : (1 - gradeDiagonal (Wᴴ * W)).PosSemidef)
    (h : ∀ b c l, grade b = grade c + l.length →
      wordBlock u v l b c = (B : ℂ) * ∑ t, star (U t b) * wordValue (z t) l * W t c) :
    ‖gradedEval p u v‖ ≤ B * r := by
  classical
  rw [phase_compression_polynomial p u v U W z B h]
  refine (norm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
  refine mul_le_mul_of_nonneg_left (compression_norm_le _ _ _ ?_ ?_ hr ?_) hB
  · apply norm_le_one_of_gram
    rwa [phaseColumns_gram (by omega)]
  · apply norm_le_one_of_gram
    rwa [phaseColumns_gram (by omega)]
  · intro t
    apply hp
    intro i
    change ‖rootPhase (degreeBudget p + 3) ^ t.2.val * z t.1 i‖ ≤ 1
    simpa [norm_mul, norm_pow, rootPhase_norm (show 0 < degreeBudget p + 3 by omega)] using hz t.1 i

end

end Tridisk.RealGraded

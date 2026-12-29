import Tridisk.RealGraded.CovarianceForms
import Tridisk.RealGraded.TriangleRegimes

/-! The covariance comparison holds directly on the zero-sum plane. -/

namespace Tridisk.RealGraded

/-- Above the sign regime, the directional covariance cost is at most
(33/28) times the bilinear cost in every zero-sum direction. -/
theorem exists_triangleMeasure_positive (e : Fin 3 → ℝ) (hE : 2 < ∑ i, e i)
    (hentry : ∀ i j, |triangleEntries e i j| ≤ 1)
    (hdet : 0 ≤ Matrix.det (triangleEntries e : Matrix (Fin 3) (Fin 3) ℝ)) :
    (∀ i, 0 < e i) ∧ ∃ μ : TriangleMeasure (Fin 3 × Bool) (triangleEntries e),
      ∀ h : Fin 3 → ℝ, ∑ i, h i = 0 →
        μ.mass * realForm μ.covariance h ≤ (33 / 28) * realForm (triangleEntries e) h := by
  obtain ⟨hY₁, hR, hY₂⟩ := triangle_large_parameters e hE hentry hdet
  let y := (∑ i, e i) - 2
  have hy : 0 < y := sub_pos.mpr hE
  have hyE : ∑ i, e i = 2 + y := by dsimp [y]; ring
  have he (i : Fin 3) : 0 < e i := hy.trans_le (hY₁ i)
  refine ⟨he, ?_⟩
  by_cases hsmall : ∑ i, e i ≤ 11 / 5
  · obtain ⟨μ, hN⟩ := exists_triangleMeasure_small e he hE hsmall
    refine ⟨μ, fun h h₀ => ?_⟩
    have hn := μ.form_le_mass_covariance h
    have hmass : μ.mass * realForm μ.covariance h = realForm (triangleEntries e) h := by
      rw [← realForm_smul]
      simp only [hN, realForm_add, realForm_constant, h₀, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero]
    have hp : 0 ≤ realForm (triangleEntries e) h := by
      rw [realForm_triangleEntries_zeroSum e h h₀]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
      exact mul_nonneg (he i).le (sq_nonneg _)
    rw [hmass]
    linarith only [hp]
  · have hyL : 1 / 5 ≤ y := by dsimp [y]; linarith
    obtain ⟨μ, ε, hε, hN⟩ := exists_triangleMeasure_large e hyL hY₂ hY₁ hyE hR
    refine ⟨μ, fun h h₀ => ?_⟩
    have hid : (fun i j => μ.mass * μ.covariance i j) =
        triangleCorrelation μ.mass (fun i => e i + ε i) := by
      funext i j
      rw [hN, triangleCorrelation]
      split <;> ring
    rw [← realForm_smul, hid, realForm_triangleCorrelation_zeroSum _ _ _ h₀,
      realForm_triangleEntries_zeroSum _ _ h₀]
    have hcoef (i : Fin 3) : e i + ε i ≤ (33 / 28) * e i := by
      have hei := hyL.trans (hY₁ i)
      linarith only [hei, (hε i).2]
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_right (hcoef i) (sq_nonneg (h i)))
    simp only [mul_assoc, ← Finset.mul_sum] at hs
    linarith only [hs]

end Tridisk.RealGraded

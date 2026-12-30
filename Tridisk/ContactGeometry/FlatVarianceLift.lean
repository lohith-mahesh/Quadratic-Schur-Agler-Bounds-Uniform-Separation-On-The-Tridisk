import Tridisk.ContactGeometry.FlatVariance
import Tridisk.ContactGeometry.CenteredQuadratic
import Tridisk.FiniteMoments.PinnedCorners
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Pinned moment estimates from the variance model and its coefficient
error. The homogeneous model is bounded even before pinning. -/

namespace Tridisk.ContactGeometry

open MvPolynomial FiniteMoments
open scoped ENNReal

noncomputable def contactVarianceWeights (b : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cases (1-(∑ i, b i)/2) (fun i => b i/2)

noncomputable def contactErrorLift (E : Fin 3 → Fin 3 → ℂ) : Polynomial 4 :=
  ∑ i, ∑ j, C (E i j) * (X i.succ - X 0) * (X j.succ - X 0)

noncomputable def contactVarianceLift (b : Fin 3 → ℝ) (E : Fin 3 → Fin 3 → ℂ) : Polynomial 4 :=
  quadraticPolynomial (weightedVarianceMatrix (contactVarianceWeights b)) + contactErrorLift E

theorem contactVarianceWeights_sum (b : Fin 3 → ℝ) : ∑ i, contactVarianceWeights b i = 1 := by
  simp [contactVarianceWeights, Fin.sum_univ_succ]
  ring

theorem contactVarianceWeights_nonneg (b : Fin 3 → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hbSum : ∑ i, b i ≤ 2) :
    ∀ i, 0 ≤ contactVarianceWeights b i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · suffices 0 ≤ 1-(∑ i, b i)/2 by simpa [contactVarianceWeights]
    linarith
  · simpa [contactVarianceWeights] using div_nonneg (hb j) (by norm_num : (0:ℝ) ≤ 2)

theorem contactVarianceLift_homogeneous (b : Fin 3 → ℝ) (E : Fin 3 → Fin 3 → ℂ) :
    (contactVarianceLift b E).IsHomogeneous 2 := by
  have hbase : (quadraticPolynomial (weightedVarianceMatrix (contactVarianceWeights b))).IsHomogeneous 2 := by
    unfold quadraticPolynomial
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact (isHomogeneous_C (Fin 4) _).mul ((isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ j))
  unfold contactVarianceLift
  apply hbase.add
  unfold contactErrorLift
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  have hC : (C (E i j) : Polynomial 4).IsHomogeneous 0 := isHomogeneous_C (Fin 4) _
  have hi : (X i.succ - X 0 : Polynomial 4).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)
  have hj : (X j.succ - X 0 : Polynomial 4).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)
  exact (hC.mul hi).mul hj

theorem pin_contactVarianceLift (b : Fin 3 → ℝ) (E : Fin 3 → Fin 3 → ℂ) :
    pinLift (contactVarianceLift b E) = centeredQuadratic (fun i => (b i : ℂ))
      (fun i j => ((b i*b j - if i=j then b i else 0)/2 : ℝ) + E i j) := by
  apply MvPolynomial.funext
  intro z
  rw [eval_pinLift, contactVarianceLift, map_add, eval_quadraticPolynomial,
    eval_centeredQuadratic]
  simp only [contactErrorLift,map_sum,map_mul,map_sub,eval_C,eval_X,Fin.cases_succ,Fin.cases_zero]
  simp [weightedVarianceMatrix, contactVarianceWeights, Fin.sum_univ_succ]
  ring

theorem contactVarianceLift_schurAgler_le (b : Fin 3 → ℝ) (E : Fin 3 → Fin 3 → ℂ)
    (hb : ∀ i, 0 ≤ b i) (hbSum : ∑ i, b i ≤ 2) :
    schurAglerNorm (contactVarianceLift b E) ≤ ENNReal.ofReal (1+4*∑ i, ∑ j, ‖E i j‖) := by
  refine sSup_le ?_
  rintro _ ⟨H, hn, hi, hc, T, rfl⟩
  letI := hn
  letI := hi
  letI := hc
  apply ENNReal.ofReal_le_ofReal
  let P := quadraticPolynomial (weightedVarianceMatrix (contactVarianceWeights b))
  have hp : ‖evaluate P T‖ ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    rw [ENNReal.ofReal_one]
    exact (evaluation_le_schurAglerNorm P T).trans
      (weightedVariance_schurAgler_le_one _ (contactVarianceWeights_nonneg b hb hbSum)
        (contactVarianceWeights_sum b))
  have hE : ‖evaluate (contactErrorLift E) T‖ ≤ 4*∑ i, ∑ j, ‖E i j‖ := by
    simp only [contactErrorLift, ← evaluationHom_eq_evaluate, map_sum, map_mul, map_sub,
      evaluationHom_X, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simp_rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hdiff (k : Fin 3) : ‖T.operator k.succ-T.operator 0‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [T.contractive k.succ, T.contractive 0])
    calc
      _ ≤ ‖algebraMap ℂ (Operator H) (E i j)‖ *
          ‖T.operator i.succ-T.operator 0‖ * ‖T.operator j.succ-T.operator 0‖ := by
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖E i j‖ * 2 * 2 := by
        gcongr
        · rw [Algebra.algebraMap_eq_smul_one, norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
        · exact hdiff i
        · exact hdiff j
      _ = 4*‖E i j‖ := by ring
  rw [show contactVarianceLift b E = P + contactErrorLift E by rfl,
    ← evaluationHom_eq_evaluate, map_add, evaluationHom_eq_evaluate, evaluationHom_eq_evaluate]
  exact (norm_add_le _ _).trans (add_le_add hp hE)

theorem pinnedNorm_two_le_of_homogeneous_pin {d : ℕ} (q : Polynomial (d+1))
    (hq : q.IsHomogeneous 2) : pinnedNorm 2 (pinLift q) ≤ schurAglerNorm q := by
  obtain ⟨A, _, rfl⟩ := exists_symmetric_quadraticPolynomial q hq
  obtain ⟨G, hG, h⟩ := pinnedNorm_attains 2 (pinLift (quadraticPolynomial A))
  rw [h]
  exact pinnedMomentVector_pinLift_quadratic_le hG A

theorem contactVariance_pinned_le (b : Fin 3 → ℝ) (E : Fin 3 → Fin 3 → ℂ)
    (hb : ∀ i, 0 ≤ b i) (hbSum : ∑ i, b i ≤ 2) :
    pinnedNorm 2 (centeredQuadratic (fun i => (b i : ℂ))
      (fun i j => ((b i*b j - if i=j then b i else 0)/2 : ℝ) + E i j)) ≤
        ENNReal.ofReal (1+4*∑ i, ∑ j, ‖E i j‖) := by
  rw [← pin_contactVarianceLift]
  exact (pinnedNorm_two_le_of_homogeneous_pin _ (contactVarianceLift_homogeneous _ _)).trans
    (contactVarianceLift_schurAgler_le _ _ hb hbSum)

end Tridisk.ContactGeometry


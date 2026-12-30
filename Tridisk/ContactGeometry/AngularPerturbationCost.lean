import Tridisk.ContactGeometry.ContactPerturbation
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Tactic.Positivity

/-! A perturbation with zero value and zero real linear contact jet has
quadratic cost in any local angular model. -/

namespace Tridisk.ContactGeometry

open Complex Filter
open scoped ComplexConjugate Topology

/-- Combine linear control of the base with a second-order remainder for
the perturbation. The real contact jet cancels the first-order cross term. -/
theorem quadratic_angularPerturbationCost {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P Q : E → ℂ) (p₀ : ℂ)
    (L : E →L[ℝ] ℂ) (hZero : ∀ v, (conj p₀*L v).re=0)
    (hP : ∃ A : ℝ, 0≤A ∧ ∀ᶠ v in 𝓝 (0:E), ‖P v-p₀‖≤A*‖v‖)
    (hQ : ∃ B : ℝ, 0≤B ∧ ∀ᶠ v in 𝓝 (0:E), ‖Q v-L v‖≤B*‖v‖^2) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ v in 𝓝 (0:E), contactPerturbationCost (P v) (Q v)≤C*‖v‖^2 := by
  obtain ⟨A,hA,hP⟩ := hP
  obtain ⟨B,hB,hQ⟩ := hQ
  let D := B+‖L‖
  have hD : 0≤D := add_nonneg hB (norm_nonneg _)
  let K := A*D+‖p₀‖*B
  have hK : 0≤K := add_nonneg (mul_nonneg hA hD) (mul_nonneg (norm_nonneg _) hB)
  refine ⟨2*K+D^2,by positivity,?_⟩
  filter_upwards [hP,hQ,Metric.ball_mem_nhds (0:E) zero_lt_one] with v hvP hvQ hv1
  have h1 : ‖v‖≤1 := (show ‖v‖<1 by simpa [Metric.mem_ball,dist_zero_right] using hv1).le
  have hSq : ‖v‖^2≤‖v‖ := by
    rw [pow_two]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  have hvQL : ‖Q v‖≤D*‖v‖ := calc
    _ ≤ ‖Q v-L v‖+‖L v‖ := by simpa using norm_add_le (Q v-L v) (L v)
    _ ≤ B*‖v‖^2+‖L‖*‖v‖ := add_le_add hvQ (L.le_opNorm v)
    _ ≤ B*‖v‖+‖L‖*‖v‖ := add_le_add_right (mul_le_mul_of_nonneg_left hSq hB) _
    _ = _ := by rw [add_mul]
  have he : (conj (P v)*Q v).re =
      (conj (P v-p₀)*Q v+conj p₀*(Q v-L v)).re := by
    rw [map_sub,sub_mul,mul_sub]
    have H : (conj (P v)*Q v-conj p₀*Q v)+(conj p₀*Q v-conj p₀*L v) =
        conj (P v)*Q v-conj p₀*L v := by abel
    rw [H,Complex.sub_re,hZero,sub_zero]
  have hMixed : |(conj (P v)*Q v).re|≤K*‖v‖^2 := calc
    _ ≤ ‖conj (P v-p₀)*Q v+conj p₀*(Q v-L v)‖ := by rw [he]; exact Complex.abs_re_le_norm _
    _ ≤ ‖conj (P v-p₀)*Q v‖+‖conj p₀*(Q v-L v)‖ := norm_add_le _ _
    _ ≤ (A*‖v‖)*(D*‖v‖)+‖p₀‖*(B*‖v‖^2) := by
      simp only [norm_mul,Complex.norm_conj]
      exact add_le_add (mul_le_mul hvP hvQL (norm_nonneg _) (mul_nonneg hA (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hvQ (norm_nonneg _))
    _ = _ := by dsimp [K]; ring
  have hQuad := pow_le_pow_left₀ (norm_nonneg _) hvQL 2
  unfold contactPerturbationCost
  calc
    _ ≤ 2*(K*‖v‖^2)+(D*‖v‖)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hMixed (by norm_num)) hQuad
    _ = _ := by ring

end Tridisk.ContactGeometry

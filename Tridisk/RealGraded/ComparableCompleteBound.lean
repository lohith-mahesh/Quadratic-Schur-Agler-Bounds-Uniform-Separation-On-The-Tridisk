import Tridisk.RealGraded.ComparableGrams
import Tridisk.RealGraded.RealGradedBound

/-! Complete estimate for real graded triples with comparable linear Grams. -/

namespace Tridisk.RealGraded

open scoped Matrix.L2OpNorm

variable {a n : Type} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]

/-- The comparable-Gram corollary, at arbitrary finite matrix size and
arbitrary polynomial degree. -/
theorem comparableGrams_bound
    (p : a → a → Polynomial 3) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ z ∈ Torus 3, ‖scalarEval p z‖ ≤ r)
    (u v : Fin 3 → n → ℝ)
    (hu : ∀ i, realColumnGram u i i ≤ 1) (hv : ∀ i, realColumnGram v i i ≤ 1)
    (hm : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k)
    (hc : (realColumnGram u - realColumnGram v).PosSemidef ∨
      (realColumnGram v - realColumnGram u).PosSemidef) :
    ‖gradedEval p (complexColumns u) (complexColumns v)‖ ≤ gamma * r := by
  apply comparableGrams_bound_of_symmetric p hr hp _ u v hu hv hm hc
  intro m _ _ U hU
  exact complete_real_graded_bound p U (fun i => by simpa [pow_two, realColumnGram] using hU i) hr hp

/-- The scalar torus norm on the right is a genuine attained maximum. -/
theorem comparableGrams_bound_at_maximum
    (p : a → a → Polynomial 3) (u v : Fin 3 → n → ℝ)
    (hu : ∀ i, realColumnGram u i i ≤ 1) (hv : ∀ i, realColumnGram v i i ≤ 1)
    (hm : ∀ i j, (∑ k, v i k * u j k) = ∑ k, v j k * u i k)
    (hc : (realColumnGram u - realColumnGram v).PosSemidef ∨
      (realColumnGram v - realColumnGram u).PosSemidef) :
    ∃ z ∈ Torus 3, (∀ w ∈ Torus 3, ‖scalarEval p w‖ ≤ ‖scalarEval p z‖) ∧
      ‖gradedEval p (complexColumns u) (complexColumns v)‖ ≤ gamma * ‖scalarEval p z‖ := by
  obtain ⟨z, hz, hmax⟩ := scalarEval_attains_torus_max p
  exact ⟨z, hz, hmax, comparableGrams_bound p (norm_nonneg _) hmax u v hu hv hm hc⟩

end Tridisk.RealGraded

import Tridisk.RealGraded.Blocks
import Mathlib.Topology.Instances.Matrix

/-! The scalar-input norm of a matrix polynomial has a torus maximizer. -/

namespace Tridisk.RealGraded

open scoped Matrix.L2OpNorm

variable {a : Type*} [Fintype a] [DecidableEq a]

theorem isCompact_torus (d : ℕ) : IsCompact (Torus d) := by
  have h : Torus d = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext z
    simp [Torus, Metric.mem_sphere, dist_zero_right]
  rw [h]
  exact isCompact_univ_pi (fun _ => isCompact_sphere _ _)

omit [Fintype a] [DecidableEq a] in
theorem scalarEval_continuous (p : a → a → Polynomial 3) : Continuous (scalarEval p) := by
  apply continuous_matrix
  intro i j
  simp only [scalarEval, MvPolynomial.eval_eq']
  apply continuous_finset_sum
  intro m _
  exact continuous_const.mul (continuous_finset_prod _ (fun k _ => (continuous_apply k).pow _))

theorem scalarEval_attains_torus_max (p : a → a → Polynomial 3) :
    ∃ z ∈ Torus 3, ∀ w ∈ Torus 3, ‖scalarEval p w‖ ≤ ‖scalarEval p z‖ := by
  have hne : (Torus 3).Nonempty := ⟨fun _ => 1, by intro i; simp⟩
  obtain ⟨z, hz, hzmax⟩ := (isCompact_torus 3).exists_isMaxOn hne (scalarEval_continuous p).norm.continuousOn
  exact ⟨z, hz, fun w hw => hzmax hw⟩

end Tridisk.RealGraded

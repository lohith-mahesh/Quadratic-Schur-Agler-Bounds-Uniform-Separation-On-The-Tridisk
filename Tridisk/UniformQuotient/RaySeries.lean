import Tridisk.UniformQuotient.TermRanges
import Tridisk.UniformQuotient.RayConstant

/-! The ordered three-level leaf products have scalar norm at most one on the torus. -/

namespace Tridisk.Ray

noncomputable section

open scoped BigOperators

def leafSeries {n : ℕ} (s : Leaf n) : TermSeries n := [⟨1, leafUnit s⟩]

def leafChildren {n : ℕ} (a b : Fin n) : TermSeries n :=
  combineChildren (rho n) (sigma n) (List.ofFn fun c : Fin n => leafSeries (a,b,c))

def branchChildren {n : ℕ} (a : Fin n) : TermSeries n :=
  combineChildren (rho n) (sigma n) (List.ofFn fun b : Fin n => leafChildren a b)

def raySeries (n : ℕ) : TermSeries n :=
  combineChildren (rho n) (sigma n) (List.ofFn fun a : Fin n => branchChildren a)

theorem evalSeries_leaf_norm {n : ℕ} {z : Coordinate → ℂ} (hz : ∀ i, ‖z i‖ = 1) (s : Leaf n) :
    ‖evalSeries z (leafSeries s)‖ = 1 := by
  simp [evalSeries, leafSeries, LabelledTerm.eval, labelledExponent_singleton, norm_prod, hz]

theorem evalSeries_raySeries_bound {n : ℕ} (hn : 2 ≤ n) {z : Coordinate → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) : ‖evalSeries z (raySeries n)‖ ≤ 1 := by
  have hρσ : rho n ^ 2 + sigma n ^ 2 ≤ 1 := (rho_sq_add_sigma_sq hn).le
  unfold raySeries
  apply evalSeries_combineChildren hz hρσ
  intro f hf
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hf
  unfold branchChildren
  apply evalSeries_combineChildren hz hρσ
  intro f hf
  obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hf
  unfold leafChildren
  apply evalSeries_combineChildren hz hρσ
  intro f hf
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hf
  exact (evalSeries_leaf_norm hz (a,b,c)).le

theorem leafSeries_mass {n : ℕ} (s : Leaf n) :
    termBetween (massProjection n) 1 1 (leafSeries s) := by
  intro t ht
  have he : t = ⟨1, leafUnit s⟩ := by simpa [leafSeries] using ht
  subst t
  simp [massProjection, leafUnit]

theorem raySeries_mass {n : ℕ} : termBetween (massProjection n) 1 1 (raySeries n) := by
  unfold raySeries
  apply combineChildren_mass
  intro f hf
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hf
  unfold branchChildren
  apply combineChildren_mass
  intro f hf
  obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hf
  unfold leafChildren
  apply combineChildren_mass
  intro f hf
  obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hf
  exact leafSeries_mass (a,b,c)

end

end Tridisk.Ray


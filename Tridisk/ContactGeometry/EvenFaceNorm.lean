import Tridisk.ContactGeometry.EvenPart
import Tridisk.Foundations.TorusMaximum
import Tridisk.Foundations.HomogeneousQuadraticRepresentation

/-! Constant and homogeneous quadratic terms align under a common
unimodular change of the input. -/

namespace Tridisk.ContactGeometry

open MvPolynomial
open scoped ENNReal

theorem eval_homogeneous_quadratic_scale {d : ℕ} {q : Polynomial d} (hq : q.IsHomogeneous 2)
    (u : ℂ) (z : Fin d → ℂ) : eval (fun i => u*z i) q = u^2*eval z q := by
  obtain ⟨A, _, rfl⟩ := exists_symmetric_quadraticPolynomial q hq
  simp only [eval_quadraticPolynomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem torusNorm_C_add_homogeneous {d : ℕ} (c : ℂ) {q : Polynomial d} (hq : q.IsHomogeneous 2) :
    torusNorm (C c+q) = ENNReal.ofReal ‖c‖ + torusNorm q := by
  apply le_antisymm
  · apply iSup_le
    intro z
    simp only [map_add, eval_C]
    exact ((ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ENNReal.ofReal_add_le).trans
      (add_le_add_left (le_iSup (fun w : Torus d => ENNReal.ofReal ‖eval w.val q‖) z) _)
  · obtain ⟨z, hz⟩ := exists_torus_norming_point q
    rw [hz, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    have hfinite := (torusNorm_lt_top (C c+q)).ne
    rw [← ENNReal.ofReal_toReal hfinite]
    refine ENNReal.ofReal_le_ofReal (evenPart_bound (l := 0) ?_)
    intro u hu
    let w : Torus d := ⟨fun j => u*z.val j, fun j => by rw [norm_mul, hu, z.property j, one_mul]⟩
    have hp := ENNReal.toReal_mono hfinite
      (le_iSup (fun v : Torus d => ENNReal.ofReal ‖eval v.val (C c+q)‖) w)
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hp
    simp only [w, map_add, eval_C, eval_homogeneous_quadratic_scale hq] at hp
    simpa using hp

end Tridisk.ContactGeometry

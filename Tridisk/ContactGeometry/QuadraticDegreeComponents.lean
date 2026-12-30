import Tridisk.MixedDegree.HomogeneousLift
import Tridisk.ContactGeometry.EvenPart
import Mathlib.Tactic

/-! The constant, linear and homogeneous quadratic parts and their scalar probes. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Matrix Complex
open scoped BigOperators ComplexConjugate ENNReal

noncomputable def linearComponent {d : ℕ} (l : Fin d → ℂ) : Polynomial d :=
  ∑ i, C (l i) * X i

theorem eval_linearComponent {d : ℕ} (l : Fin d → ℂ) (z : Fin d → ℂ) :
    eval z (linearComponent l) = ∑ i, l i * z i := by simp [linearComponent]

/-- Decompose an arbitrary degree-at-most-two polynomial using the symmetric
coefficient matrix of the homogeneous lift. -/
theorem exists_quadratic_degree_components {d : ℕ} (p : Polynomial d)
    (hp : p.totalDegree ≤ 2) :
    ∃ c : ℂ, ∃ l : Fin d → ℂ, ∃ A : Matrix (Fin d) (Fin d) ℂ,
      A.IsSymm ∧ p = C c + linearComponent l + quadraticPolynomial A := by
  obtain ⟨B, hB, hb⟩ := exists_symmetric_homogeneousLift p hp
  let A := B.submatrix Fin.succ Fin.succ
  refine ⟨B 0 0, fun i => B 0 i.succ + B i.succ 0, A, hB.submatrix _, ?_⟩
  conv_lhs => rw [← pinLift_homogeneousLift p, ← hb]
  rw [map_quadraticPolynomial, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, pinLift_X_zero, pinLift_X_succ, one_mul, mul_one]
  rw [Finset.sum_add_distrib, show B (0 : Fin (d+1)) 0 • (1 : Polynomial d) = C (B 0 0) by
    simp [Algebra.smul_def]]
  have hquad : (∑ i : Fin d, ∑ j : Fin d, B i.succ j.succ • (X i * X j)) =
      quadraticPolynomial A := by
    simp [quadraticPolynomial, A, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [hquad]
  have hlin : (∑ j : Fin d, B 0 j.succ • X j) + (∑ i : Fin d, B i.succ 0 • X i) =
      linearComponent (fun i => B 0 i.succ + B i.succ 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [← add_smul]
      simp [linearComponent, Algebra.smul_def, MvPolynomial.algebraMap_eq])
  rw [← hlin]
  abel

theorem eval_degree_components_radial {d : ℕ} (c : ℂ) (l : Fin d → ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) (z : Fin d → ℂ) (t : ℂ) :
    eval (fun i => t * z i) (C c + linearComponent l + quadraticPolynomial A) =
      c + t * eval z (linearComponent l) + t ^ 2 * eval z (quadraticPolynomial A) := by
  simp only [map_add, eval_C, eval_linearComponent, eval_quadraticPolynomial, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem scalar_eval_le_one {d : ℕ} {p : Polynomial d} (h : polydiskNorm p ≤ 1)
    (z : Fin d → ℂ) (hz : z ∈ ClosedPolydisk d) : ‖eval z p‖ ≤ 1 := by
  have hB : ENNReal.ofReal ‖eval z p‖ ≤ 1 :=
    (le_iSup (fun w : ClosedPolydisk d => ENNReal.ofReal ‖eval w.val p‖) ⟨z, hz⟩).trans h
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (by simpa using hB)

theorem radial_bound_one_closed {d : ℕ} {c : ℂ} {l : Fin d → ℂ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : polydiskNorm (C c + linearComponent l + quadraticPolynomial A) ≤ 1)
    (z : ClosedPolydisk d) :
    ∀ t : ℂ, ‖t‖ = 1 →
      ‖c + t * eval z.val (linearComponent l) + t ^ 2 * eval z.val (quadraticPolynomial A)‖ ≤ 1 := by
  intro t ht
  rw [← eval_degree_components_radial]
  exact scalar_eval_le_one h _ (fun i => by simpa [norm_mul, ht] using z.property i)

theorem radial_bound_one {d : ℕ} {c : ℂ} {l : Fin d → ℂ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : polydiskNorm (C c + linearComponent l + quadraticPolynomial A) ≤ 1)
    (z : Torus d) :
    ∀ t : ℂ, ‖t‖ = 1 →
      ‖c + t * eval z.val (linearComponent l) + t ^ 2 * eval z.val (quadraticPolynomial A)‖ ≤ 1 :=
  radial_bound_one_closed h ⟨z.val, torus_subset_closedPolydisk d z.property⟩

theorem evenPart_pointwise {d : ℕ} (c : ℂ) (l : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (h : polydiskNorm (C c + linearComponent l + quadraticPolynomial A) ≤ 1)
    (z : Torus d) : ‖c‖ + ‖eval z.val (quadraticPolynomial A)‖ ≤ 1 :=
  evenPart_bound (radial_bound_one h z)

noncomputable def aligningPhase (c : ℂ) : ℂ :=
  if c = 0 then 1 else conj c / (‖c‖ : ℂ)

@[simp] theorem aligningPhase_unit (c : ℂ) : ‖aligningPhase c‖ = 1 := by
  unfold aligningPhase
  split_ifs with h
  · simp
  · simp [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg c), norm_ne_zero_iff.mpr h]

@[simp] theorem mul_aligningPhase (c : ℂ) : c * aligningPhase c = (‖c‖ : ℂ) := by
  unfold aligningPhase
  split_ifs with h
  · simp [h]
  · rw [← mul_div_assoc, Complex.mul_conj, ← Complex.sq_norm]
    push_cast
    rw [pow_two, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

/-- Exact torus norm of a linear component. -/
theorem linearComponent_scalarNorm {d : ℕ} (l : Fin d → ℂ) :
    polydiskNorm (linearComponent l) = ENNReal.ofReal (∑ i, ‖l i‖) := by
  rw [polydiskNorm_eq_torusNorm]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun z => ENNReal.ofReal_le_ofReal ?_
    rw [eval_linearComponent]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    simp [norm_mul, z.property i]
  · let z : Torus d := ⟨fun i => aligningPhase (l i), fun i => aligningPhase_unit _⟩
    have hZ : eval z.val (linearComponent l) = ((∑ i, ‖l i‖ : ℝ) : ℂ) := by
      simp [z, eval_linearComponent]
    have hNorm : ‖eval z.val (linearComponent l)‖ = ∑ i, ‖l i‖ := by
      rw [hZ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact Finset.sum_nonneg (fun i _ => norm_nonneg (l i))
    rw [← hNorm]
    exact le_iSup (fun z : Torus d => ENNReal.ofReal ‖eval z.val (linearComponent l)‖) z

theorem noConstant_pointwise_closed {d : ℕ} (l : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (h : polydiskNorm (linearComponent l + quadraticPolynomial A) ≤ 1)
    (z : ClosedPolydisk d) : ‖eval z.val (linearComponent l)‖ + ‖eval z.val (quadraticPolynomial A)‖ ≤ 1 := by
  let u := eval z.val (linearComponent l)
  let v := eval z.val (quadraticPolynomial A)
  let t := conj (aligningPhase u) * aligningPhase v
  have ht : ‖t‖ = 1 := by simp [t, norm_mul]
  have hT : polydiskNorm (C (0 : ℂ) + linearComponent l + quadraticPolynomial A) ≤ 1 := by simpa using h
  have H := radial_bound_one_closed hT z t ht
  change ‖0 + t * u + t^2*v‖ ≤ 1 at H
  have he : aligningPhase u * (t*u+t^2*v) = t * (((‖u‖ + ‖v‖ : ℝ) : ℂ)) := by
    have hp : aligningPhase u * conj (aligningPhase u) = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, aligningPhase_unit, one_pow, Complex.ofReal_one]
    push_cast
    calc
      _ = t * (u * aligningPhase u + (v * aligningPhase v) * (aligningPhase u * conj (aligningPhase u))) := by
        dsimp [t]
        ring
      _ = _ := by simp [hp]
  have hN := congrArg (fun w : ℂ => ‖w‖) he
  rw [zero_add] at H
  simp only [norm_mul, aligningPhase_unit, one_mul, ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))] at hN
  change ‖u‖ + ‖v‖ ≤ 1
  linarith only [hN, H]

theorem noConstant_pointwise {d : ℕ} (l : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (h : polydiskNorm (linearComponent l + quadraticPolynomial A) ≤ 1)
    (z : Torus d) : ‖eval z.val (linearComponent l)‖ + ‖eval z.val (quadraticPolynomial A)‖ ≤ 1 :=
  noConstant_pointwise_closed l A h ⟨z.val, torus_subset_closedPolydisk d z.property⟩

end Tridisk.ContactGeometry

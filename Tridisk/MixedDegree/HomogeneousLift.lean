import Tridisk.Foundations.HomogeneousQuadraticRepresentation
import Tridisk.Foundations.TorusMaximum

/-!
# Homogeneous lift of a quadratic

The added coordinate has index zero; the original coordinates have successor
indices. Pinning the added coordinate to the identity recovers the original
polynomial. Free variation of this coordinate preserves the scalar norm but
can increase the operator norm.
-/

namespace Tridisk

open scoped ENNReal
open MvPolynomial

variable {d : ℕ}

/-- The polynomial (z_0^2 p(z/z_0)), defined at all points. -/
noncomputable def homogeneousLift (p : Polynomial d) : Polynomial (d + 1) :=
  ∑ m ∈ p.support, X (0 : Fin (d + 1)) ^ (2 - m.degree) *
    rename Fin.succ (monomial m (coeff m p))

theorem homogeneousLift_isHomogeneous (p : Polynomial d) (hp : p.totalDegree ≤ 2) :
    (homogeneousLift p).IsHomogeneous 2 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hdeg : m.degree ≤ 2 := (le_totalDegree hm).trans hp
  have hm' := MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := @Fin.succ d)
    (isHomogeneous_monomial (coeff m p) (rfl : m.degree = m.degree))
  simpa only [Nat.sub_add_cancel hdeg] using
    (isHomogeneous_X_pow (R := ℂ) (0 : Fin (d + 1)) (2 - m.degree)).mul hm'

theorem exists_symmetric_homogeneousLift (p : Polynomial d) (hp : p.totalDegree ≤ 2) :
    ∃ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ,
      A.IsSymm ∧ quadraticPolynomial A = homogeneousLift p :=
  exists_symmetric_quadraticPolynomial _ (homogeneousLift_isHomogeneous p hp)

/-- Substitute one into the distinguished coordinate. -/
noncomputable def pinLift : Polynomial (d + 1) →ₐ[ℂ] Polynomial d :=
  aeval (Fin.cases 1 X)

@[simp] theorem pinLift_X_zero : (pinLift (d := d)) (X 0) = 1 := by
  simp [pinLift]

@[simp] theorem pinLift_X_succ (i : Fin d) : pinLift (X i.succ) = X i := by
  simp [pinLift]

@[simp] theorem pinLift_rename (p : Polynomial d) :
    pinLift (rename Fin.succ p) = p := by
  have h : pinLift.comp (rename Fin.succ) = AlgHom.id ℂ (Polynomial d) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact DFunLike.congr_fun h p

@[simp] theorem pinLift_homogeneousLift (p : Polynomial d) : pinLift (homogeneousLift p) = p := by
  simpa only [homogeneousLift, map_sum, map_mul, map_pow, pinLift_X_zero, one_pow, one_mul,
    pinLift_rename] using p.as_sum.symm

theorem eval_pinLift (q : Polynomial (d + 1)) (z : Fin d → ℂ) :
    eval z (pinLift q) = eval (Fin.cases 1 z) q := by
  change ((MvPolynomial.aeval z).comp pinLift) q = MvPolynomial.aeval (Fin.cases 1 z) q
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem eval_homogeneousLift (p : Polynomial d) (hp : p.totalDegree ≤ 2)
    (z : Fin (d + 1) → ℂ) (hz : z 0 ≠ 0) :
    eval z (homogeneousLift p) = z 0 ^ 2 * eval (fun i => z i.succ / z 0) p := by
  let w : Fin d → ℂ := fun i => z i.succ / z 0
  let v : Fin (d + 1) → ℂ := Fin.cases 1 w
  have hv (i : Fin (d + 1)) : z i = z 0 * v i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [v]
    · simp only [v, Fin.cases_succ, w]
      field_simp
  obtain ⟨A, _, hA⟩ := exists_symmetric_homogeneousLift p hp
  have hpin : eval v (homogeneousLift p) = eval w p := by
    rw [← eval_pinLift, pinLift_homogeneousLift]
  rw [← hpin, ← hA, eval_quadraticPolynomial, eval_quadraticPolynomial]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hv i, hv j]
  ring

theorem polydiskNorm_homogeneousLift (p : Polynomial d) (hp : p.totalDegree ≤ 2) :
    polydiskNorm (homogeneousLift p) = polydiskNorm p := by
  simp only [polydiskNorm_eq_torusNorm]
  apply le_antisymm
  · refine iSup_le fun z => ?_
    have hz0 : z.val 0 ≠ 0 := by
      have h := z.property 0
      intro h0
      simp [h0] at h
    let w : Torus d := ⟨fun i => z.val i.succ / z.val 0, fun i => by
      rw [norm_div, (show ‖z.val i.succ‖ = 1 from z.property i.succ),
        (show ‖z.val 0‖ = 1 from z.property 0), div_one]⟩
    change ENNReal.ofReal ‖eval z.val (homogeneousLift p)‖ ≤ torusNorm p
    rw [eval_homogeneousLift p hp z.val hz0, norm_mul, norm_pow, z.property, one_pow, one_mul]
    exact le_iSup (fun w : Torus d => ENNReal.ofReal ‖eval w.val p‖) w
  · refine iSup_le fun w => ?_
    let z : Torus (d + 1) := ⟨Fin.cases 1 w.val,
      fun i => Fin.cases (by simp) (fun j => by simpa using w.property j) i⟩
    have h : eval z.val (homogeneousLift p) = eval w.val p := by
      change eval (Fin.cases 1 w.val) (homogeneousLift p) = _
      rw [← eval_pinLift, pinLift_homogeneousLift]
    rw [← h]
    exact le_iSup (fun z : Torus (d + 1) => ENNReal.ofReal ‖eval z.val (homogeneousLift p)‖) z

/-- Insert the identity operator as the extra coordinate. -/
noncomputable def pinnedTuple {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : ContractionTuple d E) : ContractionTuple (d + 1) E where
  operator := Fin.cases 1 T.operator
  contractive := Fin.cases ContinuousLinearMap.norm_id_le T.contractive
  commutes i j := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Commute.one_left _
    · refine Fin.cases ?_ (T.commutes i) j
      exact Commute.one_right _

theorem evaluate_pinnedTuple {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : ContractionTuple d E) (q : Polynomial (d + 1)) :
    evaluate q (pinnedTuple T) = evaluate (pinLift q) T := by
  simp only [← evaluationHom_eq_evaluate]
  have h : evaluationHom (pinnedTuple T) = (evaluationHom T).comp pinLift := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [pinnedTuple]
  rw [h, AlgHom.comp_apply]

/-- Identity-pinned evaluation is one of the free homogeneous evaluations. -/
theorem schurAglerNorm_le_homogeneousLift (p : Polynomial d) :
    schurAglerNorm p ≤ schurAglerNorm (homogeneousLift p) := by
  apply sSup_le
  rintro _ ⟨E, g, h, hc, T, rfl⟩
  letI := g
  letI := h
  letI := hc
  rw [← pinLift_homogeneousLift p, ← evaluate_pinnedTuple T, pinLift_homogeneousLift]
  exact evaluation_le_schurAglerNorm _ _

end Tridisk

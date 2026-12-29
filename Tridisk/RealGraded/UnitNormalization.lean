import Tridisk.RealGraded.UnitColumns
import Tridisk.RealGraded.MiddleCompression
import Tridisk.RealGraded.ScalarMatrixMaximum

/-!
# Reducing subunit columns to unit columns

The coordinate radii multiply the variables of the polynomial. The extra
middle coordinate used for zero columns disappears from all three recovered
moments, so the resulting graded evaluation compresses to the original one.
-/

namespace Tridisk.RealGraded

open scoped Matrix Matrix.L2OpNorm
open Matrix


variable {n a : Type} [Fintype n] [Fintype a]
  [DecidableEq n] [DecidableEq a]

private def zeroPadding (f : Fin 3 → n → ℂ) (i : Fin 3) : n ⊕ Unit → ℂ :=
  Sum.elim (f i) (fun _ => 0)

private def paddingInclusion : Matrix (n ⊕ Unit) n ℂ :=
  fun i j => if i = .inl j then 1 else 0

private theorem paddingInclusion_isometry :
    (paddingInclusion (n := n))ᴴ * (paddingInclusion (n := n)) = (1 : Matrix n n ℂ) := by
  ext i j
  simp [paddingInclusion, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
    Matrix.one_apply, apply_ite, mul_ite, ite_mul]
  split_ifs with h
  · exact h.symm
  · exact Ne.symm h

private theorem paddingInclusion_adjoint_mulVec (f : Fin 3 → n → ℂ) (i : Fin 3) :
    (paddingInclusion (n := n))ᴴ *ᵥ zeroPadding f i = f i := by
  funext k
  simp [paddingInclusion, zeroPadding, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, apply_ite, ite_mul, eq_comm]

private theorem paddingInclusion_vecMul (f : Fin 3 → n → ℂ) (i : Fin 3) :
    zeroPadding f i ᵥ* paddingInclusion = f i := by
  funext k
  simp [paddingInclusion, zeroPadding, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
    mul_ite]

private theorem gradedNorm_le_zeroPadding (p : a → a → Polynomial 3) (u v : Fin 3 → n → ℂ) :
    ‖gradedEval p u v‖ ≤ ‖gradedEval p (zeroPadding u) (zeroPadding v)‖ := by
  apply gradedNorm_middle_compression p paddingInclusion u v (zeroPadding u) (zeroPadding v)
    paddingInclusion_isometry (paddingInclusion_adjoint_mulVec u) (paddingInclusion_vecMul v)
  intro i j
  simp [zeroPadding, Fintype.sum_sum_type]

/-- A complete bound for unit real columns implies the same bound for
subunit real columns, including zero columns. -/
theorem complete_bound_of_unit_bound {R : ℝ}
    (hunit : ∀ (m : Type) [Fintype m] [DecidableEq m]
      (p : a → a → Polynomial 3) (v : Fin 3 → m → ℝ),
      (∀ i, ∑ k, v i k ^ 2 = 1) →
      (∀ z ∈ ClosedPolydisk 3, ‖scalarEval p z‖ ≤ R) →
      ‖gradedEval p (fun i k => (v i k : ℂ)) (fun i k => (v i k : ℂ))‖ ≤ gamma * R)
    (p : a → a → Polynomial 3) (u : Fin 3 → n → ℝ)
    (hu : ∀ i, ∑ k, u i k ^ 2 ≤ 1)
    (hp : ∀ z ∈ ClosedPolydisk 3, ‖scalarEval p z‖ ≤ R) :
    ‖gradedEval p (fun i k => (u i k : ℂ)) (fun i k => (u i k : ℂ))‖ ≤ gamma * R := by
  obtain ⟨ρ, v, hρ, hv, hscale⟩ := exists_unit_padding u hu
  let ρC : Fin 3 → ℂ := fun i => ρ i
  let vC : Fin 3 → n ⊕ Unit → ℂ := fun i k => v i k
  let q : a → a → Polynomial 3 := fun i j => coordinateScale ρC (p i j)
  have hq : ∀ z ∈ ClosedPolydisk 3, ‖scalarEval q z‖ ≤ R := by
    intro z hz
    have hsz : (fun i => ρC i * z i) ∈ ClosedPolydisk 3 := by
      intro i
      rw [norm_mul, show ‖ρC i‖ = ρ i by
        simp [ρC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ i).1]]
      exact (mul_le_of_le_one_right (hρ i).1 (hz i)).trans (hρ i).2
    have he : scalarEval q z = scalarEval p (fun i => ρC i * z i) := by
      ext i j
      exact eval_coordinateScale ρC z (p i j)
    rw [he]
    exact hp _ hsz
  have hscaleC : (fun i k => ρC i * vC i k) = zeroPadding (fun i k => (u i k : ℂ)) := by
    funext i k
    cases k with
    | inl j =>
      change (ρ i : ℂ) * (v i (.inl j) : ℂ) = (u i j : ℂ)
      exact_mod_cast hscale i (.inl j)
    | inr j =>
      change (ρ i : ℂ) * (v i (.inr j) : ℂ) = 0
      exact_mod_cast hscale i (.inr j)
  refine (gradedNorm_le_zeroPadding p _ _).trans ?_
  rw [← hscaleC, ← graded_eval_coordinateScale p vC ρC]
  exact hunit (n ⊕ Unit) q v hv hq

/-- The unit-column theorem with a closed-polydisk bound also gives the
subunit-column theorem with a torus bound. -/
theorem complete_torus_bound_of_unit_bound {R : ℝ} (hR : 0 ≤ R)
    (hunit : ∀ (m : Type) [Fintype m] [DecidableEq m]
      (p : a → a → Polynomial 3) (v : Fin 3 → m → ℝ),
      (∀ i, ∑ k, v i k ^ 2 = 1) →
      (∀ z ∈ ClosedPolydisk 3, ‖scalarEval p z‖ ≤ R) →
      ‖gradedEval p (fun i k => (v i k : ℂ)) (fun i k => (v i k : ℂ))‖ ≤ gamma * R)
    (p : a → a → Polynomial 3) (u : Fin 3 → n → ℝ)
    (hu : ∀ i, ∑ k, u i k ^ 2 ≤ 1)
    (hp : ∀ z ∈ Torus 3, ‖scalarEval p z‖ ≤ R) :
    ‖gradedEval p (fun i k => (u i k : ℂ)) (fun i k => (u i k : ℂ))‖ ≤ gamma * R :=
  complete_bound_of_unit_bound hunit p u hu (scalarEval_le_on_closedPolydisk p hR hp)

end Tridisk.RealGraded

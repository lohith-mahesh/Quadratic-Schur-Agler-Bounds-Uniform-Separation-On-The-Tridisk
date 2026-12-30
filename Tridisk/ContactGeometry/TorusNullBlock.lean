import Tridisk.ContactGeometry.TorusNullDirection
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.StdBasis

/-! The literal positive-semidefinite block matrix of the degenerate
contact test. The last summand has one coordinate. -/

namespace Tridisk.ContactGeometry

open Matrix MvPolynomial
open scoped Matrix

noncomputable def contactJetBlockMatrix {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (L : Fin d → ℝ) (A : ℝ) : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  fromBlocks (-H) (fun i _ => -L i / 2) (fun _ j => -L j / 2) (fun _ _ => -A / 12)

private theorem contactJetBlock_form {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (L w : Fin d → ℝ) (A s : ℝ) :
    let x : Fin d ⊕ Fin 1 → ℝ := Sum.elim w (fun _ => s)
    dotProduct (star x) (contactJetBlockMatrix H L A *ᵥ x) =
      -dotProduct w (H *ᵥ w) - s*(∑ i,L i*w i) - s^2*A/12 := by
  let B : Matrix (Fin d) (Fin 1) ℝ := fun i _ => -L i/2
  let C : Matrix (Fin 1) (Fin d) ℝ := fun _ j => -L j/2
  let D : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => -A/12
  let v : Fin 1 → ℝ := fun _ => s
  change dotProduct (star (Sum.elim w v)) (fromBlocks (-H) B C D *ᵥ Sum.elim w v) = _
  rw [show star (Sum.elim w v) = Sum.elim w v from star_trivial _,
    Matrix.fromBlocks_mulVec]
  change dotProduct (Sum.elim w v) (Sum.elim ((-H) *ᵥ w + B *ᵥ v)
    (C *ᵥ w + D *ᵥ v)) = _
  rw [sumElim_dotProduct_sumElim,dotProduct_add,dotProduct_add,
    Matrix.neg_mulVec,dotProduct_neg]
  have hb : dotProduct w (B *ᵥ v) = (-s/2)*(∑ i,L i*w i) := by
    simp only [B,v,dotProduct,Matrix.mulVec,Fin.sum_univ_one]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc : dotProduct v (C *ᵥ w) = (-s/2)*(∑ i,L i*w i) := by
    simp only [C,v,dotProduct,Matrix.mulVec,Fin.sum_univ_one,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hd : dotProduct v (D *ᵥ v) = -s^2*A/12 := by
    simp only [D,v,dotProduct,Matrix.mulVec,Fin.sum_univ_one]
    ring
  rw [hb,hc,hd]
  ring

theorem contactJetBlock_posSemidef_of_form {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (L : Fin d → ℝ) (A : ℝ) (hH : H.IsSymm)
    (h : ∀ w : Fin d → ℝ, ∀ s : ℝ,
      0 ≤ -dotProduct w (H *ᵥ w)-s*(∑ i,L i*w i)-s^2*A/12) :
    (contactJetBlockMatrix H L A).PosSemidef := by
  refine ⟨?_,?_⟩
  · unfold contactJetBlockMatrix
    apply Matrix.IsHermitian.fromBlocks
    · ext i j
      simp [Matrix.conjTranspose_apply,hH.apply i j]
    · ext i j
      simp [Matrix.conjTranspose_apply]
    · ext i j
      simp [Matrix.conjTranspose_apply]
  · intro x
    let w (i : Fin d) := x (Sum.inl i)
    let s := x (Sum.inr (0 : Fin 1))
    have hx : x = Sum.elim w (fun _ : Fin 1 => s) := by
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        have he : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
    rw [hx,contactJetBlock_form]
    exact h w s

private theorem linearForm_coordinate_expansion {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (w : Fin d → ℝ) :
    L w = ∑ i, w i * L (Pi.single i 1) := by
  conv_lhs => rw [← (Pi.basisFun ℝ (Fin d)).sum_repr w]
  simp [Pi.basisFun_apply,smul_eq_mul]

noncomputable def torusContactHessianMatrix {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => torusContactHessian p z (Pi.single i 1) (Pi.single j 1)

private theorem torusContactHessianMatrix_form {d : ℕ} (p : Polynomial d)
    (z : Fin d → ℂ) (w : Fin d → ℝ) :
    dotProduct w (torusContactHessianMatrix p z *ᵥ w) = torusContactHessian p z w w := by
  symm
  calc
    _ = ∑ i, w i * torusContactHessian p z w (Pi.single i 1) :=
        linearForm_coordinate_expansion (torusContactHessianLinear p z w) w
    _ = ∑ i, w i * (∑ j, w j * torusContactHessian p z (Pi.single i 1) (Pi.single j 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [torusContactHessian_symm p z w]
      exact congrArg (w i * ·) (linearForm_coordinate_expansion (torusContactHessianLinear p z
        (Pi.single i 1)) w)
    _ = _ := by
      simp only [dotProduct,Matrix.mulVec,torusContactHessianMatrix,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem torusContact_nullDirection_posSemidef {d : ℕ} (p : Polynomial d) (z : Torus d)
    (h : ∀ x : Torus d, ‖eval x.val p‖ ≤ ‖eval z.val p‖)
    (v : Fin d → ℝ) (hv : ∀ w, torusContactHessian p z.val v w = 0) :
    torusContactCubic p z.val v v = 0 ∧
      (contactJetBlockMatrix (torusContactHessianMatrix p z.val)
        (fun i => torusContactCubic p z.val v (Pi.single i 1))
        (torusContactQuartic p z.val v)).PosSemidef := by
  obtain ⟨hc,hblock⟩ := torusContact_nullDirection_condition p z h v hv
  refine ⟨hc,contactJetBlock_posSemidef_of_form _ _ _ ?_ ?_⟩
  · ext i j
    exact torusContactHessian_symm p z.val (Pi.single j 1) (Pi.single i 1)
  · intro w s
    rw [torusContactHessianMatrix_form]
    have hh := linearForm_coordinate_expansion (torusContactCubic p z.val v) w
    have hL : (∑ i, torusContactCubic p z.val v (Pi.single i 1)*w i) =
        torusContactCubic p z.val v w := by
      rw [hh]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hL]
    exact hblock w s

end Tridisk.ContactGeometry


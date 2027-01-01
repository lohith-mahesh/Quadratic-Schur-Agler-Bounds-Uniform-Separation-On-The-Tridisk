import Tridisk.Homogeneous.LeafExtension
import Tridisk.Foundations.Constants
import Tridisk.Homogeneous.DegenerateGramCases
import Tridisk.MixedDegree.HomogeneousLift

/-! The four-variable consequence of the pendant-extension theorem.
A variable of degree at most one can be placed first by relabeling.
The sharp comparison on the remaining three coordinates is an explicit
hypothesis, so this reduction needs no computational certificates. -/

namespace Tridisk

open scoped ENNReal Matrix

private theorem leafThreshold_le_gamma : 7 * Real.sqrt 21 / 27 ≤ gamma := by
  have hs : Real.sqrt 21 < (23 : ℝ) / 5 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith only [hs, gamma_bounds.1]

/-- The sharp three-variable comparison, as input to the pendant reduction. -/
def SharpTridiskQuadraticBound : Prop :=
  ∀ (A : Matrix (Fin 3) (Fin 3) ℂ), A.IsSymm →
    schurAglerNorm (quadraticPolynomial A) ≤
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial A)

/-- A four-variable homogeneous quadratic with a pendant first variable
satisfies the sharp tridisk bound. A zero mixed coefficient also permits
an isolated first variable. -/
theorem fourVariable_pendant_schurAgler_upper_of_core
    (hcore : SharpTridiskQuadraticBound)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) (p : Fin 3) (a b : ℂ) :
    schurAglerNorm (quadraticPolynomial (pendantMatrix A p a b)) ≤
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial (pendantMatrix A p a b)) := by
  apply pendant_extension A p a b leafThreshold_le_gamma
  intro D
  apply hcore
  apply Matrix.IsSymm.ext
  intro i j
  change A j i + (if j = p ∧ i = p then D else 0) =
    A i j + (if i = p ∧ j = p then D else 0)
  rw [hA.apply i j]
  by_cases hi : i = p <;> by_cases hj : j = p <;> simp [hi, hj]

private theorem pendant_polydiskNorm_le_rename_perm {d : ℕ} (q : Polynomial d)
    (σ : Equiv.Perm (Fin d)) : polydiskNorm q ≤ polydiskNorm (MvPolynomial.rename σ q) := by
  refine iSup_le fun z => ?_
  let w : ClosedPolydisk d := ⟨z.val ∘ σ.symm, fun i => z.property (σ.symm i)⟩
  have hw : w.val ∘ σ = z.val := by
    funext i
    simp [w]
  have h := le_iSup (fun v : ClosedPolydisk d =>
    ENNReal.ofReal ‖MvPolynomial.eval v.val (MvPolynomial.rename σ q)‖) w
  rwa [MvPolynomial.eval_rename, hw] at h

private theorem pendantQuadratic_rename_reindexed {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (σ : Equiv.Perm (Fin d)) :
    MvPolynomial.rename σ (quadraticPolynomial (fun k l => M (σ k) (σ l))) =
      quadraticPolynomial M := by
  simp only [quadraticPolynomial, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  refine Fintype.sum_equiv σ _ _ (fun k => ?_)
  exact Fintype.sum_equiv σ _ _ (fun l => rfl)

private theorem exists_pendant_rename_of_sparse_row (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : M.IsSymm) (i j : Fin 4) (hij : i ≠ j)
    (hsparse : ∀ k, k ≠ i → k ≠ j → M i k = 0) :
    ∃ (σ : Equiv.Perm (Fin 4)) (A : Matrix (Fin 3) (Fin 3) ℂ)
      (p : Fin 3) (a b : ℂ), A.IsSymm ∧
        quadraticPolynomial M =
          MvPolynomial.rename σ (quadraticPolynomial (pendantMatrix A p a b)) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hσ0 : σ 0 = i := Equiv.swap_apply_left _ _
  have hσj : σ.symm j ≠ 0 := by
    intro h
    have hh := congrArg σ h
    rw [Equiv.apply_symm_apply, hσ0] at hh
    exact hij hh.symm
  let p : Fin 3 := (σ.symm j).pred hσj
  have hσp : σ p.succ = j := by
    change σ ((σ.symm j).pred hσj).succ = j
    rw [Fin.succ_pred, Equiv.apply_symm_apply]
  let B (k l : Fin 4) := M (σ k) (σ l)
  let A : Matrix (Fin 3) (Fin 3) ℂ := fun k l => B k.succ l.succ
  have hB (k l : Fin 4) : B l k = B k l := hM.apply (σ k) (σ l)
  have hA : A.IsSymm := Matrix.IsSymm.ext fun k l => hB k.succ l.succ
  have hz (k : Fin 3) (hk : k ≠ p) : B 0 k.succ = 0 := by
    change M (σ 0) (σ k.succ) = 0
    rw [hσ0]
    apply hsparse
    · rw [← hσ0]
      exact fun h => Fin.succ_ne_zero _ (σ.injective h)
    · rw [← hσp]
      exact fun h => hk (Fin.succ_inj.mp (σ.injective h))
  have hform : B = pendantMatrix A p (B 0 0) (2 * B 0 p.succ) := by
    funext k l
    refine Fin.cases ?_ (fun k' => ?_) k
    · refine Fin.cases ?_ (fun l' => ?_) l
      · rfl
      · simp only [pendantMatrix, Fin.cases_zero, Fin.cases_succ]
        by_cases h : l' = p
        · subst l'
          rw [if_pos rfl]
          ring
        · simp only [if_neg h, hz _ h]
    · refine Fin.cases ?_ (fun l' => ?_) l
      · simp only [pendantMatrix, Fin.cases_zero, Fin.cases_succ]
        rw [hB 0 k'.succ]
        by_cases h : k' = p
        · subst k'
          rw [if_pos rfl]
          ring
        · simp only [if_neg h, hz _ h]
      · rfl
  refine ⟨σ, A, p, B 0 0, 2 * B 0 p.succ, hA, ?_⟩
  rw [← hform]
  exact (pendantQuadratic_rename_reindexed M σ).symm

/-- A four-variable homogeneous quadratic with any vertex of mixed degree
at most one satisfies the sharp tridisk comparison. -/
theorem fourVariable_schurAgler_upper_of_sparse_row_of_core (hcore : SharpTridiskQuadraticBound)
    (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : M.IsSymm) (i j : Fin 4) (hij : i ≠ j)
    (hsparse : ∀ k, k ≠ i → k ≠ j → M i k = 0) :
    schurAglerNorm (quadraticPolynomial M) ≤
      ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial M) := by
  obtain ⟨σ, A, p, a, b, hA, h⟩ := exists_pendant_rename_of_sparse_row M hM i j hij hsparse
  rw [h]
  exact (schurAglerNorm_rename_le _ σ).trans
    ((fourVariable_pendant_schurAgler_upper_of_core hcore A hA p a b).trans
      (mul_le_mul_left' (pendant_polydiskNorm_le_rename_perm _ σ) _))

/-- The free lift is bounded by the sharp tridisk factor whenever its
four-variable mixed graph, after relabeling, has a pendant or isolated vertex. -/
theorem homogeneousLift_schurAgler_upper_of_pendant_of_core
    (hcore : SharpTridiskQuadraticBound)
    (q : Polynomial 3) (hq : q.totalDegree ≤ 2) (σ : Equiv.Perm (Fin 4))
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm) (p : Fin 3) (a b : ℂ)
    (hshape : homogeneousLift q =
      MvPolynomial.rename σ (quadraticPolynomial (pendantMatrix A p a b))) :
    schurAglerNorm (homogeneousLift q) ≤ ENNReal.ofReal gamma * polydiskNorm q := by
  rw [← polydiskNorm_homogeneousLift q hq, hshape]
  exact (schurAglerNorm_rename_le _ σ).trans
    ((fourVariable_pendant_schurAgler_upper_of_core hcore A hA p a b).trans
      (mul_le_mul_left' (pendant_polydiskNorm_le_rename_perm _ σ) _))

/-- The free-lift conclusion directly from a sparse row in any symmetric
coefficient matrix of the homogeneous lift. -/
theorem homogeneousLift_schurAgler_upper_of_sparse_row_of_core
    (hcore : SharpTridiskQuadraticBound)
    (q : Polynomial 3) (hq : q.totalDegree ≤ 2)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.IsSymm)
    (hMlift : quadraticPolynomial M = homogeneousLift q)
    (i j : Fin 4) (hij : i ≠ j) (hsparse : ∀ k, k ≠ i → k ≠ j → M i k = 0) :
    schurAglerNorm (homogeneousLift q) ≤ ENNReal.ofReal gamma * polydiskNorm q := by
  rw [← polydiskNorm_homogeneousLift q hq, ← hMlift]
  exact fourVariable_schurAgler_upper_of_sparse_row_of_core hcore M hM i j hij hsparse

end Tridisk

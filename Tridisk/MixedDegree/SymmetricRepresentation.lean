import Tridisk.MixedDegree.PermutationSymmetry
import Tridisk.Homogeneous.QuadraticLowerBound
import Mathlib.Data.Finsupp.Multiset

/-! # Coefficient classification of permutation-invariant quadratics -/

namespace Tridisk

open scoped ENNReal

private noncomputable def expVar (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1
private noncomputable def expSquare (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 2
private noncomputable def expPair (i j : Fin 3) : Fin 3 →₀ ℕ := expVar i + expVar j

private theorem coeff_perm (p : Polynomial 3)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), MvPolynomial.rename σ p = p)
    (σ : Equiv.Perm (Fin 3)) (m : Fin 3 →₀ ℕ) :
    p.coeff (Finsupp.mapDomain σ m) = p.coeff m := by
  simpa only [hperm σ] using MvPolynomial.coeff_rename_mapDomain σ σ.injective p m

private theorem coeff_symm_var (p : Polynomial 3)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), MvPolynomial.rename σ p = p) (i : Fin 3) :
    p.coeff (expVar i) = p.coeff (expVar 0) := by
  simpa [expVar, Finsupp.mapDomain_single] using coeff_perm p hperm (Equiv.swap 0 i) (expVar 0)

private theorem coeff_symm_square (p : Polynomial 3)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), MvPolynomial.rename σ p = p) (i : Fin 3) :
    p.coeff (expSquare i) = p.coeff (expSquare 0) := by
  simpa [expSquare, Finsupp.mapDomain_single] using
    coeff_perm p hperm (Equiv.swap 0 i) (expSquare 0)

private theorem coeff_symm_pair (p : Polynomial 3)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), MvPolynomial.rename σ p = p)
    (i j : Fin 3) (hij : i ≠ j) :
    p.coeff (expPair i j) = p.coeff (expPair 0 1) := by
  have h2 : p.coeff (expPair 0 2) = p.coeff (expPair 0 1) := by
    simpa [expPair, expVar, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Equiv.swap_apply_def]
      using coeff_perm p hperm (Equiv.swap 1 2) (expPair 0 1)
  have h3 : p.coeff (expPair 1 2) = p.coeff (expPair 0 1) := by
    simpa [expPair, expVar, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Equiv.swap_apply_def,
      add_comm] using coeff_perm p hperm (Equiv.swap 0 2) (expPair 0 1)
  have hs (i j) : expPair i j = expPair j i := by simp [expPair, add_comm]
  fin_cases i <;> fin_cases j
  all_goals first | contradiction | rfl | exact h2 | exact h3 |
    (rw [hs]; first | rfl | exact h2 | exact h3)

private theorem supported_exponents (p : Polynomial 3) {m : Fin 3 →₀ ℕ}
    (hm : m ∈ p.support) (hp : p.totalDegree ≤ 2) :
    m = 0 ∨ (∃ i : Fin 3, m = expVar i) ∨
      (∃ i : Fin 3, m = expSquare i) ∨
      (∃ i j : Fin 3, i ≠ j ∧ m = expPair i j) := by
  classical
  let s := Finsupp.toMultiset m
  have h : s.card ≤ 2 := by
    rw [Finsupp.card_toMultiset]
    exact (MvPolynomial.le_totalDegree hm).trans hp
  interval_cases hs : s.card
  · left
    apply Multiset.toFinsupp.symm.injective
    exact (Multiset.card_eq_zero.mp hs).trans (by simp)
  · obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hs
    right; left
    refine ⟨i, Multiset.toFinsupp.symm.injective ?_⟩
    simpa [expVar, s] using hi
  · obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp hs
    have hj : m = expPair i j := by
      apply Multiset.toFinsupp.symm.injective
      simpa [s, expPair, expVar, Finsupp.toMultiset_add] using hij
    by_cases he : i = j
    · subst j
      right; right; left
      exact ⟨i, hj.trans (by simp [expPair, expVar, expSquare, ← Finsupp.single_add])⟩
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, he, hj⟩))

private theorem explicit_symmetricMixed (a b ℓ : ℂ) :
    symmetricMixedPolynomial a b ℓ =
      MvPolynomial.monomial (expSquare 0) a + MvPolynomial.monomial (expSquare 1) a +
      MvPolynomial.monomial (expSquare 2) a + MvPolynomial.monomial (expPair 0 1) (2*b) +
      MvPolynomial.monomial (expPair 0 2) (2*b) + MvPolynomial.monomial (expPair 1 2) (2*b) +
      MvPolynomial.monomial (expVar 0) ℓ + MvPolynomial.monomial (expVar 1) ℓ +
      MvPolynomial.monomial (expVar 2) ℓ := by
  apply polynomial_eq_of_torus_eval_eq
  intro z
  rw [eval_symmetricMixedPolynomial]
  simp [symmetricQuadratic, MvPolynomial.eval_monomial, expSquare, expVar, expPair,
    Finsupp.prod_add_index, Finsupp.prod_single_index, pow_add]
  ring

private theorem forall_fin3 (P : Fin 3 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem symmetricMixed_coeff_zero (a b ℓ : ℂ) :
    (symmetricMixedPolynomial a b ℓ).coeff 0 = 0 := by
  rw [explicit_symmetricMixed]
  norm_num [MvPolynomial.coeff_monomial, expSquare, expPair, expVar, Finsupp.ext_iff,
    forall_fin3, Finsupp.single_apply, Fin.ext_iff]

private theorem symmetricMixed_coeff_var (a b ℓ : ℂ) (i : Fin 3) :
    (symmetricMixedPolynomial a b ℓ).coeff (expVar i) = ℓ := by
  rw [explicit_symmetricMixed]
  fin_cases i <;>
    norm_num [MvPolynomial.coeff_monomial, expSquare, expPair, expVar, Finsupp.ext_iff,
      forall_fin3, Finsupp.single_apply, Fin.ext_iff]

private theorem symmetricMixed_coeff_square (a b ℓ : ℂ) (i : Fin 3) :
    (symmetricMixedPolynomial a b ℓ).coeff (expSquare i) = a := by
  rw [explicit_symmetricMixed]
  fin_cases i <;>
    norm_num [MvPolynomial.coeff_monomial, expSquare, expPair, expVar, Finsupp.ext_iff,
      forall_fin3, Finsupp.single_apply, Fin.ext_iff]

private theorem symmetricMixed_coeff_pair (a b ℓ : ℂ) (i j : Fin 3) (hij : i ≠ j) :
    (symmetricMixedPolynomial a b ℓ).coeff (expPair i j) = 2*b := by
  rw [explicit_symmetricMixed]
  fin_cases i <;> fin_cases j <;> first | contradiction |
    norm_num [MvPolynomial.coeff_monomial, expSquare, expPair, expVar, Finsupp.ext_iff,
      forall_fin3, Finsupp.single_apply, Fin.ext_iff]

private theorem symmetricMixed_totalDegree_le (a b ℓ : ℂ) :
    (symmetricMixedPolynomial a b ℓ).totalDegree ≤ 2 := by
  rw [explicit_symmetricMixed]
  repeat' apply (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  all_goals
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    norm_num [expVar, expPair, expSquare, Finsupp.sum_add_index, Finsupp.sum_single_index]

theorem exists_symmetricMixedPolynomial (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (hz : p.coeff 0 = 0)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), MvPolynomial.rename σ p = p) :
    ∃ a b ℓ : ℂ, p = symmetricMixedPolynomial a b ℓ := by
  classical
  let a := p.coeff (expSquare 0)
  let b := p.coeff (expPair 0 1) / 2
  let ℓ := p.coeff (expVar 0)
  refine ⟨a, b, ℓ, ?_⟩
  apply MvPolynomial.ext
  intro m
  by_cases hs : m ∈ p.support ∨ m ∈ (symmetricMixedPolynomial a b ℓ).support
  swap
  · push_neg at hs
    rw [MvPolynomial.not_mem_support_iff.mp hs.1, MvPolynomial.not_mem_support_iff.mp hs.2]
  have hclass : m = 0 ∨ (∃ i : Fin 3, m = expVar i) ∨
      (∃ i : Fin 3, m = expSquare i) ∨ (∃ i j : Fin 3, i ≠ j ∧ m = expPair i j) := by
    rcases hs with h | h'
    · exact supported_exponents p h hp
    · exact supported_exponents _ h' (symmetricMixed_totalDegree_le a b ℓ)
  rcases hclass with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rw [hz, symmetricMixed_coeff_zero]
  · exact (coeff_symm_var p hperm i).trans (symmetricMixed_coeff_var a b ℓ i).symm
  · exact (coeff_symm_square p hperm i).trans (symmetricMixed_coeff_square a b ℓ i).symm
  · rw [coeff_symm_pair p hperm i j hij, symmetricMixed_coeff_pair a b ℓ i j hij]
    dsimp [b]
    ring

theorem symmetricMixed_rename (a b ℓ : ℂ) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.rename σ (symmetricMixedPolynomial a b ℓ) =
      symmetricMixedPolynomial a b ℓ := by
  have hl : (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : Polynomial 3) =
      ∑ i : Fin 3, MvPolynomial.X i := (Fin.sum_univ_three _).symm
  simp only [symmetricMixedPolynomial, hl, map_add, map_mul, map_sum,
    MvPolynomial.rename_C, MvPolynomial.rename_X]
  congr 1
  · rw [map_quadraticPolynomial]
    simp only [MvPolynomial.rename_X, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    let F (i j : Fin 3) : Polynomial 3 :=
      MvPolynomial.C (symmetricCoefficients a b i j) * (MvPolynomial.X i * MvPolynomial.X j)
    have heq (i j : Fin 3) :
        symmetricCoefficients a b i j = symmetricCoefficients a b (σ i) (σ j) := by
      simp [symmetricCoefficients]
    calc
      _ = ∑ i : Fin 3, ∑ j : Fin 3, F (σ i) (σ j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp only [F]
        rw [heq i j]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, F (σ i) j :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (F (σ i))
      _ = ∑ i : Fin 3, ∑ j : Fin 3, F i j :=
        Equiv.sum_comp σ (fun i : Fin 3 => ∑ j : Fin 3, F i j)
      _ = _ := rfl
  · rw [Equiv.sum_comp σ (fun i : Fin 3 => (MvPolynomial.X i : Polynomial 3))]

theorem permutationSymmetric_schurAgler_upper (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (hz : p.coeff 0 = 0)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), MvPolynomial.rename σ p = p) :
    schurAglerNorm p ≤ ENNReal.ofReal gamma * polydiskNorm p := by
  obtain ⟨a, b, ℓ, rfl⟩ := exists_symmetricMixedPolynomial p hp hz hperm
  exact symmetricMixed_schurAgler_upper a b ℓ

/-- The class of §4.2 has exactly the sharp constant γ, attained by q*. -/
theorem permutationSymmetric_sharp_constant :
    sSup {r | ∃ p : Polynomial 3, p ≠ 0 ∧ p.totalDegree ≤ 2 ∧ p.coeff 0 = 0 ∧
      (∀ σ : Equiv.Perm (Fin 3), MvPolynomial.rename σ p = p) ∧
      r = schurAglerNorm p / polydiskNorm p} = ENNReal.ofReal gamma := by
  apply le_antisymm
  · apply sSup_le
    rintro r ⟨p, hp0, hp, hz, hperm, rfl⟩
    have hsc : polydiskNorm p ≠ ⊤ := by
      rw [polydiskNorm_eq_torusNorm]
      exact (torusNorm_lt_top _).ne
    exact (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl hsc)).2
      (permutationSymmetric_schurAgler_upper p hp hz hperm)
  · have he : equilateralPolynomial = symmetricMixedPolynomial (alpha : ℂ) (-1) 0 := by
      simp [equilateralPolynomial, symmetricMixedPolynomial]
    have hp0 : equilateralPolynomial ≠ 0 := by
      intro h
      have heq := equilateralPolynomial_polydiskNorm
      rw [h] at heq
      have hz : polydiskNorm (0 : Polynomial 3) = 0 := by simp [polydiskNorm]
      rw [hz] at heq
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr
        (div_pos (by linarith [alpha_bounds.1]) gamma_pos))) heq.symm
    rw [← equilateralPolynomial_polydiskRatio]
    apply le_sSup
    refine ⟨equilateralPolynomial, hp0, ?_, ?_, ?_, rfl⟩
    · rw [he]
      exact symmetricMixed_totalDegree_le _ _ _
    · rw [he]
      exact symmetricMixed_coeff_zero _ _ _
    · rw [he]
      intro σ
      exact symmetricMixed_rename _ _ _ σ

end Tridisk

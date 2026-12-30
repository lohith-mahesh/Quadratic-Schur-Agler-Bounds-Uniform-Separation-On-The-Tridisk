import Tridisk.FiniteMoments.TaylorBlocks
import Mathlib.Analysis.NormedSpace.Multilinear.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin

/-! # Homogeneous polynomials as norm-controlled analytic terms

A monomial uses a product of coordinate projections, with each one repeated
according to its exponent. This gives a multilinear representative whose
norm is at most the absolute value of the coefficient.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace Tridisk.UniformQuotient

open FiniteMoments

variable {d n : ℕ}

private def exponentOrder (a : Fin d →₀ ℕ) (ha : a.degree = n) :
    (Σ i : Fin d, Fin (a i)) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact (Finsupp.sum_fintype a (fun _ v ↦ v) (fun _ ↦ rfl)).symm.trans ha)

private def coordinateProjection (i : Fin d) : Coordinates d →L[ℂ] ℂ :=
  ContinuousLinearMap.proj i

private theorem coordinateProjection_norm (i : Fin d) : ‖coordinateProjection i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z ↦ by
    simpa only [one_mul] using norm_le_pi_norm z i)

private def monomialMultilinear (a : Fin d →₀ ℕ) (ha : a.degree = n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ Coordinates d) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun j ↦ coordinateProjection ((exponentOrder a ha).symm j).1)

private theorem monomialMultilinear_norm (a : Fin d →₀ ℕ) (ha : a.degree = n) :
    ‖monomialMultilinear a ha‖ ≤ 1 := by
  unfold monomialMultilinear
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul]
  exact Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ coordinateProjection_norm _)

private theorem monomialMultilinear_diag (a : Fin d →₀ ℕ) (ha : a.degree = n) (z : Coordinates d) :
    monomialMultilinear a ha (fun _ ↦ z) = ∏ i : Fin d, (z i) ^ a i := by
  change (∏ j : Fin n, z ((exponentOrder a ha).symm j).1) = _
  calc
    _ = ∏ j : Σ i : Fin d, Fin (a i), z j.1 :=
      Fintype.prod_equiv (exponentOrder a ha).symm _ _ (fun _ ↦ rfl)
    _ = _ := by
      rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
      simp [Finset.prod_const]

private theorem degree_eq_of_support {p : Polynomial d} (hp : p.IsHomogeneous n)
    (a : p.support) : a.1.degree = n :=
  not_ne_iff.mp (fun hne ↦ (MvPolynomial.mem_support_iff.mp a.2) (hp.coeff_eq_zero hne))

/-- A multilinear representative with controlled norm, obtained by choosing one ordering
of the factors of each monomial in a homogeneous polynomial. -/
def normControlledBlock (p : Polynomial d) (hp : p.IsHomogeneous n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ Coordinates d) ℂ :=
  ∑ a : p.support, p.coeff a.1 • monomialMultilinear a.1 (degree_eq_of_support hp a)

theorem normControlledBlock_diag (p : Polynomial d) (hp : p.IsHomogeneous n) (z : Coordinates d) :
    normControlledBlock p hp (fun _ ↦ z) = MvPolynomial.eval z p := by
  rw [MvPolynomial.eval_eq']
  simp only [normControlledBlock, ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply,
    monomialMultilinear_diag, smul_eq_mul]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach p.support (fun a ↦ p.coeff a * ∏ i, z i ^ a i)

theorem normControlledBlock_norm (p : Polynomial d) (hp : p.IsHomogeneous n) :
    ‖normControlledBlock p hp‖ ≤ ∑ a ∈ p.support, ‖p.coeff a‖ := by
  unfold normControlledBlock
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.univ_eq_attach, ← Finset.sum_attach p.support (fun a ↦ ‖p.coeff a‖)]
  apply Finset.sum_le_sum
  intro a _
  exact (norm_smul_le (p.coeff a.val) (monomialMultilinear a.val (degree_eq_of_support hp a))).trans
    (mul_le_of_le_one_right (norm_nonneg _) (monomialMultilinear_norm _ _))

private theorem homogeneous_card_bound {p : Polynomial d} (hp : p.IsHomogeneous n) :
    p.support.card ≤ (n + 1) ^ d := by
  classical
  let embedding (a : p.support) (j : Fin d) : Fin (n + 1) :=
    ⟨a.val j, Nat.lt_succ_of_le (by
      have he : (∑ i : Fin d, a.val i) = n := by
        exact (Finsupp.sum_fintype a.val (fun _ v ↦ v) (fun _ ↦ rfl)).symm.trans
          (degree_eq_of_support hp a)
      rw [← he]
      exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a.val i)) (Finset.mem_univ j))⟩
  have he : Function.Injective embedding := by
    intro a b h
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    exact congrArg Fin.val (congrFun h j)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective embedding he

theorem normControlledBlock_coeff_bound (p : Polynomial d) (hp : p.IsHomogeneous n)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ a, ‖p.coeff a‖ ≤ C) :
    ‖normControlledBlock p hp‖ ≤ (n + 1 : ℝ) ^ d * C := by
  refine (normControlledBlock_norm p hp).trans ?_
  calc
    _ ≤ ∑ _a ∈ p.support, C := Finset.sum_le_sum (fun a _ ↦ hc a)
    _ = (p.support.card : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast homogeneous_card_bound hp) hC

end Tridisk.UniformQuotient


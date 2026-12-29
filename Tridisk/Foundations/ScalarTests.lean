import Tridisk.Foundations.Norms
import Mathlib.Algebra.BigOperators.Fin

/-! Scalar points act as one-dimensional commuting contraction tuples. -/

namespace Tridisk

noncomputable def scalarOperator : ℂ →+* Operator ℂ := algebraMap ℂ (Operator ℂ)

theorem scalarOperator_norm (c : ℂ) : ‖scalarOperator c‖ = ‖c‖ := by
  rw [scalarOperator, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]

noncomputable def scalarTuple {d : ℕ} (z : ClosedPolydisk d) :
    ContractionTuple d ℂ where
  operator i := scalarOperator (z.val i)
  contractive i := by rw [scalarOperator_norm]; exact z.property i
  commutes i j := by
    change scalarOperator (z.val i) * scalarOperator (z.val j) =
      scalarOperator (z.val j) * scalarOperator (z.val i)
    rw [← map_mul, ← map_mul, mul_comm]

theorem scalarTuple_strict {d : ℕ} (z : ClosedPolydisk d)
    (hz : ∀ i, ‖z.val i‖ < 1) (i : Fin d) : ‖(scalarTuple z).operator i‖ < 1 := by
  change ‖scalarOperator (z.val i)‖ < 1
  simpa only [scalarOperator_norm] using hz i

theorem evaluate_scalarTuple {d : ℕ} (p : Polynomial d) (z : ClosedPolydisk d) :
    evaluate p (scalarTuple z) = scalarOperator (MvPolynomial.eval z.val p) := by
  classical
  change p.sum _ = scalarOperator (p.eval₂ (RingHom.id ℂ) z.val)
  rw [MvPolynomial.eval₂_eq', map_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [RingHom.id_apply, map_mul]
  rw [← List.prod_ofFn]
  rw [map_list_prod]
  simp only [List.map_ofFn, Function.comp_apply, map_pow, scalarTuple]
  rw [show scalarOperator (p.coeff m) = p.coeff m • (1 : Operator ℂ) from
    Algebra.algebraMap_eq_smul_one _, smul_mul_assoc, one_mul]
  change p.coeff m • (List.ofFn fun i => scalarOperator (z.val i) ^ m i).prod =
    p.coeff m • (List.ofFn fun i => scalarOperator (z.val i ^ m i)).prod
  simp only [map_pow]

open scoped ENNReal in
theorem polydiskNorm_le_schurAglerNorm {d : ℕ} (p : Polynomial d) :
    polydiskNorm p ≤ schurAglerNorm p := by
  refine iSup_le fun z => ?_
  simpa [evaluate_scalarTuple, scalarOperator_norm] using
    evaluation_le_schurAglerNorm p (scalarTuple z)

end Tridisk

import Tridisk.ContactGeometry.ExtremeContactJet
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

namespace Tridisk.ContactGeometry

open MvPolynomial Complex
open scoped ComplexConjugate

private noncomputable def affinePoly (a : Fin 4 → ℂ) : Polynomial 3 :=
  C (a 0) + ∑ j : Fin 3, C (a j.succ) * X j

private theorem affinePoly_degree (a : Fin 4 → ℂ) : (affinePoly a).totalDegree ≤ 1 := by
  unfold affinePoly
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

private noncomputable def affineContactEval {p : Polynomial 3} :
    (Fin 4 → ℂ) →ₗ[ℂ] (TorusContact p → ℂ) where
  toFun a z := a 0 + ∑ j : Fin 3, a j.succ * z.val.val j
  map_add' a b := by
    ext z
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    abel
  map_smul' t a := by
    ext z
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,Finset.mul_sum,mul_assoc]

private theorem affineContactEval_apply {p : Polynomial 3} (a : Fin 4 → ℂ) (z : TorusContact p) :
    affineContactEval a z = eval z.val.val (affinePoly a) := by
  simp [affineContactEval,affinePoly]

private theorem affinePoly_eq_zero {a : Fin 4 → ℂ} (h : affinePoly a = 0) : a = 0 := by
  have ha₀ : a 0 = 0 := by
    simpa [affinePoly] using congrArg (fun p : Polynomial 3 => eval (fun _ => 0) p) h
  ext j
  refine Fin.cases ha₀ (fun i => ?_) j
  have hi := congrArg (fun p : Polynomial 3 => eval (fun j => if j = i then 1 else 0) p) h
  simpa [affinePoly,ha₀,mul_ite] using hi

/-- At exactly four contacts, injectivity of the full five-jet map makes
affine interpolation nonsingular: the square of a nonzero affine
polynomial vanishing at those contacts would have all five jets zero. -/
theorem exists_affine_interpolant_at_four_contacts
    {p : Polynomial 3} [Fintype (TorusContact p)]
    (hFour : Fintype.card (TorusContact p) = 4) (hJet : Function.Injective (contactFiveJet p))
    (b : TorusContact p → ℂ) :
    ∃ k : Polynomial 3, k.totalDegree ≤ 1 ∧ ∀ z : TorusContact p, eval z.val.val k = b z := by
  classical
  have hDim : Module.finrank ℂ (Fin 4 → ℂ) = Module.finrank ℂ (TorusContact p → ℂ) := by
    simp [Module.finrank_pi_fintype,hFour]
  have hInj : Function.Injective (affineContactEval (p := p)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    let f := affinePoly a
    have hf : ∀ z : TorusContact p, eval z.val.val f = 0 := by
      intro z
      rw [← affineContactEval_apply]
      exact congrFun ha z
    have hdeg : (f^2).totalDegree ≤ 2 := by
      rw [pow_two]
      exact (totalDegree_mul _ _).trans (by linarith only [affinePoly_degree a])
    obtain ⟨d,hd⟩ := quadraticCoefficientPolynomial_surj_degreeTwo _ hdeg
    have hValue (z : TorusContact p) : eval z.val.val (quadraticCoefficientPolynomial d) = 0 := by
      rw [hd,map_pow,hf z,zero_pow (by decide : 2 ≠ 0)]
    have hDeriv (z : TorusContact p) (j : Fin 3) :
        eval z.val.val (angularDerivative j (quadraticCoefficientPolynomial d)) = 0 := by
      rw [hd]
      simp [angularDerivative,pderiv_pow,hf z]
    have hzero : contactFiveJet p d = 0 := by
      funext z i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
      · change (eval z.val.val (quadraticCoefficientPolynomial d)).re = 0
        rw [hValue]
        rfl
      · change (eval z.val.val (quadraticCoefficientPolynomial d)).im = 0
        rw [hValue]
        rfl
      · change (conj (eval z.val.val p) *
            eval z.val.val (angularDerivative j (quadraticCoefficientPolynomial d))).re = 0
        rw [hDeriv,mul_zero]
        rfl
    have hd0 : d = 0 := hJet (hzero.trans (map_zero (contactFiveJet p)).symm)
    have hsq : f^2 = 0 := by rw [← hd,hd0,map_zero]
    have hf0 : f = 0 := pow_eq_zero hsq
    exact affinePoly_eq_zero hf0
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj b
  exact ⟨affinePoly a,affinePoly_degree a,fun z => (affineContactEval_apply a z).symm.trans (congrFun ha z)⟩

end Tridisk.ContactGeometry

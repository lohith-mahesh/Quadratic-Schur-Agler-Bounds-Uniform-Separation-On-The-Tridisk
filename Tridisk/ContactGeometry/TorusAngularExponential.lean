import Tridisk.ContactGeometry.AngularNormSquare
import Tridisk.Foundations.Norms
import Mathlib.Tactic.Push

/-! Finite ordinary monomial expansions in torus angular coordinates. -/

namespace Tridisk.ContactGeometry

open Complex MvPolynomial
open scoped ComplexConjugate

abbrev PhaseIndex {d : ℕ} (p : Polynomial d) := {m // m ∈ p.support}

noncomputable def angularWeight {d : ℕ} (m : Fin d →₀ ℕ)
    (v : Fin d → ℝ) : ℝ :=
  ∑ i, (m i : ℝ) * v i

noncomputable def phaseLinearMap {d : ℕ} (m : Fin d →₀ ℕ) :
    (Fin d → ℝ) →ₗ[ℝ] ℂ where
  toFun v := (angularWeight m v : ℂ) * I
  map_add' x y := by
    simp [angularWeight,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_mul]
  map_smul' t x := by
    simp only [angularWeight,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Complex.real_smul]
    have h (i : Fin d) : (m i : ℝ)*(t*x i) = t*((m i : ℝ)*x i) := by ring
    simp_rw [h,← Finset.mul_sum,Complex.ofReal_mul]
    ring

noncomputable def torusPhaseCoefficient {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ)
    (m : PhaseIndex p) : ℂ :=
  p.coeff m.val * ∏ i, z i ^ m.val i

noncomputable def torusPhasePairCoefficient {d : ℕ} (p : Polynomial d)
    (z : Fin d → ℂ) (ij : PhaseIndex p × PhaseIndex p) : ℂ :=
  torusPhaseCoefficient p z ij.1 * conj (torusPhaseCoefficient p z ij.2)

noncomputable def torusPhasePairFrequency {d : ℕ} (p : Polynomial d)
    (ij : PhaseIndex p × PhaseIndex p) : (Fin d → ℝ) →ₗ[ℝ] ℂ :=
  phaseLinearMap ij.1.val - phaseLinearMap ij.2.val


/-- A polynomial along a torus angle chart is the finite exponential sum
indexed by its ordinary monomial support. -/
theorem torusPolynomial_eval_exponential {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ)
    (v : Fin d → ℝ) :
    (∑ m : PhaseIndex p, torusPhaseCoefficient p z m * exp (phaseLinearMap m.val v)) =
      eval (fun i => z i * exp ((v i : ℂ)*I)) p := by
  classical
  calc
    _ = ∑ m : PhaseIndex p, p.coeff m.val *
        ∏ i, (z i * exp ((v i : ℂ)*I)) ^ m.val i := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [phaseLinearMap,LinearMap.coe_mk,AddHom.coe_mk,torusPhaseCoefficient,mul_one,mul_pow,Finset.prod_mul_distrib,
        ← mul_assoc]
      congr 1
      simp_rw [← Complex.exp_nat_mul]
      rw [← Complex.exp_sum]
      congr 1
      simp only [angularWeight]
      push_cast
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [eval_eq', Finset.univ_eq_attach]
      exact Finset.sum_attach p.support (fun m => p.coeff m *
        ∏ i, (z i * exp ((v i : ℂ)*I)) ^ m i)

theorem torusAngularProfile_eq_exponential {d : ℕ} (p : Polynomial d) (z : Fin d → ℂ)
    (v : Fin d → ℝ) :
    (∑ ij, (torusPhasePairCoefficient p z ij * exp (torusPhasePairFrequency p ij v)).re) =
      ‖eval (fun i => z i * exp ((v i : ℂ)*I)) p‖^2 := by
  classical
  let c := torusPhaseCoefficient p z
  let w (m : PhaseIndex p) := angularWeight m.val v
  have hexp : (∑ ij, (torusPhasePairCoefficient p z ij * exp (torusPhasePairFrequency p ij v)).re) =
      angularNormSquareJet c w 0 1 := by
    simp only [angularNormSquareJet,harmonicDerivative,
      torusPhasePairFrequency,torusPhasePairCoefficient,LinearMap.sub_apply,
      phaseLinearMap,LinearMap.coe_mk,AddHom.coe_mk,c,w,pow_zero,one_mul,Complex.ofReal_one,mul_one]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have hArg : (angularWeight ij.1.val v : ℂ)*I - (angularWeight ij.2.val v : ℂ)*I =
        ((angularWeight ij.1.val v-angularWeight ij.2.val v : ℝ):ℂ)*I := by push_cast; ring
    rw [hArg]
  rw [hexp,angularNormSquareJet_zero]
  rw [← torusPolynomial_eval_exponential p z v]
  simp [c,w,phaseLinearMap]

end Tridisk.ContactGeometry

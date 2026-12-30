import Tridisk.ContactGeometry.QuadraticDegreeComponents
import Tridisk.Homogeneous.TorusPolynomialIdentity
import Tridisk.Foundations.CoordinateChanges
import Tridisk.ContactGeometry.LocalScaleGauge

/-! Algebraic substitution and rescaling on the ordinary coefficients. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset

noncomputable def polynomialOfData (c : ℂ) (l : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Polynomial 3 := C c + linearComponent l + quadraticPolynomial A

noncomputable def phaseMatrix (u : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := fun i j => u i * u j * A i j

theorem phaseMatrix_symm (u : Fin 3 → ℂ) {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsSymm) :
    (phaseMatrix u A).IsSymm := by
  funext i j
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) hA
  change A j i = A i j at h
  simp [phaseMatrix, Matrix.transpose_apply, h, mul_comm (u j) (u i)]

theorem scale_polynomialOfData (t c : ℂ) (l u : Fin 3 → ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) :
    t • coordinateScale u (polynomialOfData c l A) =
      polynomialOfData (t*c) (fun i => t*u i*l i) (fun i j => t*phaseMatrix u A i j) := by
  apply polynomial_eq_of_torus_eval_eq
  intro z
  have h (p : Polynomial 3) : eval z.val (t • p) = t * eval z.val p := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, eval_C]
  rw [h,eval_coordinateScale]
  simp only [polynomialOfData, map_add, eval_C, eval_linearComponent, eval_quadraticPolynomial,
    phaseMatrix, mul_add, mul_sum]
  congr 1
  · congr 1
    exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem quadraticPolynomial_scale (t : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    quadraticPolynomial (fun i j => t*A i j) = t • quadraticPolynomial A := by
  apply polynomial_eq_of_torus_eval_eq
  intro z
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,eval_C]
  simp only [eval_quadraticPolynomial,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem continuousAt_finiteSum {X I K : Type*} [TopologicalSpace X]
    [AddCommMonoid K] [TopologicalSpace K] [ContinuousAdd K] (s : Finset I)
    (f : I → X → K) (x : X) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun w => ∑ i ∈ s, f i w) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (continuousAt_const (y := (0 : K)))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem continuousAt_quadraticSupporting {X : Type*} [TopologicalSpace X]
    (A : X → Matrix (Fin 3) (Fin 3) ℂ) (x : X)
    (hA : ∀ i j, ContinuousAt (fun w => A w i j) x) :
    ContinuousAt (fun w => (supportingFunctional (quadraticPolynomial (A w))).re) x := by
  refine Complex.continuous_re.continuousAt.comp (f := fun w =>
    supportingFunctional (quadraticPolynomial (A w))) ?_
  simp only [supportingFunctional, eval_quadraticPolynomial]
  apply ContinuousAt.div_const
  apply continuousAt_finiteSum _ _ _ fun i _ => ?_
  apply continuousAt_finiteSum _ _ _ fun e _ => ?_
  apply ContinuousAt.mul continuousAt_const
  apply continuousAt_finiteSum _ _ _ fun j _ => ?_
  apply continuousAt_finiteSum _ _ _ fun k _ => ?_
  exact (hA j k).mul continuousAt_const

end Tridisk.ContactGeometry

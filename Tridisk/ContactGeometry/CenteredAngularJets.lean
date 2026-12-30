import Tridisk.ContactGeometry.AngularNormSquare
import Tridisk.ContactGeometry.TridiskQuadraticCoefficients

/-! Explicit quadratic and cubic directional jets in the centered
tridisk chart. The curvature form equals minus one fourth of the
angular second derivative. -/

namespace Tridisk.ContactGeometry

open Complex MvPolynomial
open scoped ComplexConjugate

noncomputable def tridiskAngularFrequency (v : Fin 3 → ℝ) (k : Fin 10) : ℝ :=
  ∑ j, (tridiskQuadraticExponent k j : ℝ) * v j

noncomputable def contactAngularJet
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  angularNormSquareJet (ordinaryCenteredCoefficients b A) (tridiskAngularFrequency v) m t

theorem contactAngularJet_zero
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℝ) (t : ℝ) :
    contactAngularJet b A v 0 t =
      ‖eval (fun j => exp (((t*v j : ℝ) : ℂ)*I)) (centeredQuadratic b A)‖^2 := by
  rw [contactAngularJet, angularNormSquareJet_zero, eval_centeredQuadratic_ordinary]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp_rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_sum]
  congr 1
  unfold tridiskAngularFrequency
  push_cast
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem hasDerivAt_contactAngularJet
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (contactAngularJet b A v m) (contactAngularJet b A v (m+1) t) t :=
  hasDerivAt_angularNormSquareJet _ _ _ _

private theorem contactComplexMoment_zero
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℝ) :
    complexAngularMoment (ordinaryCenteredCoefficients b A) (tridiskAngularFrequency v) 0 = 1 := by
  simp [complexAngularMoment, ordinaryCenteredCoefficients, Fin.sum_univ_succ]
  ring

private theorem contactComplexMoment_one
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℝ) :
    complexAngularMoment (ordinaryCenteredCoefficients b A) (tridiskAngularFrequency v) 1 =
      I * ∑ i, b i * (v i : ℂ) := by
  simp [complexAngularMoment, tridiskAngularFrequency, ordinaryCenteredCoefficients,
    tridiskQuadraticExponent, Fin.sum_univ_succ]
  ring

private theorem contactComplexMoment_two
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℝ) :
    complexAngularMoment (ordinaryCenteredCoefficients b A) (tridiskAngularFrequency v) 2 =
      -(∑ i, b i * (v i : ℂ)^2) - 2 * ∑ i, ∑ j, A i j * (v i : ℂ) * (v j : ℂ) := by
  simp [complexAngularMoment, tridiskAngularFrequency, ordinaryCenteredCoefficients,
    tridiskQuadraticExponent, Fin.sum_univ_succ, mul_pow, I_sq]
  ring

private theorem contactComplexMoment_three
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℝ) :
    complexAngularMoment (ordinaryCenteredCoefficients b A) (tridiskAngularFrequency v) 3 =
      -I * ((∑ i, b i * (v i : ℂ)^3) + 3 * ∑ i, ∑ j, A i j *
        ((v i : ℂ)^2 * (v j : ℂ) + (v i : ℂ) * (v j : ℂ)^2)) := by
  simp [complexAngularMoment, tridiskAngularFrequency, ordinaryCenteredCoefficients,
    tridiskQuadraticExponent, Fin.sum_univ_succ, mul_pow, I_pow_three]
  ring

noncomputable def contactCurvatureMatrix (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℂ)
    (i j : Fin 3) : ℝ :=
  (A i j).re - (b i*b j - if i=j then b i else 0)/2

noncomputable def realQuadraticForm (K : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, K i j * v i * v j

noncomputable def contactCubicForm (b : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ)
    (v : Fin 3 → ℝ) : ℝ :=
  (∑ i, ∑ j, V i j * v i * (v j)^2) - (∑ i, b i*v i) * realQuadraticForm V v

theorem contactAngularJet_two (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℝ) :
    contactAngularJet (fun i => (b i : ℂ)) A v 2 0 =
      -4 * realQuadraticForm (contactCurvatureMatrix b A) v := by
  rw [contactAngularJet, angularNormSquareJet_two]
  rw [contactComplexMoment_zero, contactComplexMoment_one, contactComplexMoment_two]
  simp [contactCurvatureMatrix, realQuadraticForm, Fin.sum_univ_succ, add_re, sub_re,
    add_im, sub_im, mul_re, mul_im, mul_pow, conj_I, neg_re, neg_im, ← Complex.ofReal_pow]
  ring

theorem contactAngularJet_three (b : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℂ)
    (hA : ∀ i j, A i j = A j i) (v : Fin 3 → ℝ) :
    contactAngularJet (fun i => (b i : ℂ)) A v 3 0 =
      12 * contactCubicForm b (fun i j => (A i j).im) v := by
  rw [contactAngularJet, angularNormSquareJet_three]
  rw [contactComplexMoment_zero, contactComplexMoment_one, contactComplexMoment_two,
    contactComplexMoment_three]
  simp [contactCubicForm, realQuadraticForm, Fin.sum_univ_succ, add_re, sub_re,
    add_im, sub_im, mul_re, mul_im, mul_pow, conj_I, neg_re, neg_im, ← Complex.ofReal_pow,
    ← hA 0 1, ← hA 0 2, ← hA 1 2]
  ring

theorem contactAngularJet_one_at_maximum
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) (v : Fin 3 → ℝ)
    (h : ∀ z : Torus 3, ‖eval z.val (centeredQuadratic b A)‖ ≤ 1) :
    contactAngularJet b A v 1 0 = 0 := by
  have h0 : contactAngularJet b A v 0 0 = 1 := by
    rw [contactAngularJet_zero]
    simp [eval_centeredQuadratic]
  have hmax : IsLocalMax (contactAngularJet b A v 0) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    rw [h0, contactAngularJet_zero]
    let z : Torus 3 := ⟨fun j => exp (((t*v j : ℝ) : ℂ)*I),
      fun j => Complex.norm_exp_ofReal_mul_I _⟩
    exact pow_le_one₀ (norm_nonneg _) (h z)
  exact hmax.hasDerivAt_eq_zero (hasDerivAt_contactAngularJet b A v 0 0)

end Tridisk.ContactGeometry


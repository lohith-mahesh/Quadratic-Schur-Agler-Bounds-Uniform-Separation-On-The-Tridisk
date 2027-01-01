import Tridisk.MixedDegree.SymmetricRepresentation
import Tridisk.MixedDegree.HomogeneousLift

/-! The coefficient chart and mean/variance representation of a
permutation-symmetric polynomial, with a constant term. The
off-diagonal matrix coefficient is half the mixed monomial coefficient. -/

namespace Tridisk

open MvPolynomial

/-- The full symmetric degree-two family with square coefficient `a`,
mixed monomial coefficient `2*b`, linear coefficient `ℓ`, and constant `c`. -/
noncomputable def fullSymmetricPolynomial (a b ℓ c : ℂ) : Polynomial 3 :=
  C c + symmetricMixedPolynomial a b ℓ

theorem exists_fullSymmetricPolynomial (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), rename σ p = p) :
    ∃ a b ℓ c : ℂ, p = fullSymmetricPolynomial a b ℓ c := by
  let c := p.coeff 0
  have hd : (p - C c).totalDegree ≤ 2 := (totalDegree_sub_C_le p c).trans hp
  have hzero : (p - C c).coeff 0 = 0 := by simp [c]
  have hsym (σ : Equiv.Perm (Fin 3)) : rename σ (p - C c) = p - C c := by
    simp [hperm σ]
  obtain ⟨a, b, ℓ, h⟩ := exists_symmetricMixedPolynomial (p-C c) hd hzero hsym
  exact ⟨a,b,ℓ,c,by rw [fullSymmetricPolynomial, ← h]; abel⟩

theorem fullSymmetricPolynomial_rename (a b ℓ c : ℂ) (σ : Equiv.Perm (Fin 3)) :
    rename σ (fullSymmetricPolynomial a b ℓ c) = fullSymmetricPolynomial a b ℓ c := by
  simp [fullSymmetricPolynomial, symmetricMixed_rename]

theorem fullSymmetricPolynomial_totalDegree_le (a b ℓ c : ℂ) :
    (fullSymmetricPolynomial a b ℓ c).totalDegree ≤ 2 := by
  unfold fullSymmetricPolynomial symmetricMixedPolynomial
  apply (totalDegree_add _ _).trans
  apply max_le (by simp)
  apply (totalDegree_add _ _).trans
  apply max_le (quadraticPolynomial_totalDegree_le _)
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_add _ _).trans
  apply max_le _ (by simp)
  exact (totalDegree_add _ _).trans (by simp)

/-- Scalar coordinates for the mean and the quadratic deviation. -/
noncomputable def fullSymmetricMean (z : Fin 3 → ℂ) : ℂ := (z 0 + z 1 + z 2)/3

noncomputable def fullSymmetricVariance (z : Fin 3 → ℂ) : ℂ :=
  (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)/3 - fullSymmetricMean z ^ 2

theorem eval_fullSymmetricPolynomial (a b ℓ c : ℂ) (z : Fin 3 → ℂ) :
    eval z (fullSymmetricPolynomial a b ℓ c) =
      c + (3*ℓ)*fullSymmetricMean z + (3*(a+2*b))*fullSymmetricMean z ^ 2 +
      (3*(a-b))*fullSymmetricVariance z := by
  simp only [fullSymmetricPolynomial, map_add, eval_C, eval_symmetricMixedPolynomial]
  unfold fullSymmetricVariance fullSymmetricMean symmetricQuadratic
  ring

/-- The mean is formed from the three original coordinates of the lift. -/
noncomputable def fullSymmetricLiftMean : Polynomial 4 :=
  C (1/3 : ℂ) * (X 1 + X 2 + X 3)

/-- The variance uses the same original coordinates. -/
noncomputable def fullSymmetricLiftVariance : Polynomial 4 :=
  C (1/3 : ℂ) * (X 1^2 + X 2^2 + X 3^2) - fullSymmetricLiftMean^2

theorem homogeneousLift_fullSymmetricPolynomial (a b ℓ c : ℂ) :
    homogeneousLift (fullSymmetricPolynomial a b ℓ c) =
      C c * X 0^2 + C (3*ℓ) * X 0 * fullSymmetricLiftMean +
      C (3*(a+2*b)) * fullSymmetricLiftMean^2 +
      C (3*(a-b)) * fullSymmetricLiftVariance := by
  apply polynomial_eq_of_torus_eval_eq
  intro z
  have h0 : z.val 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [z.property]; exact one_ne_zero)
  rw [eval_homogeneousLift _ (fullSymmetricPolynomial_totalDegree_le _ _ _ _) _ h0,
    eval_fullSymmetricPolynomial]
  simp only [fullSymmetricLiftMean, fullSymmetricLiftVariance, fullSymmetricMean,
    fullSymmetricVariance, map_add, map_mul, map_pow, map_sub, eval_C, eval_X]
  change z.val 0^2 * _ = _
  simp only [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
    show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  field_simp [h0]
  ring

end Tridisk

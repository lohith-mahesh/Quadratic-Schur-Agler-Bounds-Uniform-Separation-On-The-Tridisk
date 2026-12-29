import Tridisk.FiniteMoments.SineCorners
import Tridisk.Foundations.CoordinateChanges
import Tridisk.FiniteMoments.FejerApproximation

/-! # The quadratic sine corner

A convex average of evaluation on a tuple and its negation attenuates exactly
the odd degree. Applying the sine overlaps then gives the same weight on all
three degrees.
-/

namespace Tridisk.FiniteMoments

open scoped InnerProductSpace ENNReal

variable {d N : ℕ} {H : Fin N → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)]

def monomialWord (m : Fin d →₀ ℕ) : List (Fin d) :=
  (List.ofFn fun i => List.replicate (m i) i).flatten

theorem wordExponent_monomialWord (m : Fin d →₀ ℕ) :
    wordExponent (monomialWord m) = m := by
  funext j
  simp only [wordExponent, monomialWord, List.map_flatten, List.sum_flatten,
    List.map_ofFn, Function.comp_def, List.map_replicate, List.sum_replicate,
    List.sum_ofFn, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, coordinate]
  simp [coordinate, mul_ite, eq_comm]

theorem length_monomialWord (m : Fin d →₀ ℕ) :
    (monomialWord m).length = degree (m : Exponent d) := by
  rw [← wordExponent_monomialWord m, degree_wordExponent]

theorem prod_monomialWord {M : Type*} [Monoid M] (a : Fin d → M)
    (m : Fin d →₀ ℕ) :
    ((monomialWord m).map a).prod = (List.ofFn fun i => a i ^ m i).prod := by
  simp [monomialWord, List.map_flatten, List.prod_flatten, List.map_ofFn, Function.comp_def]

theorem monomialWord_length_le_totalDegree {p : Polynomial d} {m : Fin d →₀ ℕ}
    (hm : m ∈ p.support) : (monomialWord m).length ≤ p.totalDegree := by
  rw [length_monomialWord, degree, ← Finsupp.sum_fintype m (fun _ n => n) (by simp)]
  exact MvPolynomial.le_totalDegree hm

section Negating

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def negateTuple (T : ContractionTuple d E) : ContractionTuple d E where
  operator i := -T.operator i
  contractive i := by simpa using T.contractive i
  commutes i j := by simpa using T.commutes i j

theorem negateTuple_word (T : ContractionTuple d E) (w : List (Fin d)) :
    (w.map (negateTuple T).operator).prod =
      ((-1 : ℂ) ^ w.length) • (w.map T.operator).prod := by
  induction w with
  | nil => simp
  | cons v w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
    change -T.operator v * _ = _
    rw [show -T.operator v = (-1 : ℂ) • T.operator v by simp, smul_mul_smul_comm, pow_succ']
 
theorem negateTuple_nilpotent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : ContractionTuple d E) {n : ℕ}
    (hT : JointlyNilpotent T n) : JointlyNilpotent (negateTuple T) n := by
  intro w hw
  rw [negateTuple_word, hT w hw, smul_zero]

end Negating

private theorem parity_weight (c : ℝ) {k : ℕ} (hk : k ≤ 2) :
    (((1 + (c : ℂ))/2) + ((1 - (c : ℂ))/2) * (-1 : ℂ)^k) *
      (if k = 1 then 1 else (c : ℂ)) = c := by
  interval_cases k <;> norm_num <;> ring

namespace PartialGradeShifts

noncomputable def averagedEvaluation (S : PartialGradeShifts d H) (p : Polynomial d) :
    Operator S.Space :=
  let c := Real.cos (Real.pi / N)
  ((1 + (c : ℂ))/2) • evaluate p S.tuple +
    ((1 - (c : ℂ))/2) • evaluate p (negateTuple S.tuple)

theorem averagedEvaluation_corner (S : PartialGradeShifts d H) (p : Polynomial d)
    (hp : p.totalDegree ≤ 2) (x y : S.Space) (v : (Fin d →₀ ℕ) → ℂ)
    (hv : ∀ m ∈ p.support, ∀ i : Fin N, i.val + 1 < N →
      i.val + (monomialWord m).length < N →
      ⟪y i, ((monomialWord m).map S.lift).prod x i⟫_ℂ = v m) :
    ⟪S.sineCopy 1 y, S.averagedEvaluation p (S.sineCopy 0 x)⟫_ℂ =
      (Real.cos (Real.pi / N) * sineMass N : ℝ) *
        (p.sum fun m a => a * v m) := by
  classical
  simp only [averagedEvaluation, evaluate, MvPolynomial.sum_def, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right, ContinuousLinearMap.sum_apply,
    inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := (monomialWord_length_le_totalDegree hm).trans hp
  simp only [← prod_monomialWord, negateTuple_word, tuple, ContinuousLinearMap.smul_apply,
    inner_smul_right]
  rw [S.sineWordCorner (monomialWord m) hw x y (v m) (hv m hm)]
  simp only [Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one]
  linear_combination
    (MvPolynomial.coeff m p * (sineMass N : ℂ) * v m) *
      parity_weight (Real.cos (Real.pi / N)) hw

theorem averagedEvaluation_norm_le (S : PartialGradeShifts d H) {Npos : 3 ≤ N}
    (p : Polynomial d) :
    ENNReal.ofReal ‖S.averagedEvaluation p‖ ≤ finiteCoefficientTest (N - 1) p := by
  let c := Real.cos (Real.pi / N)
  have hc : 0 ≤ c := (cosineGrade_pos Npos).le
  have hc' : c ≤ 1 := Real.cos_le_one _
  have hA : 0 ≤ (1 + c)/2 := by linarith
  have hB : 0 ≤ (1 - c)/2 := by linarith
  let T := S.tuple
  let T' := negateTuple T
  have hn := S.tuple_jointlyNilpotent (by omega)
  have h1 := nilpotent_norm_le_finiteCoefficientTest (N - 1) p T hn
  have h2 := nilpotent_norm_le_finiteCoefficientTest (N - 1) p T' (negateTuple_nilpotent T hn)
  let B := finiteCoefficientTest (N - 1) p
  by_cases hBtop : B = ⊤
  · rw [show finiteCoefficientTest (N - 1) p = ⊤ from hBtop]
    exact le_top
  · change ENNReal.ofReal ‖S.averagedEvaluation p‖ ≤ B
    rw [ENNReal.ofReal_le_iff_le_toReal hBtop]
    have ha1 := (ENNReal.ofReal_le_iff_le_toReal hBtop).mp h1
    have ha2 := (ENNReal.ofReal_le_iff_le_toReal hBtop).mp h2
    change ‖((1 + (c : ℂ))/2) • evaluate p T + ((1 - (c : ℂ))/2) • evaluate p T'‖ ≤ B.toReal
    refine (norm_add_le ..).trans ?_
    refine (add_le_add (norm_smul_le ((1 + (c : ℂ))/2) (evaluate p T))
      (norm_smul_le ((1 - (c : ℂ))/2) (evaluate p T'))).trans ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_div,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hA, Real.norm_of_nonneg hB]
    linarith [mul_le_mul_of_nonneg_left ha1 hA, mul_le_mul_of_nonneg_left ha2 hB]

end PartialGradeShifts
end Tridisk.FiniteMoments

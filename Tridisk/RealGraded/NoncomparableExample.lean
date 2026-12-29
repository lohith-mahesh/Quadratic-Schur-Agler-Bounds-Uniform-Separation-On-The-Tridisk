import Tridisk.Foundations.ExtremeGramRank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# A limitation of comparable Gram decompositions

The two linear Grams of an asymmetric three-grade triple can both have
unit diagonals without admitting a convex decomposition into comparable
subunit pairs. This is not a counterexample to the unrestricted norm bound.
-/

namespace Tridisk.RealGraded

open Matrix
open scoped Matrix

/-- The two linear Grams of the incoming and outgoing column families. -/
abbrev LinearGramPair (n : ℕ) := Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ

def ComparableSubunitPairs (n : ℕ) : Set (LinearGramPair n) :=
  {G | G.1.PosSemidef ∧ G.2.PosSemidef ∧ (∀ i, G.1 i i ≤ 1 ∧ G.2 i i ≤ 1) ∧
    ((G.1 - G.2).PosSemidef ∨ (G.2 - G.1).PosSemidef)}

private theorem psd_eq_zero_of_zero_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 0) : A = 0 := by
  ext i j
  have hh := (hA.dotProduct_mulVec_zero_iff (Pi.single j 1)).1 (by
    simpa [← Pi.single_star, Matrix.mulVec_single_one, single_one_dotProduct] using hdiag j)
  have h := congrFun hh i
  simpa [Matrix.mulVec_single_one] using h

private def SaturatedPairInvariant (n : ℕ) : Set (LinearGramPair n) :=
  {G | (∀ i, G.1 i i ≤ 1 ∧ G.2 i i ≤ 1) ∧
    ((∀ i, G.1 i i = 1 ∧ G.2 i i = 1) → G.1 = G.2)}

private theorem comparable_subunit_subset_invariant (n : ℕ) :
    ComparableSubunitPairs n ⊆ SaturatedPairInvariant n := by
  intro G h
  refine ⟨h.2.2.1, fun hdiag => ?_⟩
  rcases h.2.2.2 with h | h
  · exact sub_eq_zero.mp (psd_eq_zero_of_zero_diag h fun i => by
      simp [(hdiag i).1, (hdiag i).2])
  · exact (sub_eq_zero.mp (psd_eq_zero_of_zero_diag h fun i => by
      simp [(hdiag i).1, (hdiag i).2])).symm

private theorem saturatedPairInvariant_convex (n : ℕ) : Convex ℝ (SaturatedPairInvariant n) := by
  intro P hP Q hQ a b ha hb hab
  change (∀ i, P.1 i i ≤ 1 ∧ P.2 i i ≤ 1) ∧ _ at hP
  change (∀ i, Q.1 i i ≤ 1 ∧ Q.2 i i ≤ 1) ∧ _ at hQ
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hb1 : b = 1 := by linarith
    simpa [← ha0, hb1] using hQ
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · have ha1 : a = 1 := by linarith
    simpa [← hb0, ha1] using hP
  change (∀ i, a * P.1 i i + b * Q.1 i i ≤ 1 ∧ a * P.2 i i + b * Q.2 i i ≤ 1) ∧
    ((∀ i, a * P.1 i i + b * Q.1 i i = 1 ∧ a * P.2 i i + b * Q.2 i i = 1) →
      a • P.1 + b • Q.1 = a • P.2 + b • Q.2)
  have bound {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) : a*x + b*y ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb, hab]
  refine ⟨fun i => ⟨bound (hP.1 i).1 (hQ.1 i).1, bound (hP.1 i).2 (hQ.1 i).2⟩, fun hmix => ?_⟩
  have sat {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (hxy : a*x + b*y = 1) :
      x = 1 ∧ y = 1 := by
    have h₁ := mul_nonneg ha (sub_nonneg.mpr hx)
    have h₂ := mul_nonneg hb (sub_nonneg.mpr hy)
    have hv : a * (1 - x) + b * (1 - y) = 0 := by nlinarith only [hab, hxy]
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp (show a * (1-x) = 0 by linarith)).resolve_left
      ha0.ne')).symm, (sub_eq_zero.mp ((mul_eq_zero.mp (show b * (1-y) = 0 by linarith)).resolve_left
      hb0.ne')).symm⟩
  rw [hP.2 (fun i => ⟨(sat (hP.1 i).1 (hQ.1 i).1 (hmix i).1).1,
    (sat (hP.1 i).2 (hQ.1 i).2 (hmix i).2).1⟩),
    hQ.2 (fun i => ⟨(sat (hP.1 i).1 (hQ.1 i).1 (hmix i).1).2,
      (sat (hP.1 i).2 (hQ.1 i).2 (hmix i).2).2⟩)]

theorem equal_of_saturated_mem_convexHull_comparable {n : ℕ} {G : LinearGramPair n}
    (hG : G ∈ convexHull ℝ (ComparableSubunitPairs n))
    (hdiag : ∀ i, G.1 i i = 1 ∧ G.2 i i = 1) : G.1 = G.2 :=
  (convexHull_min (comparable_subunit_subset_invariant n)
    (saturatedPairInvariant_convex n) hG).2 hdiag

/-- The outgoing columns of the concrete asymmetric real triple. The incoming
columns form the identity matrix. -/
noncomputable def noncomparableV : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = j then 0 else (Real.sqrt 2)⁻¹

theorem noncomparableV_matrix_formula :
    noncomparableV = (Real.sqrt 2)⁻¹ •
      (Matrix.of (fun (_ _ : Fin 3) => (1 : ℝ)) - 1) := by
  ext i j
  by_cases h : i = j <;> simp [noncomparableV, Matrix.one_apply, h]

theorem noncomparableV_mixed_symmetric :
    ((noncomparableV)ᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsSymm := by
  rw [Matrix.mul_one]
  ext i j
  simp [noncomparableV, eq_comm]

noncomputable def noncomparableGramPair : LinearGramPair 3 :=
  ((1 : Matrix (Fin 3) (Fin 3) ℝ), noncomparableVᵀ * noncomparableV)

theorem noncomparableGramPair_of_columns :
    noncomparableGramPair =
      ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1, noncomparableVᵀ * noncomparableV) := by
  simp [noncomparableGramPair]

theorem noncomparableGramPair_posSemidef :
    noncomparableGramPair.1.PosSemidef ∧ noncomparableGramPair.2.PosSemidef := by
  refine ⟨Matrix.PosSemidef.one, ?_⟩
  simpa only [noncomparableGramPair, Matrix.conjTranspose_eq_transpose_of_trivial]
    using Matrix.posSemidef_conjTranspose_mul_self noncomparableV

@[simp] theorem noncomparableGramPair_snd_apply (i j : Fin 3) :
    noncomparableGramPair.2 i j = if i = j then 1 else 1/2 := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ)/2 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [noncomparableGramPair, noncomparableV, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three, h] <;> norm_num

theorem noncomparableGramPair_saturated (i : Fin 3) :
    noncomparableGramPair.1 i i = 1 ∧ noncomparableGramPair.2 i i = 1 := by
  simp [noncomparableGramPair_snd_apply, show noncomparableGramPair.1 =
    (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl]

/-- The spectrum of the outgoing Gram is 2, 1/2, 1/2, counting multiplicity. -/
theorem noncomparableGramPair_spectrum :
    noncomparableGramPair.2.charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (1/2 : ℝ))^2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  have h1 : (1 : _root_.Polynomial ℝ) = 2 * Polynomial.C (1/2 : ℝ) := by
    calc
      1 = Polynomial.C (1 : ℝ) := by simp
      _ = Polynomial.C (2 * (1/2 : ℝ)) := by norm_num
      _ = _ := by
        rw [map_mul, show Polynomial.C (2 : ℝ) = (2 : _root_.Polynomial ℝ) from
          map_natCast Polynomial.C 2]
  have h2 : Polynomial.C (2 : ℝ) = 4 * Polynomial.C (1/2 : ℝ) := by
    calc
      _ = Polynomial.C (4 * (1/2 : ℝ)) := by norm_num
      _ = _ := by
        rw [map_mul, show Polynomial.C (4 : ℝ) = (4 : _root_.Polynomial ℝ) from
          map_natCast Polynomial.C 4]
  rw [h1, h2]
  ring

theorem noncomparableGramPair_not_mem_convexHull :
    noncomparableGramPair ∉ convexHull ℝ (ComparableSubunitPairs 3) := by
  intro h
  have he := equal_of_saturated_mem_convexHull_comparable h noncomparableGramPair_saturated
  have H : noncomparableGramPair.1 (0 : Fin 3) 1 = noncomparableGramPair.2 0 1 :=
    congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 1) he
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp [noncomparableGramPair_snd_apply, show noncomparableGramPair.1 =
    (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, h01] at H

theorem noncomparableGramPair_not_comparable :
    noncomparableGramPair ∉ ComparableSubunitPairs 3 :=
  fun h => noncomparableGramPair_not_mem_convexHull (subset_convexHull ℝ _ h)

end Tridisk.RealGraded

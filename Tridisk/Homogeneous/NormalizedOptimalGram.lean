import Tridisk.Homogeneous.DegenerateGramCases
import Tridisk.Homogeneous.EquilateralOrbit
import Tridisk.Foundations.ExtremeGramRank
import Tridisk.Foundations.CoefficientBound
import Tridisk.Foundations.TorusCoefficientBound

/-! Scale a nonzero homogeneous quadratic to operator norm one, and
choose a normalized primal–dual pair. The nontrivial case has strictly
positive dual masses and a real Gram of rank exactly two. -/

namespace Tridisk

open scoped ENNReal Matrix

theorem schurAglerNorm_pos_of_ne_zero {d : ℕ} (p : Polynomial d) (hp : p ≠ 0) :
    0 < schurAglerNorm p := by
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp
  have hpos : 0 < ENNReal.ofReal ‖p.coeff m‖ :=
    ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hm)
  exact hpos.trans_le ((coefficient_norm_le_torusNorm p m).trans
    ((torusNorm_le_polydiskNorm p).trans (polydiskNorm_le_schurAglerNorm p)))

theorem quadraticPolynomial_scale {d : ℕ} (A : Fin d → Fin d → ℂ) (c : ℂ) :
    quadraticPolynomial (fun i j => c * A i j) =
      MvPolynomial.C c * quadraticPolynomial A := by
  simp only [quadraticPolynomial, Finset.mul_sum, map_mul, mul_assoc]

/-- Every nonzero quadratic can be scaled by a positive real number to
have Schur–Agler norm one. -/
theorem exists_normalizing_quadraticScale {d : ℕ} (A : Fin d → Fin d → ℂ)
    (hA : quadraticPolynomial A ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      schurAglerNorm (quadraticPolynomial (fun i j => (c : ℂ) * A i j)) = 1 := by
  let SA := schurAglerNorm (quadraticPolynomial A)
  have hSA : 0 < SA := schurAglerNorm_pos_of_ne_zero _ hA
  have hfin : SA ≠ ⊤ := (schurAglerNorm_lt_top _).ne
  have hp : 0 < SA.toReal := ENNReal.toReal_pos hSA.ne' hfin
  refine ⟨(SA.toReal)⁻¹, inv_pos.mpr hp, ?_⟩
  rw [quadraticPolynomial_scale, schurAglerNorm_const_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp)]
  change ENNReal.ofReal (SA.toReal)⁻¹ * SA = 1
  conv_lhs => rhs; rw [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]

/-- An optimal primal–dual pair exists with normalized objectives and an
optimal real Gram of rank at most two on the tridisk. -/
theorem exists_normalized_tridisk_gram_dual (A : Fin 3 → Fin 3 → ℂ)
    (hA : ∀ i j, A i j = A j i) (hSA : schurAglerNorm (quadraticPolynomial A) = 1) :
    ∃ (K : Matrix (RealGramIndex 3) (RealGramIndex 3) ℝ) (w : Fin 3 → ℝ),
      IsQuadraticGram K ∧ K.rank ≤ 2 ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (repeatedDiagonal w - quadraticBlock A).PosSemidef ∧
      realGramScore A K = 1 ∧ (repeatedDiagonal w - quadraticBlock A) * K = 0 ∧
      ∀ i, 0 < w i → K (.inl i) (.inl i) + K (.inr i) (.inr i) = 1 := by
  obtain ⟨K, hK, hr, hkn⟩ := exists_rankBound_quadraticGram_maximizer A
  obtain ⟨w, hw, hdual, hwn, _⟩ := exists_minimal_quadraticGram_dual A hA
  have hpos : 0 < realGramScore A K := ENNReal.ofReal_pos.mp (by rw [← hkn, hSA]; simp)
  have hKscore : realGramScore A K = 1 := by
    have h := hkn.symm.trans hSA
    simpa [ENNReal.toReal_ofReal hpos.le] using congrArg ENNReal.toReal h
  have hws : (∑ i, w i) = 1 := by
    have h := hwn.symm.trans hSA
    simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hw i)] using congrArg ENNReal.toReal h
  have hr' : K.rank ≤ 2 := by
    by_contra hn
    have h₃ : 3 ≤ K.rank := by omega
    have h : 12 ≤ K.rank * (K.rank + 1) :=
      Nat.mul_le_mul h₃ (by omega : 4 ≤ K.rank + 1)
    omega
  obtain ⟨hslack, hsaturate⟩ := quadraticGram_complementarySlackness A K w hK hw hdual
    (hKscore.trans hws.symm)
  exact ⟨K, w, hK, hr', hw, hws, hdual, hKscore, hslack, hsaturate⟩

/-- If the scalar norm is strictly smaller than the normalized operator
norm, neither of the degenerate cases can occur. -/
theorem exists_positive_rankTwo_tridisk_gram_dual (A : Fin 3 → Fin 3 → ℂ)
    (hA : ∀ i j, A i j = A j i) (hSA : schurAglerNorm (quadraticPolynomial A) = 1)
    (ht : polydiskNorm (quadraticPolynomial A) < 1) :
    ∃ (K : Matrix (RealGramIndex 3) (RealGramIndex 3) ℝ) (w : Fin 3 → ℝ),
      IsQuadraticGram K ∧ K.rank = 2 ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (repeatedDiagonal w - quadraticBlock A).PosSemidef ∧
      realGramScore A K = 1 ∧ (repeatedDiagonal w - quadraticBlock A) * K = 0 ∧
      ∀ i, K (.inl i) (.inl i) + K (.inr i) (.inr i) = 1 := by
  obtain ⟨K, w, hK, hr, hw, hs, hdual, hscore, hslack, hsat⟩ :=
    exists_normalized_tridisk_gram_dual A hA hSA
  have hn := ne_of_lt (ht.trans_eq hSA.symm)
  have hwr (i : Fin 3) : 0 < w i := by
    refine lt_of_le_of_ne (hw i) ?_
    intro hi
    exact hn (tridisk_norm_eq_of_zero_dualWeight A hA w hdual i hi.symm).symm
  have hrank : K.rank = 2 := by
    have hnot : ¬K.rank ≤ 1 := by
      intro hl
      apply hn
      symm
      apply quadratic_norm_eq_of_rankOne_optimum A K hK hl
      rw [hSA, hscore, ENNReal.ofReal_one]
    omega
  exact ⟨K, w, hK, hrank, hwr, hs, hdual, hscore, hslack, fun i => hsat i (hwr i)⟩

end Tridisk

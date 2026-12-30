import Tridisk.UniformQuotient.RankBands
import Tridisk.UniformQuotient.RaySeriesCoefficients
import Tridisk.UniformQuotient.RayEvaluation
import Tridisk.Foundations.TorusMaximum

/-! Ray's jointly nilpotent witness in three variables, including the exact
normalization and the explicit lower bound. -/

namespace Tridisk.Ray

open scoped BigOperators ENNReal

def reverseA (j : Coordinate) : Bool := decide (j = 2)
def reverseB (j : Coordinate) : Bool := decide (j = 1)
def reverseC (j : Coordinate) : Bool := decide (j ≠ 0)

def prefixA {n : ℕ} (j : Coordinate) (a : Fin n) : ℕ :=
  (digitOrder (reverseA j) a).val * n ^ 2

def prefixAB {n : ℕ} (j : Coordinate) (a b : Fin n) : ℕ :=
  prefixA j a + (digitOrder (reverseB j) b).val * n

theorem exponent_rankBands {n : ℕ} (j : Coordinate) (a b c : Fin n) :
    (exponent (a,b,c) j : ℤ) =
      rankExponent (prefixAB j a b + (digitOrder (reverseC j) c).val) := by
  have he : rank j (a,b,c) = ((prefixAB j a b + (digitOrder (reverseC j) c).val : ℕ) : ℤ) := by
    fin_cases j <;> simp [rank, baseRank, orderedLeaf, prefixA, prefixAB, reverseA, reverseB,
      reverseC, digitOrder, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  unfold exponent height rankExponent
  rw [he, Int.toNat_natCast]
  norm_cast

theorem leafSeries_between {n : ℕ} (j : Coordinate) (a b c : Fin n) :
    termBetween (exponentProjection j)
      (rankExponent (prefixAB j a b + (digitOrder (reverseC j) c).val))
      (rankExponent (prefixAB j a b + (digitOrder (reverseC j) c).val))
      (leafSeries (a,b,c)) := by
  intro t ht
  have he : t = ⟨1,leafUnit (a,b,c)⟩ := by simpa [leafSeries] using ht
  subst t
  simp [exponentProjection, labelledExponent_singleton, exponent_rankBands]

theorem leafChildren_between {n : ℕ} (j : Coordinate) (a b : Fin n) :
    termBetween (exponentProjection j)
      (rankExponent (prefixAB j a b))
      (rankExponent (prefixAB j a b + n - 1))
      (leafChildren a b) := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have h := combine_rankBands (r:=rho n) (σ:=sigma n) (k:=n) (prefixAB j a b) 1
    (by decide) (reverseC j) (exponentProjection j) (fun c => leafSeries (a,b,c)) (by
      intro c
      convert leafSeries_between j a b c using 2 <;> simp) hn
  simpa [leafChildren] using h

theorem branchChildren_between {n : ℕ} (j : Coordinate) (a : Fin n) :
    termBetween (exponentProjection j)
      (rankExponent (prefixA j a))
      (rankExponent (prefixA j a + n ^ 2 - 1))
      (branchChildren a) := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have h := combine_rankBands (r:=rho n) (σ:=sigma n) (k:=n) (prefixA j a) n
    hn (reverseB j) (exponentProjection j) (leafChildren a) (by
      intro b
      convert leafChildren_between j a b using 2
      simp [prefixAB, Nat.add_mul, add_assoc]) hn
  simpa [branchChildren, pow_two] using h

theorem raySeries_nonnegative_exponents {n : ℕ} (hn : 0 < n) :
    ∀ t ∈ raySeries n, ∀ j, 0 ≤ labelledExponent t.labels j := by
  intro t ht j
  have h := combine_rankBands (r:=rho n) (σ:=sigma n) (k:=n) 0 (n ^ 2)
    (pow_pos hn _) (reverseA j) (exponentProjection j) branchChildren (by
      intro a
      convert branchChildren_between j a using 2 <;> simp [prefixA, Nat.add_mul, add_assoc]) hn
  exact (rankExponent_nonneg 0).trans ((h t ht).1)

noncomputable def termMonomial {n : ℕ} (t : LabelledTerm n) : Polynomial 3 :=
  MvPolynomial.monomial (FiniteMoments.asFinsupp (fun j => (labelledExponent t.labels j).toNat)) t.amplitude

noncomputable def rayPolynomial (n : ℕ) : Polynomial 3 :=
  ((raySeries n).map termMonomial).sum

theorem eval_termMonomial {n : ℕ} (z : Coordinate → ℂ) (t : LabelledTerm n)
    (ht : ∀ j, 0 ≤ labelledExponent t.labels j) :
    MvPolynomial.eval z (termMonomial t) = t.eval z := by
  simp only [termMonomial, MvPolynomial.eval_monomial, LabelledTerm.eval]
  rw [Finsupp.prod_fintype _ _ (fun j => pow_zero (z j))]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [FiniteMoments.asFinsupp_apply, ← zpow_natCast, Int.toNat_of_nonneg (ht j)]

theorem rayPolynomial_scalar_norm {n : ℕ} (hn : 2 ≤ n) : polydiskNorm (rayPolynomial n) ≤ 1 := by
  rw [polydiskNorm_eq_torusNorm, torusNorm]
  apply iSup_le
  intro z
  have ht := raySeries_nonnegative_exponents (by omega : 0 < n)
  have he : MvPolynomial.eval z.val (rayPolynomial n) = evalSeries z.val (raySeries n) := by
    simp only [rayPolynomial, map_list_sum, List.map_map, Function.comp_def, evalSeries]
    congr 1
    exact List.map_congr_left (fun t hm => eval_termMonomial z.val t (ht t hm))
  rw [he, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (evalSeries_raySeries_bound hn z.property)

theorem rayPolynomial_coeff {n : ℕ} (hn : 2 ≤ n) (s : Leaf n) :
    MvPolynomial.coeff (FiniteMoments.asFinsupp (exponent s)) (rayPolynomial n) =
      (((sigma n * rho n ^ (n - 1)) ^ 3 : ℝ) : ℂ) := by
  classical
  have hp := raySeries_nonnegative_exponents (by omega : 0 < n)
  have hm := raySeries_mass (n:=n)
  have hs := raySeries_supported (n:=n)
  have he : MvPolynomial.coeff (FiniteMoments.asFinsupp (exponent s)) (rayPolynomial n) =
      labelledCoeff (raySeries n) (leafUnit s) := by
    simp only [rayPolynomial, ← MvPolynomial.coeffAddMonoidHom_apply, map_list_sum, List.map_map,
      Function.comp_def, labelledCoeff]
    congr 1
    apply List.map_congr_left
    intro t ht
    simp only [termMonomial, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial]
    have hiff : FiniteMoments.asFinsupp (fun j => (labelledExponent t.labels j).toNat) = FiniteMoments.asFinsupp (exponent s)
        ↔ t.labels = leafUnit s := by
      constructor
      · intro he
        have h₀ : (labelledExponent t.labels 0).toNat = exponent s 0 := by
          have h := congrArg (fun x : Coordinate →₀ ℕ => x 0) he
          simpa only [FiniteMoments.asFinsupp_apply] using h
        have h₁ : labelledExponent t.labels 0 = exponent s 0 := by
          have h := hp t ht 0
          omega
        have hMass : ∑ u, t.labels u = 1 := le_antisymm (hm t ht).2 (hm t ht).1
        exact labelledExponent_eq_singleton _ _ (hs t ht).2 hMass h₁
      · intro h
        ext j
        simp [h, labelledExponent_singleton]
    by_cases hl : t.labels = leafUnit s
    · rw [if_pos (hiff.mpr hl), if_pos hl]
    · rw [if_neg (fun he => hl (hiff.mp he)), if_neg hl]
  exact he.trans (labelledCoeff_raySeries hn s)

theorem nilpotent_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ (p : Polynomial 3) (T : ContractionTuple 3 (RaySpace n)),
      polydiskNorm p ≤ 1 ∧ FiniteMoments.JointlyNilpotent T (3 * rayLimit n) ∧
      Real.sqrt n / (12 * Real.exp (3 / 2)) ≤ ‖evaluate p T‖ :=
  ⟨rayPolynomial n, rayTuple (by omega), rayPolynomial_scalar_norm hn,
    rayTuple_jointlyNilpotent (by omega), ray_evaluation_lower_bound_of_coefficients hn _
      (rayPolynomial_coeff hn)⟩

end Tridisk.Ray


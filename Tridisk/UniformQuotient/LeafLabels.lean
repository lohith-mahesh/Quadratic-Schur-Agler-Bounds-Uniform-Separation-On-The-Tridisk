import Tridisk.UniformQuotient.ExponentEncoding

/-! Recovering a signed leaf support from its first integer exponent. -/

namespace Tridisk.Ray

open scoped BigOperators

def rankNat {n : ℕ} (j : Coordinate) (s : Leaf n) : ℕ := (rank j s).toNat

theorem rankNat_lt {n : ℕ} (j : Coordinate) (s : Leaf n) : rankNat j s < n ^ 3 := by
  have hr := rank_lt j s
  have hc : ((n : ℤ) ^ 3) = ((n ^ 3 : ℕ) : ℤ) := by norm_cast
  rw [hc] at hr
  unfold rankNat
  have := rank_nonneg j s
  omega

theorem rankNat_injective {n : ℕ} (j : Coordinate) : Function.Injective (rankNat (n := n) j) := by
  intro s t h
  apply rank_injective j
  unfold rankNat at h
  have := rank_nonneg j s
  have := rank_nonneg j t
  omega

theorem signedLeaf_unique {n : ℕ} (j : Coordinate) (a : Leaf n → ℤ)
    (ha : ∀ s, |a s| ≤ 2) (hsum : ∑ s, a s * (4 : ℤ) ^ rankNat j s = 0) :
    ∀ s, a s = 0 := by
  classical
  let d : ℕ → ℤ := fun i => ∑ s : Leaf n, if rankNat j s = i then a s else 0
  have hd (s : Leaf n) : d (rankNat j s) = a s := by
    unfold d
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      simp [show rankNat j t ≠ rankNat j s from fun ht => hts (rankNat_injective j ht)]
    · simp
  have hdb (i : ℕ) (_ : i < n ^ 3) : |d i| ≤ 2 := by
    by_cases hi : ∃ s : Leaf n, rankNat j s = i
    · obtain ⟨s, rfl⟩ := hi
      rw [hd]
      exact ha s
    · have hz : d i = 0 := by
        unfold d
        apply Finset.sum_eq_zero
        intro s _
        simp [show rankNat j s ≠ i from fun he => hi ⟨s, he⟩]
      simp [hz]
  have hdSum : (∑ i ∈ Finset.range (n ^ 3), d i * (4 : ℤ) ^ i) = 0 := by
    unfold d
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single (rankNat j s)]
    · simp
    · intro i _ hne
      simp [hne.symm]
    · simp [Finset.mem_range, rankNat_lt]
  intro s
  rw [← hd]
  exact signedPowers_unique _ d hdb hdSum _ (rankNat_lt j s)

def leafUnit {n : ℕ} (t : Leaf n) (s : Leaf n) : ℤ := if s = t then 1 else 0

def labelledExponent {n : ℕ} (a : Leaf n → ℤ) (j : Coordinate) : ℤ :=
  ∑ s, a s * (exponent s j : ℤ)

theorem labelledExponent_singleton {n : ℕ} (t : Leaf n) (j : Coordinate) :
    labelledExponent (leafUnit t) j = exponent t j := by
  classical
  simp [labelledExponent, leafUnit, ite_mul]

theorem labelledExponent_eq_singleton {n : ℕ} (a : Leaf n → ℤ) (t : Leaf n)
    (ha : ∀ s, |a s| ≤ 1) (ht : ∑ s, a s = 1)
    (he : labelledExponent a 0 = exponent t 0) : a = leafUnit t := by
  classical
  let b := fun s => a s - leafUnit t s
  have hb (s : Leaf n) : |b s| ≤ 2 := by
    have h₀ := abs_le.mp (ha s)
    rw [abs_le]
    by_cases hs : s = t
    · subst s
      simp [b, leafUnit]
      omega
    · simp [b, leafUnit, hs]
      omega
  have hsum : (∑ s : Leaf n, b s) = 0 := by
    unfold b
    rw [Finset.sum_sub_distrib, ht]
    simp [leafUnit]
  have hzero : (∑ s : Leaf n, b s * (exponent s 0 : ℤ)) = 0 := by
    unfold b
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [show (∑ s : Leaf n, a s * (exponent s 0 : ℤ)) = exponent t 0 from he]
    rw [← labelledExponent, labelledExponent_singleton, sub_self]
  have hpow : (∑ s : Leaf n, b s * (4 : ℤ) ^ rankNat 0 s) = 0 := by
    have hf (s : Leaf n) :
        b s * (exponent s 0 : ℤ) = 2 * (b s * (4 : ℤ) ^ rankNat 0 s) + b s := by
      push_cast [exponent, height, rankNat]
      ring
    simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, add_zero] at hzero
    omega
  funext s
  exact sub_eq_zero.mp (signedLeaf_unique 0 b hb hpow s)

end Tridisk.Ray


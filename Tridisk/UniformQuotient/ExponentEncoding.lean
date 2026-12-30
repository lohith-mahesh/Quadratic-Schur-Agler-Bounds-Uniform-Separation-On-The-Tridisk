import Tridisk.UniformQuotient.RankOrders

/-! The three positive, separated exponent encodings used in Ray's construction. -/

namespace Tridisk.Ray

open scoped BigOperators

abbrev Coordinate := Fin 3

def reflectedDigit {n : ℕ} (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by have := i.isLt; omega⟩

@[simp] theorem reflectedDigit_value {n : ℕ} (i : Fin n) :
    ((reflectedDigit i).val : ℤ) = n - 1 - i.val := by
  have := i.isLt
  unfold reflectedDigit
  push_cast [Nat.cast_sub (by omega : i.val ≤ n - 1),
    Nat.cast_sub (by omega : 1 ≤ n)]
  rfl

@[simp] theorem reflectedDigit_involution {n : ℕ} (i : Fin n) :
    reflectedDigit (reflectedDigit i) = i := by
  apply Fin.ext
  change n - 1 - (n - 1 - i.val) = i.val
  have := i.isLt
  omega

theorem reflectedDigit_injective {n : ℕ} :
    Function.Injective (reflectedDigit (n := n)) := by
  intro a b h
  simpa using congrArg reflectedDigit h

def baseRank {n : ℕ} (s : Leaf n) : ℤ :=
  (s.1.val : ℤ) * n ^ 2 + (s.2.1.val : ℤ) * n + s.2.2.val

def orderedLeaf {n : ℕ} (j : Coordinate) (s : Leaf n) : Leaf n :=
  if j = 0 then s else if j = 1 then (s.1, reflectedDigit s.2.1, reflectedDigit s.2.2)
  else (reflectedDigit s.1, s.2.1, reflectedDigit s.2.2)

/-- The integer-valued base rank, using the prescribed reflection in each coordinate. -/
def rank {n : ℕ} (j : Coordinate) (s : Leaf n) : ℤ := baseRank (orderedLeaf j s)

@[simp] theorem rank_zero {n : ℕ} (s : Leaf n) : rank 0 s = rankOne s := by
  rfl

@[simp] theorem rank_one {n : ℕ} (s : Leaf n) : rank 1 s = rankTwo s := by
  simp [rank, orderedLeaf, baseRank, rankTwo]

@[simp] theorem rank_two {n : ℕ} (s : Leaf n) : rank 2 s = rankThree s := by
  simp [rank, orderedLeaf, baseRank, rankThree]

theorem baseRank_nonneg {n : ℕ} (s : Leaf n) : 0 ≤ baseRank s := by
  unfold baseRank
  positivity

theorem baseRank_lt {n : ℕ} (s : Leaf n) : baseRank s < (n : ℤ) ^ 3 := by
  have h₁ : (s.1.val : ℤ) ≤ (n : ℤ) - 1 := by
    have h : (s.1.val : ℤ) < (n : ℤ) := by exact_mod_cast s.1.isLt
    omega
  have h₂ : (s.2.1.val : ℤ) ≤ (n : ℤ) - 1 := by
    have h : (s.2.1.val : ℤ) < (n : ℤ) := by exact_mod_cast s.2.1.isLt
    omega
  have h₃ : (s.2.2.val : ℤ) < (n : ℤ) := by exact_mod_cast s.2.2.isLt
  have a := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n : ℤ))
  have b := mul_le_mul_of_nonneg_right h₂ (by positivity : (0 : ℤ) ≤ n)
  unfold baseRank
  nlinarith

private theorem rank_remainder {n : ℕ} (s : Leaf n) :
    baseRank s % n = s.2.2.val := by
  have h₀ : (0 : ℤ) ≤ s.2.2.val := by positivity
  have hn : (s.2.2.val : ℤ) < n := by exact_mod_cast s.2.2.isLt
  have h : baseRank s = ((s.1.val : ℤ) * n + s.2.1.val) * n + s.2.2.val := by
    unfold baseRank
    ring
  rw [h, Int.add_emod]
  simp [Int.emod_eq_of_lt h₀ hn]

private theorem rank_remainder' {n : ℕ} (s : Leaf n) :
    ((s.1.val : ℤ) * n + s.2.1.val) % n = s.2.1.val := by
  have h₀ : (0 : ℤ) ≤ s.2.1.val := by positivity
  have hn : (s.2.1.val : ℤ) < n := by exact_mod_cast s.2.1.isLt
  rw [Int.add_emod]
  simp [Int.emod_eq_of_lt h₀ hn]

theorem baseRank_injective {n : ℕ} : Function.Injective (baseRank (n := n)) := by
  intro s t h
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.zero_lt_of_lt s.1.isLt
  have hc : (s.2.2.val : ℤ) = t.2.2.val := by
    simpa only [rank_remainder] using congrArg (fun x : ℤ => x % n) h
  have hmul :
      ((s.1.val : ℤ) * n + s.2.1.val) * n = ((t.1.val : ℤ) * n + t.2.1.val) * n := by
    unfold baseRank at h
    nlinarith
  have hpair := (mul_right_cancel₀ (ne_of_gt hn) hmul)
  have hb : (s.2.1.val : ℤ) = t.2.1.val := by
    simpa only [rank_remainder'] using congrArg (fun x : ℤ => x % n) hpair
  have hm : (s.1.val : ℤ) * n = (t.1.val : ℤ) * n := by linarith
  have ha := mul_right_cancel₀ (ne_of_gt hn) hm
  exact Prod.ext (Fin.ext (by exact_mod_cast ha))
    (Prod.ext (Fin.ext (by exact_mod_cast hb)) (Fin.ext (by exact_mod_cast hc)))

theorem orderedLeaf_injective {n : ℕ} (j : Coordinate) : Function.Injective (orderedLeaf (n := n) j) := by
  intro s t h
  fin_cases j
  · simpa [orderedLeaf] using h
  · have h' : (s.1, reflectedDigit s.2.1, reflectedDigit s.2.2) =
          (t.1, reflectedDigit t.2.1, reflectedDigit t.2.2) := by simpa [orderedLeaf] using h
    have h₁ := congrArg (fun x : Leaf n => x.1) h'
    exact Prod.ext h₁ (Prod.ext
      (reflectedDigit_injective (congrArg (fun x : Leaf n => x.2.1) h'))
      (reflectedDigit_injective (congrArg (fun x : Leaf n => x.2.2) h')))
  · have h' : (reflectedDigit s.1, s.2.1, reflectedDigit s.2.2) =
          (reflectedDigit t.1, t.2.1, reflectedDigit t.2.2) := by simpa [orderedLeaf] using h
    have h₂ := congrArg (fun x : Leaf n => x.2.1) h'
    exact Prod.ext (reflectedDigit_injective (congrArg Prod.fst h')) (Prod.ext
      h₂
      (reflectedDigit_injective (congrArg (fun x : Leaf n => x.2.2) h')))

theorem rank_injective {n : ℕ} (j : Coordinate) : Function.Injective (rank (n := n) j) :=
  baseRank_injective.comp (orderedLeaf_injective j)

theorem rank_nonneg {n : ℕ} (j : Coordinate) (s : Leaf n) : 0 ≤ rank j s :=
  baseRank_nonneg (orderedLeaf j s)

theorem rank_lt {n : ℕ} (j : Coordinate) (s : Leaf n) : rank j s < (n : ℤ)^3 :=
  baseRank_lt (orderedLeaf j s)

def height {n : ℕ} (j : Coordinate) (s : Leaf n) : ℕ := 4 ^ (rank j s).toNat

def exponent {n : ℕ} (s : Leaf n) : Coordinate → ℕ := fun j => 2 * height j s + 1

theorem height_pos {n : ℕ} (j : Coordinate) (s : Leaf n) : 0 < height j s := by
  unfold height
  positivity

theorem height_strictMono {n : ℕ} {j : Coordinate} {s t : Leaf n}
    (h : rank j s < rank j t) : height j s < height j t := by
  unfold height
  have := rank_nonneg j s
  exact Nat.pow_lt_pow_right (by decide) (by omega : (rank j s).toNat < (rank j t).toNat)

theorem height_injective {n : ℕ} (j : Coordinate) : Function.Injective (height (n := n) j) := by
  intro s t h
  apply rank_injective j
  rcases lt_trichotomy (rank j s) (rank j t) with hlt | he | hgt
  · exact False.elim ((ne_of_lt (height_strictMono hlt)) h)
  · exact he
  · exact False.elim ((ne_of_gt (height_strictMono hgt)) h)

theorem double_height_lt {n : ℕ} {j : Coordinate} {s t : Leaf n}
    (h : rank j s < rank j t) : 2 * height j s + 1 < height j t + 1 := by
  have h₀ := rank_nonneg j s
  have h₁ : (rank j s).toNat + 1 ≤ (rank j t).toNat := by omega
  have hp : 4 ^ ((rank j s).toNat + 1) ≤ 4 ^ (rank j t).toNat :=
    Nat.pow_le_pow_right (by decide) h₁
  rw [pow_succ] at hp
  have := height_pos j s
  unfold height at *
  omega

/-- Signed digits in the range `[-2,2]` cannot cancel a nonzero base-four digit. -/
theorem signedPowers_unique (N : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i < N, |a i| ≤ 2)
    (hsum : ∑ i ∈ Finset.range N, a i * 4 ^ i = 0) :
    ∀ i < N, a i = 0 := by
  induction N generalizing a with
  | zero => omega
  | succ N ih =>
      rw [Finset.sum_range_succ'] at hsum
      have hfactor : (∑ i ∈ Finset.range N, a (i+1) * (4 : ℤ) ^ (i+1)) =
          (∑ i ∈ Finset.range N, a (i+1) * (4 : ℤ) ^ i) * 4 := by
        rw [Finset.sum_mul]
        simp only [pow_succ, mul_assoc]
      change (∑ i ∈ Finset.range N, a (i+1) * (4 : ℤ) ^ (i+1)) + a 0 * 4 ^ 0 = 0 at hsum
      rw [hfactor] at hsum
      simp only [pow_zero, mul_one] at hsum
      have h₀ := ha 0 (Nat.zero_lt_succ N)
      rw [abs_le] at h₀
      have hz : a 0 = 0 := by omega
      have htail : (∑ i ∈ Finset.range N, a (i+1) * (4 : ℤ) ^ i) = 0 := by omega
      intro i hi
      cases i with
      | zero => exact hz
      | succ i =>
          exact ih (fun j => a (j+1)) (fun j hj => ha (j+1) (by omega)) htail i (by omega)

end Tridisk.Ray


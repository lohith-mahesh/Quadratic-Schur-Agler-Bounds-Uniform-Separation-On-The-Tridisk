import Tridisk.UniformQuotient.MarkedEdges

/-! An explicit finite potential for the marked edges. A cut records a pair of
coordinates that has passed the rank thresholds of some leaf with a specified
shared digit. At most six ordered families of n cuts are available. -/

namespace Tridisk.Ray

def pairDigit {n : ℕ} (j k : Coordinate) (s : Leaf n) : Fin n :=
  if j = 0 ∨ k = 0 then
    if j = 1 ∨ k = 1 then s.1 else s.2.1
  else s.2.2

theorem rank_sum_eq_of_pairDigit {n : ℕ} {j k : Coordinate} {s t : Leaf n}
    (hne : j ≠ k) (h : pairDigit j k s = pairDigit j k t) :
    rank j s + rank k s = rank j t + rank k t := by
  fin_cases j <;> fin_cases k <;>
    simp_all only [pairDigit, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk, Fin.reduceEq,
      rank_zero, rank_one, rank_two, false_or, or_false, true_or, or_true, ite_true, ite_false] <;>
    try exact False.elim (hne rfl)
  · rw [rankOne_add_rankTwo, rankOne_add_rankTwo, h]
  · rw [rankOne_add_rankThree, rankOne_add_rankThree, h]
  · simpa [add_comm] using (show rankOne s + rankTwo s = rankOne t + rankTwo t from by
      rw [rankOne_add_rankTwo, rankOne_add_rankTwo, h])
  · rw [rankTwo_add_rankThree, rankTwo_add_rankThree, h]
  · simpa [add_comm] using (show rankOne s + rankThree s = rankOne t + rankThree t from by
      rw [rankOne_add_rankThree, rankOne_add_rankThree, h])
  · simpa [add_comm] using (show rankTwo s + rankThree s = rankTwo t + rankThree t from by
      rw [rankTwo_add_rankThree, rankTwo_add_rankThree, h])

def CoordinatePair := {a : Coordinate × Coordinate // a.1 ≠ a.2}

instance : Fintype CoordinatePair :=
  inferInstanceAs (Fintype {a : Coordinate × Coordinate // a.1 ≠ a.2})

theorem card_coordinatePair : Fintype.card CoordinatePair = 6 := by
  let e : {a : Coordinate × Coordinate // a.1 = a.2} ≃ Coordinate :=
    ⟨fun a => a.val.1, fun j => ⟨(j, j), rfl⟩,
      fun ⟨⟨j,k⟩, h⟩ => by change j = k at h; subst k; rfl, fun _ => rfl⟩
  have hc : Fintype.card {a : Coordinate × Coordinate // a.1 = a.2} = 3 :=
    (Fintype.card_congr e).trans (Fintype.card_fin 3)
  unfold CoordinatePair
  rw [Fintype.card_subtype_compl, hc, Fintype.card_prod]
  rfl

def cutCrossed {n : ℕ} (p : Point) (d : CoordinatePair × Fin n) : Prop :=
  ∃ s : Leaf n, pairDigit d.1.val.1 d.1.val.2 s = d.2 ∧
    exceed s p d.1.val.1 ∧ exceed s p d.1.val.2

noncomputable def crossedCuts {n : ℕ} (p : Point) : Finset (CoordinatePair × Fin n) :=
  @Finset.filter _ (cutCrossed p) (Classical.decPred _) Finset.univ

theorem mem_crossedCuts {n : ℕ} {p : Point} {d : CoordinatePair × Fin n} :
    d ∈ crossedCuts p ↔ cutCrossed p d := by
  classical
  simp [crossedCuts]

noncomputable def potential (n : ℕ) (p : Point) : ℕ := (crossedCuts (n := n) p).card

theorem potential_le (n : ℕ) (p : Point) : potential n p ≤ 6 * n := by
  unfold potential
  simpa [Fintype.card_prod, card_coordinatePair] using Finset.card_le_univ (crossedCuts (n := n) p)

theorem potential_zero (n : ℕ) : potential n (fun _ => 0) = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro d hd
  obtain ⟨s, _, h, _⟩ := mem_crossedCuts.mp hd
  exact (Nat.not_lt_zero _) h

theorem crossedCuts_mono {n : ℕ} {p q : Point} (hpq : ∀ i, p i ≤ q i) :
    crossedCuts (n := n) p ⊆ crossedCuts q := by
  intro d hd
  obtain ⟨s, hd, hj, hk⟩ := mem_crossedCuts.mp hd
  exact mem_crossedCuts.mpr ⟨s, hd, hj.trans_le (hpq _), hk.trans_le (hpq _)⟩

theorem potential_mono {n : ℕ} {p q : Point} (hpq : ∀ i, p i ≤ q i) :
    potential n p ≤ potential n q := Finset.card_le_card (crossedCuts_mono hpq)

theorem potential_strict {n : ℕ} {j : Coordinate} {p : Point} (h : marked (n := n) j p) :
    potential n p < potential n (step j p) := by
  classical
  obtain ⟨s,k,hs⟩ := h
  let d : CoordinatePair × Fin n := (⟨(j,k), hs.1⟩, pairDigit j k s)
  have hafter : d ∈ crossedCuts (step j p) := by
    refine mem_crossedCuts.mpr ⟨s, rfl, ?_, ?_⟩
    · simp [d, exceed, step, hs.2.1]
    · simpa [d, exceed, step, hs.1.symm] using hs.2.2.1
  have hbefore : d ∉ crossedCuts p := by
    intro hd
    obtain ⟨t, ht, htj, htk⟩ := mem_crossedCuts.mp hd
    change pairDigit j k t = pairDigit j k s at ht
    have hsum := rank_sum_eq_of_pairDigit hs.1 ht
    change height j t < p j at htj
    change height k t < p k at htk
    have hrj : rank j t < rank j s := by
      rw [hs.2.1] at htj
      rcases lt_trichotomy (rank j t) (rank j s) with hl | he | hg
      · exact hl
      · have hh := rank_injective j he
        subst s
        exact False.elim ((lt_irrefl _) htj)
      · exact False.elim ((lt_asymm htj) (height_strictMono hg))
    have hrk : rank k s < rank k t := by omega
    have hup := hs.2.2.2.2 k
    unfold exponent at hup
    have hsep := double_height_lt hrk
    omega
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_of_subset (crossedCuts_mono (fun i => by simp only [step]; omega)) |>.mpr
    ⟨d, hafter, hbefore⟩

noncomputable def decrement (n : ℕ) : ℝ := 1 / (12 * n)

noncomputable def weight (n : ℕ) (p : Point) : ℝ :=
  1 - decrement n * potential n p

lemma decrement_pos {n : ℕ} (hn : 0 < n) : 0 < decrement n := by
  unfold decrement
  positivity

theorem half_le_weight {n : ℕ} (hn : 0 < n) (p : Point) : 1 / 2 ≤ weight n p := by
  have h : (potential n p : ℝ) ≤ 6 * n := by exact_mod_cast potential_le n p
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold weight decrement
  rw [one_div_mul_eq_div]
  rw [le_sub_iff_add_le']
  have h₂ : (potential n p : ℝ) / (12 * n) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  linarith

theorem weight_zero (n : ℕ) : weight n (fun _ => 0) = 1 := by
  simp [weight, potential_zero]

theorem weight_antitone {n : ℕ} {p q : Point} (hpq : ∀ i, p i ≤ q i) :
    weight n q ≤ weight n p := by
  have h : (potential n p : ℝ) ≤ potential n q := by exact_mod_cast potential_mono (n := n) hpq
  have hδ : 0 ≤ decrement n := by unfold decrement; positivity
  unfold weight
  linarith [mul_le_mul_of_nonneg_left h hδ]

theorem weight_gap {n : ℕ} (hn : 0 < n) {j : Coordinate} {p : Point}
    (h : marked (n := n) j p) : decrement n ≤ weight n p - weight n (step j p) := by
  have h' : potential n p + 1 ≤ potential n (step j p) := potential_strict h
  have h'' : (potential n p : ℝ) + 1 ≤ potential n (step j p) := by exact_mod_cast h'
  have hg := mul_le_mul_of_nonneg_left h'' (decrement_pos hn).le
  unfold weight
  linarith

end Tridisk.Ray


import Tridisk.UniformQuotient.ExponentEncoding

/-! The marked positive-coordinate edges that produce the coefficient-extraction corner. -/

namespace Tridisk.Ray

abbrev Point := Coordinate → ℕ

def exceed {n : ℕ} (s : Leaf n) (p : Point) (i : Coordinate) : Prop :=
  height i s < p i

def majority {n : ℕ} (s : Leaf n) (p : Point) : Prop :=
  ∃ i j : Coordinate, i ≠ j ∧ exceed s p i ∧ exceed s p j

def inBox {n : ℕ} (s : Leaf n) (p : Point) : Prop := ∀ i, p i ≤ exponent s i

def step (j : Coordinate) (p : Point) : Point := fun i => p i + if i = j then 1 else 0

def reflectedPoint {n : ℕ} (s : Leaf n) (p : Point) (j : Coordinate) : Point :=
  fun i => exponent s i - step j p i

def markedBy {n : ℕ} (s : Leaf n) (j k : Coordinate) (p : Point) : Prop :=
  j ≠ k ∧ p j = height j s ∧ exceed s p k ∧
    (∀ i, i ≠ j → i ≠ k → ¬ exceed s p i) ∧ inBox s p

def marked {n : ℕ} (j : Coordinate) (p : Point) : Prop :=
  ∃ s : Leaf n, ∃ k, markedBy s j k p

theorem markedBy_unique_leaf {n : ℕ} {s t : Leaf n} {j k l : Coordinate} {p : Point}
    (hs : markedBy s j k p) (ht : markedBy t j l p) : s = t :=
  height_injective j (hs.2.1.symm.trans ht.2.1)

theorem markedBy_unique_coordinate {n : ℕ} {s : Leaf n} {j k l : Coordinate} {p : Point}
    (hk : markedBy s j k p) (hl : markedBy s j l p) : k = l := by
  by_contra h
  exact (hl.2.2.2.1 k hk.1.symm h) hk.2.2.1

theorem markedBy_step_inBox {n : ℕ} {s : Leaf n} {j k : Coordinate} {p : Point}
    (h : markedBy s j k p) : inBox s (step j p) := by
  intro i
  by_cases hi : i = j
  · subst i
    simp [step, exponent, h.2.1]
    omega
  · simpa [step, hi] using h.2.2.2.2 i

theorem markedBy_iff_majority {n : ℕ} (s : Leaf n) (j : Coordinate) (p : Point) :
    (∃ k, markedBy s j k p) ↔
      inBox s (step j p) ∧ ¬ majority s p ∧ majority s (step j p) := by
  constructor
  · rintro ⟨k, hjk, hj, hk, hlow, hp⟩
    refine ⟨markedBy_step_inBox ⟨hjk, hj, hk, hlow, hp⟩, ?_, j, k, hjk, ?_, ?_⟩
    · rintro ⟨a, b, hab, ha, hb⟩
      have hkonly (i : Coordinate) (hi : exceed s p i) : i = k := by
        by_cases hij : i = j
        · subst i
          simp [exceed, hj] at hi
        · by_contra hik
          exact hlow i hij hik hi
      exact hab ((hkonly a ha).trans (hkonly b hb).symm)
    · simp [exceed, step, hj]
    · simpa [exceed, step, hjk.symm] using hk
  · rintro ⟨hbox, hlow, a, b, hab, ha, hb⟩
    have hmeet : a = j ∨ b = j := by
      by_contra h
      push_neg at h
      exact hlow ⟨a, b, hab, by simpa [exceed, step, h.1] using ha,
        by simpa [exceed, step, h.2] using hb⟩
    wlog haj : a = j generalizing a b
    · have hbj : b = j := hmeet.resolve_left haj
      exact this b a hab.symm hb ha (.inl hbj) hbj
    subst a
    refine ⟨b, hab, ?_, ?_, ?_, ?_⟩
    · have h₁ : height j s < p j + 1 := by simpa [exceed, step] using ha
      have h₂ : ¬ exceed s p j := fun hj => hlow
        ⟨j, b, hab, hj, by simpa [exceed, step, hab.symm] using hb⟩
      unfold exceed at h₂
      omega
    · simpa [exceed, step, hab.symm] using hb
    · intro i _ hib hi
      exact hlow ⟨i, b, hib, hi, by simpa [exceed, step, hab.symm] using hb⟩
    · intro i
      have hh := hbox i
      unfold step at hh
      omega

theorem markedBy_reflected {n : ℕ} {s : Leaf n} {j k : Coordinate} {p : Point}
    (h : markedBy s j k p) : ∃ l, markedBy s j l (reflectedPoint s p j) := by
  obtain ⟨hjk, hj, hk, hlow, hb⟩ := h
  have hc : ∃ l : Coordinate, l ≠ j ∧ l ≠ k := by
    fin_cases j <;> fin_cases k <;> simp_all <;> decide
  obtain ⟨l, hlj, hlk⟩ := hc
  have hor (i : Coordinate) (hij : i ≠ j) : i = k ∨ i = l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  have href (i : Coordinate) (hij : i ≠ j) :
      reflectedPoint s p j i = (2 * height i s + 1) - p i := by
    simp [reflectedPoint, step, exponent, hij]
  refine ⟨l, hlj.symm, ?_, ?_, ?_, ?_⟩
  · simp [reflectedPoint, step, exponent, hj]
    omega
  · unfold exceed
    rw [href _ hlj]
    have hp := hlow l hlj hlk
    unfold exceed at hp
    omega
  · intro i hij hil
    have hik := (hor i hij).resolve_right hil
    subst i
    unfold exceed
    rw [href _ hjk.symm]
    unfold exceed at hk
    omega
  · exact fun i => Nat.sub_le _ _

theorem reflectedPoint_add_step {n : ℕ} {s : Leaf n} {p : Point} {j : Coordinate}
    (h : inBox s (step j p)) :
    ∀ i, reflectedPoint s p j i + step j p i = exponent s i :=
  fun i => Nat.sub_add_cancel (h i)

theorem markedBy_higher_rank {n : ℕ} {s t : Leaf n} {j k : Coordinate} {p q : Point}
    (hp : markedBy s j k p) (hq : markedBy t j k q)
    (hstep : p j < q j) (hother : p k ≤ q k) :
    rank j s < rank j t ∧ rank k s < rank k t := by
  have hjs : height j s < height j t := by rwa [hp.2.1, hq.2.1] at hstep
  have hne : s ≠ t := by
    intro h
    subst t
    exact (lt_irrefl _) hjs
  constructor
  · by_contra hl
    push_neg at hl
    rcases hl.lt_or_eq with hl | hl
    · exact (lt_asymm hjs) (height_strictMono hl)
    · exact hne ((rank_injective j hl).symm)
  · by_contra hl
    push_neg at hl
    rcases hl.lt_or_eq with hl | hl
    · have hsep := double_height_lt hl
      have hup := hq.2.2.2.2 k
      have hdown := hp.2.2.1
      unfold exponent at hup
      unfold exceed at hdown
      omega
    · exact hne ((rank_injective k hl).symm)

end Tridisk.Ray


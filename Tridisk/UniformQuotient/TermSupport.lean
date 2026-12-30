import Tridisk.UniformQuotient.TermRanges

/-! Combining children from disjoint leaf sets cannot repeat a signed leaf. -/

namespace Tridisk.Ray

open scoped BigOperators

def supportedLabels {n : ℕ} (S : Set (Leaf n)) (a : Leaf n → ℤ) : Prop :=
  ∀ s ∉ S, a s = 0

def supportedTerms {n : ℕ} (S : Set (Leaf n)) (ts : TermSeries n) : Prop :=
  ∀ t ∈ ts, supportedLabels S t.labels ∧ ∀ s, |t.labels s| ≤ 1

theorem supportedTerms_mono {n : ℕ} {S T : Set (Leaf n)} {ts : TermSeries n}
    (hST : S ⊆ T) (h : supportedTerms S ts) : supportedTerms T ts := by
  intro t ht
  exact ⟨fun s hs => (h t ht).1 s (fun hS => hs (hST hS)), (h t ht).2⟩

theorem supportedTerms_append {n : ℕ} {S : Set (Leaf n)} {as bs : TermSeries n}
    (ha : supportedTerms S as) (hb : supportedTerms S bs) : supportedTerms S (as ++ bs) :=
  fun t ht => (List.mem_append.mp ht).elim (ha t) (hb t)

theorem supportedTerms_scale {n : ℕ} {S : Set (Leaf n)} {ts : TermSeries n}
    (h : supportedTerms S ts) (c : ℂ) : supportedTerms S (scaleSeries c ts) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_scaleSeries.mp ht
  exact h u hu

theorem supportedTerms_flip {n : ℕ} {S : Set (Leaf n)} {ts : TermSeries n}
    (h : supportedTerms S ts) : supportedTerms S (flipSeries ts) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_flipSeries.mp ht
  have h₀ := h u hu
  refine ⟨?_, ?_⟩
  · intro s hs
    change -u.labels s = 0
    rw [h₀.1 s hs, neg_zero]
  · intro s
    change |-u.labels s| ≤ 1
    rw [abs_neg]
    exact h₀.2 s

theorem supportedTerms_multiply {n : ℕ} {S T : Set (Leaf n)} {as bs : TermSeries n}
    (hd : Disjoint S T) (ha : supportedTerms S as) (hb : supportedTerms T bs) :
    supportedTerms (S ∪ T) (multiplySeries as bs) := by
  intro t ht
  obtain ⟨a,ha',b,hb',rfl⟩ := mem_multiplySeries.mp ht
  have hA := ha a ha'
  have hB := hb b hb'
  refine ⟨?_, ?_⟩
  · intro s hs
    change a.labels s + b.labels s = 0
    rw [hA.1 s (fun h => hs (Or.inl h)), hB.1 s (fun h => hs (Or.inr h)), add_zero]
  · intro s
    change |a.labels s + b.labels s| ≤ 1
    by_cases hs : s ∈ S
    · have hnot : s ∉ T := Set.disjoint_left.mp hd hs
      rw [hB.1 s hnot, add_zero]
      exact hA.2 s
    · rw [hA.1 s hs, zero_add]
      exact hB.2 s

theorem termRow_supported {n : ℕ} {S T : Set (Leaf n)} {ab : TermSeries n × TermSeries n}
    {f : TermSeries n} (hd : Disjoint S T) (h₀ : supportedTerms S ab.1)
    (h₁ : supportedTerms S ab.2) (hf : supportedTerms T f) (r σ : ℝ) :
    supportedTerms (S ∪ T) (termRow r σ ab f).1 ∧
      supportedTerms (S ∪ T) (termRow r σ ab f).2 := by
  exact ⟨supportedTerms_append
      (supportedTerms_scale (supportedTerms_mono (fun _ hs => Or.inl hs) h₀) _)
      (supportedTerms_scale (supportedTerms_multiply hd h₁ (supportedTerms_flip hf)) _),
    supportedTerms_append
      (supportedTerms_scale (supportedTerms_multiply hd h₀ hf) _)
      (supportedTerms_scale (supportedTerms_mono (fun _ hs => Or.inl hs) h₁) _)⟩

theorem add_supported_eq_iff {n : ℕ} {S T : Set (Leaf n)} {a b c d : Leaf n → ℤ}
    (hST : Disjoint S T) (ha : supportedLabels S a) (hb : supportedLabels T b)
    (hc : supportedLabels S c) (hd : supportedLabels T d) :
    a + b = c + d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have hs := Set.disjoint_left.mp hST
    constructor
    · funext s
      by_cases hS : s ∈ S
      · have hT := hs hS
        have he := congrFun h s
        change a s + b s = c s + d s at he
        simpa only [hb s hT, hd s hT, add_zero] using he
      · rw [ha s hS, hc s hS]
    · funext s
      by_cases hS : s ∈ S
      · have hT := hs hS
        rw [hb s hT, hd s hT]
      · have he := congrFun h s
        change a s + b s = c s + d s at he
        simpa only [ha s hS, hc s hS, zero_add] using he
  · rintro ⟨rfl,rfl⟩
    rfl

theorem leafUnit_supported {n : ℕ} {S : Set (Leaf n)} {s : Leaf n} (hs : s ∈ S) :
    supportedLabels S (leafUnit s) := by
  intro t ht
  simp [leafUnit, show t ≠ s from fun h => ht (h.symm ▸ hs)]

theorem leafUnit_not_supported {n : ℕ} {S : Set (Leaf n)} {s : Leaf n} (hs : s ∉ S) :
    ¬ supportedLabels S (leafUnit s) := by
  intro h
  simpa [leafUnit] using h s hs

end Tridisk.Ray


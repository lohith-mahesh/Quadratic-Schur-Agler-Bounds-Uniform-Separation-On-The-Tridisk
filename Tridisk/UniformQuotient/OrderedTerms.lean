import Tridisk.UniformQuotient.TermRanges

/-! Ordered interval propagation through the child product. -/

namespace Tridisk.Ray

abbrev RangedSeries (n : ℕ) := ℤ × ℤ × TermSeries n

def orderedSeries {n : ℕ} (x y : RangedSeries n) : Prop := x.2.1 ≤ y.1

theorem fold_termRow_between {n : ℕ} (e : (Leaf n → ℤ) →+ ℤ) {r σ : ℝ}
    (l : List (RangedSeries n)) {a b upper : ℤ} {ab : TermSeries n × TermSeries n}
    (hab : a ≤ b) (hbU : b ≤ upper)
    (hord : l.Pairwise orderedSeries)
    (hlo : ∀ v ∈ l, b ≤ v.1)
    (hhi : ∀ v ∈ l, v.1 ≤ v.2.1 ∧ v.2.1 ≤ upper)
    (hv : ∀ v ∈ l, termBetween e v.1 v.2.1 v.2.2)
    (h₀ : termBetween e (a-b) 0 ab.1) (h₁ : termBetween e a b ab.2) :
    termBetween e a upper ((l.map (fun v => v.2.2)).foldl (termRow r σ) ab).2 := by
  induction l generalizing b ab with
  | nil =>
      intro t ht
      have h := h₁ t ht
      exact ⟨h.1,h.2.trans hbU⟩
  | cons v l ih =>
      rw [List.map_cons, List.foldl_cons]
      have hv₀ := hlo v (by simp)
      have hv₁ := hhi v (by simp)
      have hv₂ := hv v (by simp)
      have hh := termRow_between e (r:=r) (σ:=σ) hab hv₀ hv₁.1 h₀ h₁ hv₂
      obtain ⟨hnext,htail⟩ := List.pairwise_cons.mp hord
      exact ih (hab.trans (hv₀.trans hv₁.1)) hv₁.2 htail hnext
        (fun x hx => hhi x (by simp [hx])) (fun x hx => hv x (by simp [hx])) hh.1 hh.2

theorem combineChildren_between {n : ℕ} (e : (Leaf n → ℤ) →+ ℤ) {r σ : ℝ}
    (l : List (RangedSeries n)) {lower upper : ℤ} (hlu : lower ≤ upper)
    (hord : l.Pairwise orderedSeries) (hlo : ∀ v ∈ l, lower ≤ v.1)
    (hhi : ∀ v ∈ l, v.1 ≤ v.2.1 ∧ v.2.1 ≤ upper)
    (hv : ∀ v ∈ l, termBetween e v.1 v.2.1 v.2.2) :
    termBetween e lower upper (combineChildren r σ (l.map fun x => x.2.2)) := by
  apply fold_termRow_between e l (b:=lower) le_rfl hlu hord hlo hhi hv
  · intro t ht
    have he : t = ⟨1,0⟩ := by simpa [initialTerms] using ht
    subst t
    simp
  · simp [initialTerms, termBetween]

end Tridisk.Ray


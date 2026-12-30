import Tridisk.UniformQuotient.LabelledTerms

/-! The alternating product preserves the interval occupied by ordered children.
The first component tracks even signs; the second tracks odd signs. -/

namespace Tridisk.Ray

open scoped BigOperators

def termBetween {n : ℕ} (e : (Leaf n → ℤ) →+ ℤ) (a b : ℤ)
    (ts : TermSeries n) : Prop := ∀ t ∈ ts, a ≤ e t.labels ∧ e t.labels ≤ b

lemma mem_scaleSeries {n : ℕ} {a : ℂ} {t : LabelledTerm n} {ts : TermSeries n} :
    t ∈ scaleSeries a ts ↔ ∃ u ∈ ts, u.scale a = t := List.mem_map

lemma mem_flipSeries {n : ℕ} {t : LabelledTerm n} {ts : TermSeries n} :
    t ∈ flipSeries ts ↔ ∃ u ∈ ts, u.flip = t := List.mem_map

lemma mem_multiplySeries {n : ℕ} {t : LabelledTerm n} {as bs : TermSeries n} :
    t ∈ multiplySeries as bs ↔ ∃ a ∈ as, ∃ b ∈ bs, a.multiply b = t := by
  simp [multiplySeries, List.mem_flatMap]

/-- A child whose interval is to the right of all preceding intervals updates
the even and odd accumulation ranges. Applying this to the negated exponent
projection handles the descending coordinate order. -/
theorem termRow_between {n : ℕ} (e : (Leaf n → ℤ) →+ ℤ) {a b c d : ℤ}
    (_hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) {r σ : ℝ}
    {ab : TermSeries n × TermSeries n} {f : TermSeries n}
    (h₀ : termBetween e (a-b) 0 ab.1)
    (h₁ : termBetween e a b ab.2)
    (hf : termBetween e c d f) :
    termBetween e (a-d) 0 (termRow r σ ab f).1 ∧
      termBetween e a d (termRow r σ ab f).2 := by
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨u,hu,rfl⟩ := mem_scaleSeries.mp ht
      have hh := h₀ u hu
      change a - d ≤ e u.labels ∧ e u.labels ≤ 0
      omega
    · obtain ⟨u,hu,rfl⟩ := mem_scaleSeries.mp ht
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_multiplySeries.mp hu
      obtain ⟨z,hz,rfl⟩ := mem_flipSeries.mp hy
      have xx := h₁ x hx
      have zz := hf z hz
      change a - d ≤ e (x.labels + -z.labels) ∧ e (x.labels + -z.labels) ≤ 0
      rw [map_add, map_neg]
      omega
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨u,hu,rfl⟩ := mem_scaleSeries.mp ht
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_multiplySeries.mp hu
      have xx := h₀ x hx
      have yy := hf y hy
      change a ≤ e (x.labels + y.labels) ∧ e (x.labels + y.labels) ≤ d
      rw [map_add]
      omega
    · obtain ⟨u,hu,rfl⟩ := mem_scaleSeries.mp ht
      have hh := h₁ u hu
      change a ≤ e u.labels ∧ e u.labels ≤ d
      omega

def exponentProjection {n : ℕ} (j : Coordinate) : (Leaf n → ℤ) →+ ℤ where
  toFun a := labelledExponent a j
  map_zero' := by simp [labelledExponent]
  map_add' _ _ := labelledExponent_add _ _ _

def massProjection (n : ℕ) : (Leaf n → ℤ) →+ ℤ where
  toFun a := ∑ s, a s
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

theorem termRow_mass {n : ℕ} {r σ : ℝ} {ab : TermSeries n × TermSeries n} {f : TermSeries n}
    (h₀ : termBetween (massProjection n) 0 0 ab.1)
    (h₁ : termBetween (massProjection n) 1 1 ab.2)
    (hf : termBetween (massProjection n) 1 1 f) :
    termBetween (massProjection n) 0 0 (termRow r σ ab f).1 ∧
      termBetween (massProjection n) 1 1 (termRow r σ ab f).2 := by
  have h := termRow_between (massProjection n) (a:=1) (b:=1) (c:=1) (d:=1)
    le_rfl le_rfl le_rfl (r:=r) (σ:=σ) (ab:=ab) (f:=f)
  simpa using h (by simpa using h₀) h₁ hf

theorem combineChildren_mass {n : ℕ} (r σ : ℝ) (fs : List (TermSeries n))
    (hf : ∀ f ∈ fs, termBetween (massProjection n) 1 1 f) :
    termBetween (massProjection n) 1 1 (combineChildren r σ fs) := by
  have hc : ∀ ab : TermSeries n × TermSeries n,
      termBetween (massProjection n) 0 0 ab.1 → termBetween (massProjection n) 1 1 ab.2 →
      termBetween (massProjection n) 1 1 (fs.foldl (termRow r σ) ab).2 := by
    induction fs with
    | nil => intro ab _ h₁; exact h₁
    | cons f fs ih =>
        intro ab h₀ h₁
        have ha := termRow_mass (r:=r) (σ:=σ) h₀ h₁ (hf f (by simp))
        exact ih (fun g hg => hf g (by simp [hg])) _ ha.1 ha.2
  apply hc
  · intro t ht
    obtain rfl : t = ⟨1,0⟩ := by simpa [initialTerms] using ht
    simp
  · simp [initialTerms, termBetween]

end Tridisk.Ray


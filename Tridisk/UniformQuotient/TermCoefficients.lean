import Tridisk.UniformQuotient.TermSupport

/-! Exact coefficient accumulation in the formal signed leaf labels. -/

namespace Tridisk.Ray

noncomputable section

local instance {n : ℕ} : DecidableEq (Leaf n → ℤ) := Classical.decEq _

def labelledCoeff {n : ℕ} (as : TermSeries n) (k : Leaf n → ℤ) : ℂ :=
  (as.map (fun t => if t.labels = k then t.amplitude else 0)).sum

@[simp] theorem labelledCoeff_append {n : ℕ} (as bs : TermSeries n) (k : Leaf n → ℤ) :
    labelledCoeff (as ++ bs) k = labelledCoeff as k + labelledCoeff bs k := by
  simp [labelledCoeff]

theorem labelledCoeff_scale {n : ℕ} (as : TermSeries n) (k : Leaf n → ℤ) (c : ℂ) :
    labelledCoeff (scaleSeries c as) k = c * labelledCoeff as k := by
  classical
  simp only [labelledCoeff, scaleSeries, List.map_map, Function.comp_def, LabelledTerm.scale]
  simpa only [mul_ite, mul_zero] using
    (List.sum_map_mul_left (l:=as) (r:=c)
      (f:=fun t : LabelledTerm n => if t.labels = k then t.amplitude else 0))

theorem labelledCoeff_zero_of_unsupported {n : ℕ} {as : TermSeries n} {S : Set (Leaf n)}
    (h : supportedTerms S as) {k : Leaf n → ℤ} (hk : ¬ supportedLabels S k) :
    labelledCoeff as k = 0 := by
  classical
  have he : ∀ t ∈ as, (if t.labels = k then t.amplitude else 0) = (0 : ℂ) := by
    intro t ht
    rw [if_neg]
    intro he
    exact hk (he ▸ (h t ht).1)
  unfold labelledCoeff
  rw [List.map_congr_left he]
  simp

theorem labelledCoeff_zero_of_mass_one {n : ℕ} (as : TermSeries n)
    (h : termBetween (massProjection n) 1 1 as) : labelledCoeff as 0 = 0 := by
  classical
  have he : ∀ t ∈ as, (if t.labels = 0 then t.amplitude else 0) = (0 : ℂ) := by
    intro t ht
    rw [if_neg]
    intro he
    have hm := (h t ht).1
    rw [he, map_zero] at hm
    omega
  unfold labelledCoeff
  rw [List.map_congr_left he]
  simp

theorem labelledCoeff_multiply {n : ℕ} {S T : Set (Leaf n)} {as bs : TermSeries n}
    (hST : Disjoint S T) (ha : supportedTerms S as) (hb : supportedTerms T bs)
    {c d : Leaf n → ℤ} (hc : supportedLabels S c) (hd : supportedLabels T d) :
    labelledCoeff (multiplySeries as bs) (c + d) = labelledCoeff as c * labelledCoeff bs d := by
  classical
  induction as with
  | nil => simp [multiplySeries, labelledCoeff]
  | cons a as ih =>
      have ha₁ : supportedLabels S a.labels := (ha a (by simp)).1
      have ha₂ : supportedTerms S as := fun t ht => ha t (by simp [ht])
      rw [show multiplySeries (a :: as) bs =
        bs.map (LabelledTerm.multiply a) ++ multiplySeries as bs from rfl, labelledCoeff_append, ih ha₂]
      have hx :
          labelledCoeff (bs.map (LabelledTerm.multiply a)) (c+d) =
            (if a.labels = c then a.amplitude else 0) * labelledCoeff bs d := by
        unfold labelledCoeff
        rw [List.map_map]
        simp only [Function.comp_def, LabelledTerm.multiply]
        have hz (b : LabelledTerm n) (h : b ∈ bs) :
            (if a.labels + b.labels = c + d then a.amplitude * b.amplitude else 0) =
              (if a.labels = c then a.amplitude else 0) *
                (if b.labels = d then b.amplitude else 0) := by
          have hiff := add_supported_eq_iff hST ha₁ (hb b h).1 hc hd
          by_cases ha' : a.labels = c <;> by_cases hb' : b.labels = d <;> simp [ha', hb', hiff]
        rw [List.map_congr_left hz, List.sum_map_mul_left]
      rw [hx]
      simp [labelledCoeff, add_mul]

theorem termRow_coeff_zero {n : ℕ} {r σ : ℝ} {S T : Set (Leaf n)}
    {ab : TermSeries n × TermSeries n} {f : TermSeries n}
    (hST : Disjoint S T) (h₁ : supportedTerms S ab.2) (hf : supportedTerms T f)
    (hMass : termBetween (massProjection n) 1 1 ab.2) :
    labelledCoeff (termRow r σ ab f).1 0 = (r : ℂ) * labelledCoeff ab.1 0 := by
  have hs (S : Set (Leaf n)) : supportedLabels S 0 := fun _ _ => rfl
  have hm := labelledCoeff_multiply hST h₁ (supportedTerms_flip hf) (hs S) (hs T)
  simp only [add_zero] at hm
  simp only [termRow, labelledCoeff_append, labelledCoeff_scale, hm,
    labelledCoeff_zero_of_mass_one _ hMass, zero_mul, mul_zero, add_zero]

theorem termRow_coeff_leaf {n : ℕ} {r σ : ℝ} {S T : Set (Leaf n)}
    {ab : TermSeries n × TermSeries n} {f : TermSeries n}
    (hST : Disjoint S T) (h₀ : supportedTerms S ab.1) (hf : supportedTerms T f)
    (hMass : termBetween (massProjection n) 1 1 f) (s : Leaf n) :
    labelledCoeff (termRow r σ ab f).2 (leafUnit s) =
      (σ : ℂ) * (labelledCoeff ab.1 0 * labelledCoeff f (leafUnit s)) +
        (r : ℂ) * labelledCoeff ab.2 (leafUnit s) := by
  simp only [termRow, labelledCoeff_append, labelledCoeff_scale]
  congr 2
  have hs (S : Set (Leaf n)) : supportedLabels S 0 := fun _ _ => rfl
  by_cases ht : s ∈ T
  · have hm := labelledCoeff_multiply hST h₀ hf (hs S) (leafUnit_supported ht)
    simpa only [zero_add] using hm
  · rw [labelledCoeff_zero_of_unsupported hf (leafUnit_not_supported ht), mul_zero]
    by_cases hS : s ∈ S
    · have hm := labelledCoeff_multiply hST h₀ hf (leafUnit_supported hS) (hs T)
      simpa only [add_zero, labelledCoeff_zero_of_mass_one _ hMass, mul_zero] using hm
    · exact labelledCoeff_zero_of_unsupported (supportedTerms_multiply hST h₀ hf)
        (leafUnit_not_supported (fun h => h.elim hS ht))

end

end Tridisk.Ray


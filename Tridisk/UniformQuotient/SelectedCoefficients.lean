import Tridisk.UniformQuotient.TermCoefficients

/-! A selected leaf participates in exactly one child. The recurrence below
reconstructs the exact factor from the other diagonal entries of the product. -/

namespace Tridisk.Ray

noncomputable section

abbrev SupportedSeries (n : ℕ) := Set (Leaf n) × TermSeries n

def childDisjoint {n : ℕ} (s t : SupportedSeries n) : Prop := Disjoint s.1 t.1

theorem fold_selected_coeff {n : ℕ} {r σ : ℝ} (l : List (SupportedSeries n))
    (S : Set (Leaf n)) (ab : TermSeries n × TermSeries n) (s : Leaf n)
    (hPair : l.Pairwise childDisjoint) (hDisj : ∀ f ∈ l, Disjoint S f.1)
    (h₀ : supportedTerms S ab.1) (h₁ : supportedTerms S ab.2)
    (hMass₀ : termBetween (massProjection n) 0 0 ab.1)
    (hMass₁ : termBetween (massProjection n) 1 1 ab.2)
    (hSup : ∀ f ∈ l, supportedTerms f.1 f.2)
    (hMass : ∀ f ∈ l, termBetween (massProjection n) 1 1 f.2) :
    (r : ℂ) * labelledCoeff ((l.map Prod.snd).foldl (termRow r σ) ab).2 (leafUnit s) =
      (r : ℂ) ^ l.length * ((r : ℂ) * labelledCoeff ab.2 (leafUnit s) +
        (σ : ℂ) * labelledCoeff ab.1 0 * (l.map fun f => labelledCoeff f.2 (leafUnit s)).sum) := by
  induction l generalizing S ab with
  | nil => simp
  | cons f fs ih =>
      have hf := hSup f (by simp)
      have hm := hMass f (by simp)
      have hd := hDisj f (by simp)
      obtain ⟨hNext,hTail⟩ := List.pairwise_cons.mp hPair
      have h' (g : SupportedSeries n) (hg : g ∈ fs) : Disjoint (S ∪ f.1) g.1 :=
        Set.disjoint_union_left.mpr ⟨hDisj g (by simp [hg]), hNext g hg⟩
      have hs := termRow_supported hd h₀ h₁ hf r σ
      have hm' := termRow_mass (r:=r) (σ:=σ) hMass₀ hMass₁ hm
      simp only [List.map_cons, List.foldl_cons, List.length_cons]
      rw [ih (S ∪ f.1) _ hTail h' hs.1 hs.2 hm'.1 hm'.2
        (fun g hg => hSup g (by simp [hg])) (fun g hg => hMass g (by simp [hg])),
        termRow_coeff_leaf hd h₀ hf hm, termRow_coeff_zero hd h₁ hf hMass₁]
      simp only [pow_succ, List.sum_cons]
      ring

theorem combine_selected_coeff {n : ℕ} {r σ : ℝ} (hr : 0 < r) (l : List (SupportedSeries n))
    (hl : 0 < l.length) (s : Leaf n) (hPair : l.Pairwise childDisjoint)
    (hSup : ∀ f ∈ l, supportedTerms f.1 f.2)
    (hMass : ∀ f ∈ l, termBetween (massProjection n) 1 1 f.2) :
    labelledCoeff (combineChildren r σ (l.map Prod.snd)) (leafUnit s) =
      ((σ : ℂ) * (r : ℂ) ^ (l.length - 1)) *
        (l.map fun f => labelledCoeff f.2 (leafUnit s)).sum := by
  have hs (T : Set (Leaf n)) : supportedLabels T 0 := fun _ _ => rfl
  have h₀ : supportedTerms ∅ (initialTerms n).1 := by
    intro t ht
    obtain rfl : t = ⟨1,0⟩ := by simpa [initialTerms] using ht
    exact ⟨hs ∅, fun _ => by simp⟩
  have h₁ : supportedTerms ∅ (initialTerms n).2 := by simp [initialTerms, supportedTerms]
  have hm₀ : termBetween (massProjection n) 0 0 (initialTerms n).1 := by
    intro t ht
    obtain rfl : t = ⟨1,0⟩ := by simpa [initialTerms] using ht
    simp
  have hm₁ : termBetween (massProjection n) 1 1 (initialTerms n).2 := by simp [initialTerms, termBetween]
  have hmain := fold_selected_coeff (r:=r) (σ:=σ) l ∅ (initialTerms n) s hPair
    (fun _ _ => by simp) h₀ h₁ hm₀ hm₁ hSup hMass
  have hbase₀ : labelledCoeff (initialTerms n).1 0 = 1 := by simp [labelledCoeff, initialTerms]
  have hbase₁ : labelledCoeff (initialTerms n).2 (leafUnit s) = 0 := by simp [labelledCoeff, initialTerms]
  rw [hbase₀, hbase₁, mul_zero, zero_add, mul_one] at hmain
  unfold combineChildren
  apply mul_left_cancel₀ (show (r : ℂ) ≠ 0 from by exact_mod_cast hr.ne')
  rw [hmain, show l.length = l.length - 1 + 1 from by omega, pow_succ]
  have hk : l.length - 1 + 1 - 1 = l.length - 1 := by omega
  rw [hk]
  ring

end

end Tridisk.Ray


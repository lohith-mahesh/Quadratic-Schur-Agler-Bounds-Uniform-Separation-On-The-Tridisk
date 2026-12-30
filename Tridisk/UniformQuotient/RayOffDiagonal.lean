import Tridisk.UniformQuotient.CubeReflection

/-! A direct computation of the lower-left block. -/

namespace Tridisk.Ray

open scoped Matrix BigOperators

noncomputable def bridgeFactor (n : ℕ) (p q : Point) : ℝ :=
  decrement n / (Real.sqrt (weight n p) * Real.sqrt (weight n q))

private lemma bridge_after_left {n : ℕ} (hn : 0 < n) (p q r : Point) :
    (bridgeFactor n r q : ℂ) * weightFactor (weight n) p r = bridgeFactor n p q := by
  unfold bridgeFactor weightFactor
  rw [← Complex.ofReal_mul]
  congr 1
  have hp := (Real.sqrt_pos.mpr (weight_pos hn p)).ne'
  have hq := (Real.sqrt_pos.mpr (weight_pos hn q)).ne'
  have hr := (Real.sqrt_pos.mpr (weight_pos hn r)).ne'
  field_simp
  ring

private lemma bridge_after_right {n : ℕ} (hn : 0 < n) (p q r : Point) :
    weightFactor (weight n) q r * (bridgeFactor n p r : ℂ) = bridgeFactor n p q := by
  have h (p q : Point) : bridgeFactor n p q = bridgeFactor n q p := by
    simp only [bridgeFactor, mul_comm]
  rw [mul_comm, h p r, bridge_after_left hn, h q p]

private theorem extractor_mul {n : ℕ} (hn : 0 < n) (j : Coordinate) (p q : RayCube n) :
    (extractor n * translation (rayLimit n) (weight n) (pointUnit j)) q p =
      @ite _ (supportedAt (n := n) (step j (cubePoint p)) (cubePoint q)) (Classical.propDecidable _)
        (bridgeFactor n (cubePoint p) (cubePoint q) : ℂ) 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hstep : ∀ i, step j (cubePoint p) i ≤ rayLimit n
  · let r : RayCube n := cubeOfPoint (step j (cubePoint p)) hstep
    rw [Finset.sum_eq_single r]
    · change extractor n q r * translation (rayLimit n) (weight n) (pointUnit j) r p = _
      simp only [translation, r, cubePoint_cubeOfPoint, step_eq_add_pointUnit, if_pos rfl]
      unfold extractor
      rw [← step_eq_add_pointUnit]
      by_cases h : supportedAt (n := n) (step j (cubePoint p)) (cubePoint q)
      · simp only [cubePoint_cubeOfPoint, if_true, if_pos h]
        exact bridge_after_left hn _ _ _
      · simp [h]
    · intro u _ hu
      have he : cubePoint u ≠ step j (cubePoint p) := fun he => hu (cubePoint_injective he)
      simp [translation, ← step_eq_add_pointUnit, he]
    · simp
  · have h₀ : ¬ supportedAt (n := n) (step j (cubePoint p)) (cubePoint q) := by
      rintro ⟨s, hs, _⟩
      apply hstep
      intro i
      have hi := congrFun hs i
      change step j (cubePoint p) i + cubePoint q i = exponent s i at hi
      exact (Nat.le.intro hi).trans (exponent_le_rayLimit s i)
    rw [if_neg h₀]
    apply Finset.sum_eq_zero
    intro r _
    have h₁ : cubePoint r ≠ step j (cubePoint p) := fun hr =>
      hstep (fun i => by rw [← hr]; exact cubePoint_le r i)
    simp [translation, ← step_eq_add_pointUnit, h₁]

private theorem transpose_mul_extractor {n : ℕ} (hn : 0 < n) (j : Coordinate) (p q : RayCube n) :
    ((translation (rayLimit n) (weight n) (pointUnit j))ᵀ * extractor n) q p =
      @ite _ (supportedAt (n := n) (cubePoint p) (step j (cubePoint q))) (Classical.propDecidable _)
        (bridgeFactor n (cubePoint p) (cubePoint q) : ℂ) 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hstep : ∀ i, step j (cubePoint q) i ≤ rayLimit n
  · let r : RayCube n := cubeOfPoint (step j (cubePoint q)) hstep
    rw [Finset.sum_eq_single r]
    · change translation (rayLimit n) (weight n) (pointUnit j) r q * extractor n r p = _
      simp only [translation, r, cubePoint_cubeOfPoint, step_eq_add_pointUnit, if_pos rfl]
      unfold extractor
      rw [← step_eq_add_pointUnit]
      by_cases h : supportedAt (n := n) (cubePoint p) (step j (cubePoint q))
      · simp only [cubePoint_cubeOfPoint, if_true, if_pos h]
        exact bridge_after_right hn _ _ _
      · simp [h]
    · intro u _ hu
      have he : cubePoint u ≠ step j (cubePoint q) := fun he => hu (cubePoint_injective he)
      simp [translation, ← step_eq_add_pointUnit, he]
    · simp
  · have h₀ : ¬ supportedAt (n := n) (cubePoint p) (step j (cubePoint q)) := by
      rintro ⟨s, hs, _⟩
      apply hstep
      intro i
      have hi := congrFun hs i
      change cubePoint p i + step j (cubePoint q) i = exponent s i at hi
      have h : step j (cubePoint q) i ≤ exponent s i := by omega
      exact h.trans (exponent_le_rayLimit s i)
    rw [if_neg h₀]
    apply Finset.sum_eq_zero
    intro r _
    have h₁ : cubePoint r ≠ step j (cubePoint q) := fun hr =>
      hstep (fun i => by rw [← hr]; exact cubePoint_le r i)
    simp [translation, ← step_eq_add_pointUnit, h₁]

private theorem step_add_comm (p q : Point) (j : Coordinate) : step j p + q = p + step j q := by
  simp only [step_eq_add_pointUnit]
  abel

theorem majority_mono {n : ℕ} {s : Leaf n} {p q : Point} (h : ∀ i, p i ≤ q i) :
    majority s p → majority s q := by
  rintro ⟨i,j,hij,hi,hj⟩
  exact ⟨i,j,hij, hi.trans_le (h i), hj.trans_le (h j)⟩

theorem rayMatrix_offDiagonal {n : ℕ} (hn : 0 < n) (j : Coordinate) (p q : RayCube n) :
    rayMatrix n (pointUnit j) (Sum.inr q) (Sum.inl p) =
      @ite _ (marked (n := n) j (cubePoint p) ∧ q = reflectMarked j p) (Classical.propDecidable _)
        (bridgeFactor n (cubePoint p) (cubePoint q) : ℂ) 0 := by
  classical
  rw [rayMatrix, Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, extractor_mul hn,
    transpose_mul_extractor hn]
  let pp := cubePoint p
  let qq := cubePoint q
  have hstep : ∀ i, pp i ≤ step j pp i := fun i => by simp [step]
  have hback : supportedAt (n := n) pp (step j qq) →
      supportedAt (n := n) (step j pp) qq := by
    rintro ⟨s, hs, hm⟩
    exact ⟨s, (step_add_comm pp qq j).trans hs, majority_mono hstep hm⟩
  have hmarked :
      (marked (n := n) j pp ∧ q = reflectMarked j p) ↔
      (supportedAt (n := n) (step j pp) qq ∧ ¬ supportedAt (n := n) pp (step j qq)) := by
    constructor
    · rintro ⟨⟨s,k,hs⟩, rfl⟩
      have hh := (markedBy_iff_majority s j pp).mp ⟨k,hs⟩
      have he : step j pp + cubePoint (reflectMarked j p) = exponent s := by
        rw [reflectMarked_of_markedBy hs]
        exact funext (fun i => (add_comm _ _).trans (reflectedPoint_add_step hh.1 i))
      refine ⟨⟨s, he, hh.2.2⟩, ?_⟩
      rintro ⟨t, ht, hm⟩
      have hst := exponent_injective (he.symm.trans ((step_add_comm _ _ _).trans ht))
      subst t
      exact hh.2.1 hm
    · rintro ⟨⟨s, hs, hm⟩, hno⟩
      have hin : inBox s (step j pp) := by
        intro i
        have hi := congrFun hs i
        change step j pp i + qq i = exponent s i at hi
        omega
      have hnom : ¬ majority s pp := fun h => hno ⟨s, (step_add_comm _ _ _).symm.trans hs, h⟩
      obtain ⟨k,hk⟩ := (markedBy_iff_majority s j pp).mpr ⟨hin, hnom, hm⟩
      refine ⟨⟨s,k,hk⟩, cubePoint_injective ?_⟩
      rw [reflectMarked_of_markedBy hk]
      funext i
      have hi := congrFun hs i
      change step j pp i + qq i = exponent s i at hi
      unfold reflectedPoint
      change qq i = exponent s i - step j pp i
      omega
  change (if supportedAt (n := n) (step j pp) qq then (bridgeFactor n pp qq : ℂ) else 0) -
      (if supportedAt (n := n) pp (step j qq) then (bridgeFactor n pp qq : ℂ) else 0) = _
  rw [hmarked]
  by_cases hf : supportedAt (n := n) pp (step j qq)
  · simp [hf, hback hf]
  · by_cases hu : supportedAt (n := n) (step j pp) qq <;> simp [hf, hu, pp, qq]

end Tridisk.Ray


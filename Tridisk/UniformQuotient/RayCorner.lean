import Tridisk.UniformQuotient.CubeTranslations
import Tridisk.UniformQuotient.EdgePotential
import Mathlib.Data.Matrix.Block

/-! Algebraic coefficient extraction at the corner of the doubled finite cube. -/

namespace Tridisk.Ray

open scoped Matrix BigOperators

abbrev RayCube (n : ℕ) := Cube (rayLimit n)

abbrev RayIndex (n : ℕ) := RayCube n ⊕ RayCube n

abbrev rayCubeZero (n : ℕ) : RayCube n := fun _ => 0

@[simp] theorem cubePoint_rayCubeZero (n : ℕ) : cubePoint (rayCubeZero n) = 0 := rfl

def supportedAt {n : ℕ} (p q : Point) : Prop :=
  ∃ s : Leaf n, p + q = exponent s ∧ majority s p

noncomputable def extractor (n : ℕ) : Matrix (RayCube n) (RayCube n) ℂ :=
  fun q p => @ite _ (supportedAt (n := n) (cubePoint p) (cubePoint q))
    (Classical.propDecidable _) ((((decrement n) /
      (Real.sqrt (weight n (cubePoint p)) * Real.sqrt (weight n (cubePoint q))) : ℝ)) : ℂ) 0

theorem weight_pos {n : ℕ} (hn : 0 < n) (p : Point) : 0 < weight n p :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_weight hn p)

theorem exponent_injective {n : ℕ} : Function.Injective (exponent (n := n)) := by
  intro s t h
  have h0 := congrFun h (0 : Coordinate)
  apply height_injective (0 : Coordinate)
  unfold exponent at h0
  omega

theorem majority_at_exponent {n : ℕ} (s : Leaf n) : majority s (exponent s) := by
  refine ⟨0, 1, by decide, ?_, ?_⟩ <;>
    simp only [exceed, exponent] <;> omega

theorem extractor_column_zero (n : ℕ) (q : RayCube n) :
    extractor n q (rayCubeZero n) = 0 := by
  unfold extractor
  rw [if_neg]
  rintro ⟨s, _, i, _, _, hi, _⟩
  change height i s < 0 at hi
  omega

theorem extractor_row_zero (n : ℕ) (q : RayCube n) :
    extractor n (rayCubeZero n) q = if (∃ s : Leaf n, cubePoint q = exponent s)
      then ((decrement n / Real.sqrt (weight n (cubePoint q)) : ℝ) : ℂ) else 0 := by
  classical
  have hiff : supportedAt (n := n) (cubePoint q) 0 ↔ ∃ s : Leaf n, cubePoint q = exponent s := by
    constructor
    · rintro ⟨s, hs, _⟩
      exact ⟨s, by simpa using hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, by simpa using hs, by simpa only [hs] using majority_at_exponent s⟩
  have hwz : weight n (0 : Point) = 1 := weight_zero n
  simp only [extractor, cubePoint_rayCubeZero, hiff, hwz, Real.sqrt_one, mul_one]

noncomputable def rayMatrix (n : ℕ) (μ : Point) : Matrix (RayIndex n) (RayIndex n) ℂ :=
  let A := translation (rayLimit n) (weight n) μ
  let G := extractor n
  Matrix.fromBlocks A 0 (G * A - Aᵀ * G) Aᵀ

theorem rayMatrix_zero {n : ℕ} (hn : 0 < n) : rayMatrix n 0 = 1 := by
  simp [rayMatrix, translation_zero (weight_pos hn), Matrix.fromBlocks_one]

theorem rayMatrix_mul {n : ℕ} (hn : 0 < n) (μ ν : Point) :
    rayMatrix n μ * rayMatrix n ν = rayMatrix n (μ + ν) := by
  let A := translation (rayLimit n) (weight n) μ
  let B := translation (rayLimit n) (weight n) ν
  let G := extractor n
  have hAB : A * B = translation (rayLimit n) (weight n) (μ + ν) :=
    translation_mul (weight_pos hn) μ ν
  have hBA : B * A = A * B := (translation_commute (weight_pos hn) μ ν).eq.symm
  have hT : (A * B)ᵀ = Aᵀ * Bᵀ := by
    rw [← hBA, Matrix.transpose_mul]
  unfold rayMatrix
  rw [← hAB]
  change Matrix.fromBlocks A 0 (G * A - Aᵀ * G) Aᵀ *
      Matrix.fromBlocks B 0 (G * B - Bᵀ * G) Bᵀ =
    Matrix.fromBlocks (A * B) 0 (G * (A * B) - (A * B)ᵀ * G) (A * B)ᵀ
  rw [Matrix.fromBlocks_multiply, hT]
  simp only [zero_mul, mul_zero, add_zero, zero_add]
  noncomm_ring

theorem rayMatrix_eq_zero_of_sum_large {n : ℕ} (μ : Point)
    (hlarge : 3 * rayLimit n < ∑ i, μ i) : rayMatrix n μ = 0 := by
  simp [rayMatrix, translation_eq_zero_of_sum_large μ hlarge, Matrix.fromBlocks_zero]

/-- The distinguished corner is exactly the decrement at the selected monomials. -/
theorem rayMatrix_corner {n : ℕ} (hn : 0 < n) (μ : Point) :
    rayMatrix n μ (Sum.inr (rayCubeZero n)) (Sum.inl (rayCubeZero n)) =
      @ite _ (∃ s : Leaf n, μ = exponent s) (Classical.propDecidable _) (decrement n : ℂ) 0 := by
  classical
  unfold rayMatrix
  rw [Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hz : (∑ j : RayCube n, (translation (rayLimit n) (weight n) μ)ᵀ (rayCubeZero n) j *
        extractor n j (rayCubeZero n)) = 0 := by simp [extractor_column_zero]
  rw [hz, sub_zero]
  by_cases h : ∃ s : Leaf n, μ = exponent s
  · obtain ⟨s, hs⟩ := h
    let r : RayCube n := cubeOfPoint (exponent s) (exponent_le_rayLimit s)
    have hr : cubePoint r = μ := hs.symm
    rw [if_pos ⟨s, hs⟩, Finset.sum_eq_single r]
    · have hroot := (Real.sqrt_pos.mpr (weight_pos hn μ)).ne'
      have hwz : weight n (0 : Point) = 1 := weight_zero n
      rw [extractor_row_zero, if_pos ⟨s,rfl⟩]
      simp only [translation, cubePoint_rayCubeZero, zero_add, hr, if_pos, weightFactor,
        hwz, Real.sqrt_one, div_one, ← Complex.ofReal_mul]
      apply congrArg Complex.ofReal
      field_simp [hroot]
    · intro q _ hqr
      have hq : cubePoint q ≠ μ := fun he => hqr (cubePoint_injective (he.trans hr.symm))
      simp [translation, hq]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro q _
    by_cases hq : cubePoint q = μ
    · have hne : ¬ ∃ s : Leaf n, cubePoint q = exponent s :=
        fun ⟨s, hs⟩ => h ⟨s, hq.symm.trans hs⟩
      simp [extractor_row_zero, hne]
    · simp [translation, hq]

end Tridisk.Ray


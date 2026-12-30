import Tridisk.UniformQuotient.RayOffDiagonal
import Tridisk.UniformQuotient.PairedEnergy
import Tridisk.Foundations.Norms
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The doubled cube yields a genuinely contractive commuting triple. -/

namespace Tridisk.Ray

open scoped Matrix BigOperators

abbrev RaySpace (n : ℕ) := EuclideanSpace ℂ (RayIndex n)

private theorem edgeFactor_bounds {n : ℕ} (hn : 0 < n) (j : Coordinate) (p : RayCube n) :
    0 ≤ edgeFactor (weight n) j p ∧ edgeFactor (weight n) j p ≤ 1 := by
  by_cases h : cubePoint p j < rayLimit n
  · rw [edgeFactor, if_pos h]
    have hpos := Real.sqrt_pos.mpr (weight_pos hn (cubePoint p))
    constructor
    · positivity
    · apply (div_le_iff₀ hpos).mpr
      simp only [one_mul]
      exact Real.sqrt_le_sqrt (weight_antitone (fun i => by simp [step]))
  · simp [edgeFactor, h]

private theorem edgeFactor_sq {n : ℕ} (hn : 0 < n) {j : Coordinate} {p : RayCube n}
    (h : cubePoint p j < rayLimit n) :
    edgeFactor (weight n) j p ^ 2 = weight n (step j (cubePoint p)) / weight n (cubePoint p) := by
  rw [edgeFactor, if_pos h, div_pow, Real.sq_sqrt (weight_pos hn _).le,
    Real.sq_sqrt (weight_pos hn _).le]

private theorem determinant_gap {n : ℕ} (hn : 0 < n) {j : Coordinate} {p : RayCube n}
    (hp : marked (n := n) j (cubePoint p)) :
    let q := reflectMarked j p
    let a := edgeFactor (weight n) j p
    let b := edgeFactor (weight n) j q
    let c := bridgeFactor n (cubePoint p) (cubePoint q)
    b ^ 2 < 1 ∧ c ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2) := by
  obtain ⟨s,k,hs⟩ := hp
  let q := reflectMarked j p
  have hq : cubePoint q = reflectedPoint s (cubePoint p) j := reflectMarked_of_markedBy hs
  obtain ⟨l,hl⟩ := markedBy_reflected hs
  rw [← hq] at hl
  intro q' a b c
  change edgeFactor (weight n) j q ^ 2 < 1 ∧ bridgeFactor n (cubePoint p) (cubePoint q) ^ 2 ≤
    (1 - edgeFactor (weight n) j p ^ 2) * (1 - edgeFactor (weight n) j q ^ 2)
  rw [edgeFactor_sq hn (markedBy_before_boundary hs), edgeFactor_sq hn (markedBy_before_boundary hl)]
  have hg₁ := weight_gap hn ⟨s,k,hs⟩
  have hg₂ := weight_gap hn ⟨s,l,hl⟩
  have hδ := decrement_pos hn
  have hw₁ := weight_pos hn (cubePoint p)
  have hw₂ := weight_pos hn (cubePoint q)
  constructor
  · exact (div_lt_one hw₂).mpr (by linarith)
  · have hm : decrement n ^ 2 ≤
      (weight n (cubePoint p) - weight n (step j (cubePoint p))) *
      (weight n (cubePoint q) - weight n (step j (cubePoint q))) := by
      simpa only [pow_two] using mul_le_mul hg₁ hg₂ hδ.le (hδ.le.trans hg₁)
    rw [bridgeFactor, div_pow, mul_pow, Real.sq_sqrt hw₁.le, Real.sq_sqrt hw₂.le]
    have hf₁ : 1 - weight n (step j (cubePoint p)) / weight n (cubePoint p) =
          (weight n (cubePoint p) - weight n (step j (cubePoint p))) / weight n (cubePoint p) := by
      field_simp
    have hf₂ : 1 - weight n (step j (cubePoint q)) / weight n (cubePoint q) =
          (weight n (cubePoint q) - weight n (step j (cubePoint q))) / weight n (cubePoint q) := by
      field_simp
    rw [hf₁, hf₂, div_mul_div_comm]
    exact div_le_div_of_nonneg_right hm (by positivity)

noncomputable def rayOperator (n : ℕ) (μ : Point) : Operator (RaySpace n) :=
  (rayMatrix n μ).toEuclideanLin.toContinuousLinearMap

theorem rayOperator_mul {n : ℕ} (hn : 0 < n) (μ ν : Point) :
    rayOperator n μ * rayOperator n ν = rayOperator n (μ + ν) := by
  ext x i
  change (rayMatrix n μ).toEuclideanLin ((rayMatrix n ν).toEuclideanLin x) i =
    (rayMatrix n (μ + ν)).toEuclideanLin x i
  rw [← rayMatrix_mul hn]
  simp only [Matrix.toEuclideanLin_apply]
  exact congrFun (Matrix.mulVec_mulVec (fun k => x k) (rayMatrix n μ) (rayMatrix n ν)) i

theorem rayOperator_zero {n : ℕ} (hn : 0 < n) : rayOperator n 0 = 1 := by
  ext x
  simp [rayOperator, rayMatrix_zero hn, Matrix.toEuclideanLin_apply]

theorem rayOperator_eq_zero_of_sum_large {n : ℕ} {μ : Point}
    (h : 3 * rayLimit n < ∑ j, μ j) : rayOperator n μ = 0 := by
  ext x
  simp [rayOperator, rayMatrix_eq_zero_of_sum_large _ h, Matrix.toEuclideanLin_apply]

theorem rayOperator_pointUnit_bound {n : ℕ} (hn : 0 < n) (j : Coordinate) :
    ‖rayOperator n (pointUnit j)‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [one_mul]
  let y := rayOperator n (pointUnit j) x
  change ‖y‖ ≤ ‖x‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  let u : Equiv.Perm (RayCube n) := cycleStep j
  let r : Equiv.Perm (RayCube n) := reflectionPerm j
  let a (p : RayCube n) := edgeFactor (weight n) j p
  let b (p : RayCube n) := a (r p)
  let c (p : RayCube n) := if marked (n := n) j (cubePoint p) then
    bridgeFactor n (cubePoint p) (cubePoint (r p)) else 0
  apply paired_energy u r (r.trans u) a b c
  · exact edgeFactor_bounds hn j
  · exact fun p => edgeFactor_bounds hn j (r p)
  · intro p
    simp only [c]
    split
    · unfold bridgeFactor
      exact div_nonneg (decrement_pos hn).le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · exact le_rfl
  · intro p hp
    by_cases hm : marked (n := n) j (cubePoint p)
    · simp only [c, if_pos hm]
      exact determinant_gap hn hm
    · simp [c, hm] at hp
  · intro p
    have hp : ∀ i, u p = u i ↔ p = i := fun _ => u.injective.eq_iff
    change (rayMatrix n (pointUnit j)).toEuclideanLin x (Sum.inl (u p)) = _
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      rayMatrix, translation_pointUnit_apply, hp, u, a]
  · intro p
    change (∑ k : RayIndex n, rayMatrix n (pointUnit j) (Sum.inr (r p)) k * x k) = _
    rw [Fintype.sum_sum_type]
    have hI (i : RayCube n) : r p = reflectMarked j i ↔ i = p := by
      change r p = r i ↔ i = p
      rw [r.injective.eq_iff, eq_comm]
    have ho (i : RayCube n) : rayMatrix n (pointUnit j) (Sum.inr (r p)) (Sum.inr i) =
        if i = u (r p) then (b p : ℂ) else 0 := by
      simp [rayMatrix, translation_pointUnit_apply, u, b, a]
    simp only [rayMatrix_offDiagonal hn, hI, ho, ite_mul, zero_mul]
    by_cases hm : marked (n := n) j (cubePoint p)
    · have hs (i : RayCube n) :
          (marked (n := n) j (cubePoint i) ∧ i = p) ↔ i = p :=
        ⟨And.right, fun h => h.symm ▸ ⟨hm,rfl⟩⟩
      simp [c, hm, hs, r, Equiv.trans_apply]
    · have hs (i : RayCube n) : ¬ (marked (n := n) j (cubePoint i) ∧ i = p) := by
        rintro ⟨hi,rfl⟩
        exact hm hi
      simp [c, hm, hs, Equiv.trans_apply]

noncomputable def rayTuple {n : ℕ} (hn : 0 < n) : ContractionTuple 3 (RaySpace n) where
  operator j := rayOperator n (pointUnit j)
  contractive := rayOperator_pointUnit_bound hn
  commutes i j := by
    show rayOperator n (pointUnit i) * rayOperator n (pointUnit j) =
      rayOperator n (pointUnit j) * rayOperator n (pointUnit i)
    rw [rayOperator_mul hn, rayOperator_mul hn]
    exact congrArg (rayOperator n) (add_comm (pointUnit i) (pointUnit j))

end Tridisk.Ray


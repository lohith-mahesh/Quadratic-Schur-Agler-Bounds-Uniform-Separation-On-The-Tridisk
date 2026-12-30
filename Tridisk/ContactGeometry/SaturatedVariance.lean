import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted variance for saturated linear faces

A single variance identity bounds both the input and the output of the centered
quadratic evaluation, including when some of the weights are zero.
-/

namespace Tridisk.ContactGeometry

open Matrix Complex
open scoped BigOperators InnerProductSpace Matrix.L2OpNorm ComplexConjugate

noncomputable section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def weightedMean (w : ι → ℝ) (X : ι → E) : E :=
  ∑ i, (w i : ℂ) • X i

def weightedCenter (w : ι → ℝ) (X : ι → E) (i : ι) : E :=
  (Real.sqrt (w i) : ℂ) • (X i - weightedMean w X)

omit [DecidableEq ι] in
theorem weightedCenter_sum_norm_sq (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (X : ι → E) :
    ∑ i, ‖weightedCenter w X i‖ ^ 2 =
      (∑ i, w i * ‖X i‖ ^ 2) - ‖weightedMean w X‖ ^ 2 := by
  let m := weightedMean w X
  have hin : (∑ i, w i * (⟪X i, m⟫_ℂ).re) = ‖m‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (∑ i, w i * (⟪X i, m⟫_ℂ).re) =
      (⟪∑ i, (w i : ℂ) • X i, m⟫_ℂ).re
    simp only [sum_inner, Complex.re_sum, inner_smul_left,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hsingle (i : ι) : ‖weightedCenter w X i‖ ^ 2 =
      w i * (‖X i‖ ^ 2 - 2 * (⟪X i, m⟫_ℂ).re + ‖m‖ ^ 2) := by
    simp only [weightedCenter, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw i)]
    rw [norm_sub_sq (𝕜 := ℂ)]
    rfl
  have hsplit (i : ι) : w i * (‖X i‖ ^ 2 - 2 * (⟪X i, m⟫_ℂ).re + ‖m‖ ^ 2) =
      w i * ‖X i‖ ^ 2 - 2 * (w i * (⟪X i, m⟫_ℂ).re) + w i * ‖m‖ ^ 2 := by ring
  simp_rw [hsingle, hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hin, hsum, one_mul]
  change (∑ i, w i * ‖X i‖ ^ 2) - 2 * ‖m‖ ^ 2 + ‖m‖ ^ 2 =
    (∑ i, w i * ‖X i‖ ^ 2) - ‖m‖ ^ 2
  ring

omit [DecidableEq ι] in
private theorem centeredVariance_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (X : ι → E) (hX : ∀ i, ‖X i‖ ≤ 1) :
    (∑ i, ‖weightedCenter w X i‖ ^ 2) ≤ 1 - ‖weightedMean w X‖ ^ 2 := by
  rw [weightedCenter_sum_norm_sq w hw hsum]
  apply sub_le_sub_right
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ w i * 1 ^ 2 := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (hX i)) (hw i)
    _ = _ := by ring

private theorem matrixHilbert_sum_norm_sq_le [FiniteDimensional ℂ E]
    (A : Matrix ι ι ℂ) (X : ι → E) :
    (∑ i, ‖∑ j, (A i j) • X j‖ ^ 2) ≤ ‖A‖ ^ 2 * ∑ j, ‖X j‖ ^ 2 := by
  let basis := stdOrthonormalBasis ℂ E
  let coords (k : Fin (Module.finrank ℂ E)) : EuclideanSpace ℂ ι :=
    fun j => basis.repr (X j) k
  have heq (i : ι) (k : Fin (Module.finrank ℂ E)) :
      basis.repr (∑ j, (A i j) • X j) k = (A *ᵥ coords k) i := by
    rw [map_sum]
    let evalk : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →ₗ[ℂ] ℂ :=
      { toFun := fun v => v k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change evalk (∑ j, basis.repr (A i j • X j)) = _
    rw [map_sum]
    simp [coords, Matrix.mulVec, dotProduct, evalk, PiLp.smul_apply, smul_eq_mul]
  have h (k : Fin (Module.finrank ℂ E)) :
      ∑ i, ‖(A *ᵥ coords k) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖coords k i‖ ^ 2 := by
    have hn := Matrix.l2_opNorm_mulVec A (coords k)
    have hk := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
    simpa only [PiLp.norm_sq_eq_of_L2, mul_pow] using hk
  have hb (v : E) : ‖v‖ ^ 2 = ∑ k, ‖basis.repr v k‖ ^ 2 := by
    rw [← basis.repr.norm_map v, PiLp.norm_sq_eq_of_L2]
  simp only [hb, heq]
  calc
    _ = ∑ k, ∑ i, ‖(A *ᵥ coords k) i‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ k, ‖A‖ ^ 2 * ∑ i, ‖coords k i‖ ^ 2 := Finset.sum_le_sum (fun k _ => h k)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

private theorem matrixHilbert_inner_le [FiniteDimensional ℂ E]
    (A : Matrix ι ι ℂ) (X Y : ι → E) :
    ‖∑ i, ∑ j, A i j * ⟪Y i, X j⟫_ℂ‖ ≤
      ‖A‖ * ((∑ i, ‖X i‖ ^ 2) + (∑ i, ‖Y i‖ ^ 2)) / 2 := by
  let U : PiLp 2 (fun _ : ι => E) := Y
  let V : PiLp 2 (fun _ : ι => E) := X
  let W : PiLp 2 (fun _ : ι => E) := fun i => ∑ j, A i j • X j
  have he : (∑ i, ∑ j, A i j * ⟪Y i, X j⟫_ℂ) = ⟪U, W⟫_ℂ := by
    simp [PiLp.inner_apply, U, W, inner_sum, inner_smul_right, smul_eq_mul]
  have hn : ‖W‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖V‖ ^ 2 := by
    simpa [PiLp.norm_sq_eq_of_L2, W, V] using matrixHilbert_sum_norm_sq_le A X
  have hW : ‖W‖ ≤ ‖A‖ * ‖V‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rwa [mul_pow]
  have hm : ‖U‖ * ‖V‖ ≤ (‖V‖ ^ 2 + ‖U‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖U‖ - ‖V‖)]
  rw [he]
  calc
    _ ≤ ‖U‖ * ‖W‖ := norm_inner_le_norm _ _
    _ ≤ ‖U‖ * (‖A‖ * ‖V‖) := mul_le_mul_of_nonneg_left hW (norm_nonneg _)
    _ = ‖A‖ * (‖U‖ * ‖V‖) := by ring
    _ ≤ ‖A‖ * ((‖V‖ ^ 2 + ‖U‖ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    _ = _ := by rw [mul_div_assoc, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]

/-- The matrix of a centered quadratic is bounded between the weighted input
and output variances. The families can be the values of contractions and their
adjoints on the two unit vectors of a corner. -/
theorem weightedCenter_quadratic_corner_le [FiniteDimensional ℂ E]
    (A : Matrix ι ι ℂ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (X Y : ι → E) (hX : ∀ i, ‖X i‖ ≤ 1) (hY : ∀ i, ‖Y i‖ ≤ 1) :
    ‖∑ i, ∑ j, A i j * ⟪weightedCenter w Y i, weightedCenter w X j⟫_ℂ‖ ≤
      ‖A‖ * (1 - (‖weightedMean w X‖ ^ 2 + ‖weightedMean w Y‖ ^ 2) / 2) := by
  refine (matrixHilbert_inner_le A _ _).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  linarith [centeredVariance_le w hw hsum X hX, centeredVariance_le w hw hsum Y hY]

/-- The one-variable optimization from the two-sided defect bound. -/
theorem saturated_corner_arithmetic {a b : ℝ} {L Q : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hLx : ‖L‖ ≤ a) (hLy : ‖L‖ ≤ b)
    (hQ : ‖Q‖ ≤ (19 / 20) * (1 - (a ^ 2 + b ^ 2) / 2)) :
    ‖L + Q‖ ≤ 461 / 380 := by
  let t := Real.sqrt ((a ^ 2 + b ^ 2) / 2)
  have ht : t ^ 2 = (a ^ 2 + b ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have hL : ‖L‖ ≤ t := by
    apply Real.le_sqrt_of_sq_le
    have h1 := (sq_le_sq₀ (norm_nonneg L) ha).mpr hLx
    have h2 := (sq_le_sq₀ (norm_nonneg L) hb).mpr hLy
    linarith
  calc
    _ ≤ ‖L‖ + ‖Q‖ := norm_add_le _ _
    _ ≤ t + (19 / 20) * (1 - t ^ 2) := by rw [ht]; linarith
    _ ≤ _ := by nlinarith [sq_nonneg (t - 10 / 19)]

end

end Tridisk.ContactGeometry

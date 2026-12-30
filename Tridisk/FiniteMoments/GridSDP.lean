import Tridisk.FiniteMoments.GridDiagonalBasis
import Tridisk.FiniteMoments.GridOrbit
import Tridisk.Foundations.EvaluationHom
import Mathlib.LinearAlgebra.DFinsupp

/-! # The single Gram SDP for the spectral-grid norm -/

namespace Tridisk.FiniteMoments.Grid

open Matrix
open scoped Matrix ENNReal InnerProductSpace ComplexOrder

variable {m : ℕ} [NeZero m]

/-- Unit-normalized Gram metrics in the joint diagonal basis. -/
structure GridFeasible (r : ℝ) (G : Matrix (Box m) (Box m) ℂ) : Prop where
  psd : G.PosSemidef
  unit : energy G 1 = 1
  contractive : ∀ i x, energy G (diagonalOperator r i x) ≤ energy G x

noncomputable def gridValue (r : ℝ) (p : Polynomial 3) : Box m → ℂ :=
  fun χ => MvPolynomial.eval (fun i => gridEigenvalue r (χ i)) p

noncomputable def gridSDP (r : ℝ) (p : Polynomial 3) : ℝ≥0∞ :=
  ⨆ G : {G : Matrix (Box m) (Box m) ℂ // GridFeasible r G},
    ENNReal.ofReal (Real.sqrt (energy G.val (gridValue r p)))

private noncomputable def diagonalTuple (r : ℝ) {G : Matrix (Box m) (Box m) ℂ}
    (hG : GridFeasible r G) : ContractionTuple 3 (MetricHilbert hG.psd) where
  operator i := metricOperator hG.psd (diagonalOperator r i) (hG.contractive i)
  contractive i := metricOperator_norm_le _ _ _
  commutes i j := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := metricMk_surjective hG.psd x
    simp only [ContinuousLinearMap.mul_apply, metricOperator_mk]
    exact congrArg (metricMk hG.psd) (LinearMap.congr_fun (diagonalOperator_commute r i j).eq y)

private theorem diagonalTuple_grid (r : ℝ) {G : Matrix (Box m) (Box m) ℂ}
    (hG : GridFeasible r G) : IsGridTuple m r (diagonalTuple r hG) := by
  have hpow (i : Fin 3) (n : ℕ) (x : Box m → ℂ) :
      ((diagonalTuple r hG).operator i ^ n) (metricMk hG.psd x) =
        metricMk hG.psd ((diagonalOperator r i ^ n) x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, Module.End.mul_apply, ih]
      exact metricOperator_mk hG.psd _ _ _
  intro i
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := metricMk_surjective hG.psd x
  rw [hpow, diagonalOperator_pow]
  simp

omit [NeZero m] in
private theorem evaluate_diagonal (r : ℝ) {G : Matrix (Box m) (Box m) ℂ}
    (hG : GridFeasible r G) (p : Polynomial 3) (x : Box m → ℂ) :
    evaluate p (diagonalTuple r hG) (metricMk hG.psd x) =
      metricMk hG.psd (gridValue r p * x) := by
  rw [← evaluationHom_eq_evaluate]
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [Algebra.algebraMap_eq_smul_one]
    rw [← map_smul]
    congr 1
    funext χ
    simp [gridValue, Pi.smul_apply, smul_eq_mul]
  | add p q ihp ihq =>
    rw [map_add, ContinuousLinearMap.add_apply, ihp, ihq, ← map_add]
    congr 1
    funext χ
    simp [gridValue, add_mul]
  | mul_X p i ih =>
    rw [mul_comm, map_mul, evaluationHom_X, ContinuousLinearMap.mul_apply, ih]
    change metricMk hG.psd (diagonalOperator r i (gridValue r p * x)) = _
    congr 1
    funext χ
    simp [diagonalOperator, gridValue, mul_left_comm, mul_assoc]

theorem gridSDP_le_gridNorm (r : ℝ) (p : Polynomial 3) :
    gridSDP (m := m) r p ≤ spectralGridNorm m r p := by
  apply iSup_le
  rintro ⟨G, hG⟩
  let T := diagonalTuple r hG
  let x := metricMk hG.psd 1
  have hx : ‖x‖ = 1 := by
    have he : ‖x‖ ^ 2 = 1 := (metricMk_norm_sq hG.psd _).trans hG.unit
    nlinarith [norm_nonneg x]
  have ho : ‖evaluate p T x‖ ≤ ‖evaluate p T‖ := by
    simpa only [hx, mul_one] using (evaluate p T).le_opNorm x
  have he : ‖evaluate p T x‖ ^ 2 = energy G (gridValue r p) := by
    simp [T, x, evaluate_diagonal, metricMk_norm_sq]
  rw [← he, Real.sqrt_sq (norm_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal ho).trans (evaluation_le_spectralGridNorm p m r T (diagonalTuple_grid r hG))

private theorem exists_components (r : ℝ) (hr : 0 < r) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : ContractionTuple 3 E) (hT : IsGridTuple m r T) (x : E) :
    ∃ v : Box m → E, (∀ χ i, T.operator i (v χ) = gridEigenvalue r (χ i) • v χ) ∧
       (∑ χ, v χ) = x := by
  classical
  let e := gridEigenvalueEquiv (m := m) r hr.ne'
  let e' : Box m ≃ (Fin 3 → {μ : ℂ // μ^m = (r : ℂ)^m}) :=
    Equiv.piCongrRight (fun _ => e)
  have htop : (⨆ χ : Box m, ⨅ i, Module.End.eigenspace (T.operator i).toLinearMap
      (gridEigenvalue r (χ i))) = ⊤ := by
    have h := (isGridTuple_iff_onSpectrum (NeZero.pos m) hr T).mp hT
    unfold OnSpectrum at h
    rw [← h]
    apply e'.iSup_congr
    intro χ
    rfl
  have hmem : x ∈ ⨆ χ : Box m, ⨅ i, Module.End.eigenspace (T.operator i).toLinearMap
      (gridEigenvalue r (χ i)) := by rw [htop]; trivial
  obtain ⟨v, hv, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp hmem
  refine ⟨v, fun χ i => Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hv χ) i), ?_⟩
  simpa only [Finsupp.sum_fintype v (fun _ v => v) (by simp)] using hs

private noncomputable def linearlyCombine {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Box m → E) : (Box m → ℂ) →ₗ[ℂ] E :=
  ∑ χ : Box m, (LinearMap.proj χ).smulRight (v χ)

omit [NeZero m] in
private theorem linearlyCombine_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Box m → E) (x : Box m → ℂ) :
    linearlyCombine v x = ∑ χ, x χ • v χ := by simp [linearlyCombine, LinearMap.sum_apply]

private noncomputable def componentGram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Box m → E) : Matrix (Box m) (Box m) ℂ := fun χ κ => ⟪v χ,v κ⟫_ℂ

omit [NeZero m] in
private theorem componentGram_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Box m → E) (a b : Box m → ℂ) :
    form (componentGram v) a b = ⟪linearlyCombine v a,linearlyCombine v b⟫_ℂ := by
  simp only [linearlyCombine_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    form, dotProduct, Matrix.mulVec, componentGram, Pi.star_apply, starRingEnd_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem componentGram_energy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Box m → E) (a : Box m → ℂ) :
    energy (componentGram v) a = ‖linearlyCombine v a‖^2 := by
  rw [energy, componentGram_inner]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

private theorem componentGram_psd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : Box m → E) : (componentGram v).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext fun a b => inner_conj_symm _ _, fun a => ?_⟩
  change 0 ≤ form (componentGram v) a a
  rw [componentGram_inner, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_nonneg]
  positivity

private theorem componentGram_contract {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (T : ContractionTuple 3 E) (v : Box m → E)
    (hv : ∀ χ i, T.operator i (v χ) = gridEigenvalue r (χ i) • v χ)
    (i : Fin 3) (a : Box m → ℂ) :
    energy (componentGram v) (diagonalOperator r i a) ≤ energy (componentGram v) a := by
  rw [componentGram_energy, componentGram_energy]
  have hmap : linearlyCombine v (diagonalOperator r i a) = T.operator i (linearlyCombine v a) := by
    simp only [linearlyCombine_apply, map_sum, map_smul, hv, smul_smul]
    apply Finset.sum_congr rfl
    intro χ _
    rw [show diagonalOperator r i a χ = gridEigenvalue r (χ i) * a χ from rfl, mul_comm]
  rw [hmap]
  have hm : ‖T.operator i (linearlyCombine v a)‖ ≤ ‖linearlyCombine v a‖ := by
    calc
      _ ≤ ‖T.operator i‖ * ‖linearlyCombine v a‖ := (T.operator i).le_opNorm _
      _ ≤ _ := by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right (T.contractive i) (norm_nonneg (linearlyCombine v a)))
  exact pow_le_pow_left₀ (norm_nonneg _) hm _

omit [NeZero m] in
private theorem evaluate_on_component {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (T : ContractionTuple 3 E) (v : Box m → E)
    (hv : ∀ χ i, T.operator i (v χ) = gridEigenvalue r (χ i) • v χ)
    (p : Polynomial 3) (χ : Box m) :
    evaluate p T (v χ) = gridValue r p χ • v χ := by
  rw [← evaluationHom_eq_evaluate]
  induction p using MvPolynomial.induction_on with
  | C c => simp [gridValue, Algebra.algebraMap_eq_smul_one]
  | add p q ihp ihq => simp [gridValue, ihp, ihq, add_smul]
  | mul_X p i ih =>
    rw [map_mul, evaluationHom_X, ContinuousLinearMap.mul_apply, hv, map_smul, ih,
      smul_smul]
    simp [gridValue, mul_comm]

private theorem eval_norm_le_gridSDP {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (r : ℝ) (hr : 0 < r) (T : ContractionTuple 3 E)
    (hT : IsGridTuple m r T) (p : Polynomial 3) :
    ENNReal.ofReal ‖evaluate p T‖ ≤ gridSDP (m := m) r p := by
  have hunit (x : E) (hx : ‖x‖ = 1) :
      ENNReal.ofReal ‖evaluate p T x‖ ≤ gridSDP (m := m) r p := by
    obtain ⟨v, hv, hxv⟩ := exists_components r hr T hT x
    let G := componentGram v
    have hG : GridFeasible r G := ⟨componentGram_psd v, by
      rw [componentGram_energy, linearlyCombine_apply]
      simp [hxv, hx], componentGram_contract r T v hv⟩
    have he : ‖evaluate p T x‖^2 = energy G (gridValue r p) := by
      rw [componentGram_energy, ← hxv, map_sum, linearlyCombine_apply]
      simp [evaluate_on_component r T v hv]
    rw [← Real.sqrt_sq (norm_nonneg (evaluate p T x)), he]
    exact le_iSup (fun G : {G : Matrix (Box m) (Box m) ℂ // GridFeasible r G} =>
      ENNReal.ofReal (Real.sqrt (energy G.val (gridValue r p)))) ⟨G, hG⟩
  by_cases htop : gridSDP (m := m) r p = ∞
  · simp [htop]
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm ENNReal.toReal_nonneg
  intro x hx
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal htop]
  exact hunit x hx

theorem gridNorm_eq_gridSDP (r : ℝ) (hr : 0 < r) (p : Polynomial 3) :
    spectralGridNorm m r p = gridSDP (m := m) r p := by
  apply le_antisymm _ (gridSDP_le_gridNorm r p)
  apply sSup_le
  rintro t ⟨E, hE, hI, hF, T, hT, rfl⟩
  exact @eval_norm_le_gridSDP m _ E hE hI hF r hr T hT p

end Tridisk.FiniteMoments.Grid

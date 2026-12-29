import Tridisk.Foundations.RealGramMaximum
import Tridisk.Foundations.RealGramWeakDual
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Strong duality for the real quadratic Gram program, via separation of an
open convex cone of strict resource bounds and strict score targets. -/

namespace Tridisk

open scoped Matrix ENNReal

private abbrev Gram (d : ℕ) := Matrix (RealGramIndex d) (RealGramIndex d) ℝ
private abbrev Resource (d : ℕ) := (Fin d → ℝ) × ℝ

private def load {d : ℕ} (K : Gram d) (i : Fin d) : ℝ :=
  K (.inl i) (.inl i) + K (.inr i) (.inr i)

private def strictTargets {d : ℕ} (A : Fin d → Fin d → ℂ) : Set (Resource d) :=
  {x | ∃ K : Gram d, K.PosSemidef ∧ (∀ i, load K i < x.1 i) ∧ x.2 < realGramScore A K}

private theorem psd_smul {d : ℕ} {K : Gram d} (hK : K.PosSemidef)
    {a : ℝ} (ha : 0 ≤ a) : (a • K).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, star_trivial, hK.1.eq]
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul]
    exact mul_nonneg ha (hK.2 x)

theorem realGramScore_smul {d : ℕ} (A : Fin d → Fin d → ℂ) (K : Gram d) (a : ℝ) :
    realGramScore A (a • K) = a * realGramScore A K := by
  unfold realGramScore
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem realGramScore_add {d : ℕ} (A : Fin d → Fin d → ℂ) (K L : Gram d) :
    realGramScore A (K + L) = realGramScore A K + realGramScore A L := by
  unfold realGramScore
  simp only [Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem strictTargets_open {d : ℕ} (A : Fin d → Fin d → ℂ) :
    IsOpen (strictTargets A) := by
  have heq : strictTargets A = ⋃ K : {K : Gram d // K.PosSemidef},
      (⋂ i : Fin d, {x : Resource d | load K.1 i < x.1 i}) ∩
        {x : Resource d | x.2 < realGramScore A K.1} := by
    ext x
    simp only [strictTargets, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Subtype.exists]
    exact ⟨fun ⟨K, hK, h⟩ => ⟨K, hK, h⟩, fun ⟨K, hK, h⟩ => ⟨K, hK, h⟩⟩
  rw [heq]
  exact isOpen_iUnion fun K =>
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (show Continuous (fun x : Resource d => x.1 i) from
        (continuous_apply i).comp continuous_fst)).inter (isOpen_lt continuous_snd continuous_const)

private theorem strictTargets_convex {d : ℕ} (A : Fin d → Fin d → ℂ) :
    Convex ℝ (strictTargets A) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨K, hK, hk, sk⟩ := hx
  obtain ⟨L, hL, hl, sl⟩ := hy
  have hcombine {u v x y : ℝ} (hu : u < x) (hv : v < y) :
      a * u + b * v < a * x + b * y := by
    rcases ha.eq_or_lt with ha0 | ha0
    · have hb1 : b = 1 := by linarith
      simpa [← ha0, hb1] using hv
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha0)
        (mul_le_mul_of_nonneg_left hv.le hb)
  refine ⟨a • K + b • L, (psd_smul hK ha).add (psd_smul hL hb), fun i => ?_, ?_⟩
  · change load (a • K + b • L) i < a * x.1 i + b * y.1 i
    convert hcombine (hk i) (hl i) using 1
    simp only [load, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · change a * x.2 + b * y.2 < realGramScore A (a • K + b • L)
    simpa only [realGramScore_add, realGramScore_smul] using hcombine sk sl

private theorem strictTargets_smul {d : ℕ} {A : Fin d → Fin d → ℂ}
    {x : Resource d} (hx : x ∈ strictTargets A) {a : ℝ} (ha : 0 < a) :
    a • x ∈ strictTargets A := by
  obtain ⟨K, hK, hk, sk⟩ := hx
  refine ⟨a • K, psd_smul hK ha.le, fun i => ?_, ?_⟩
  · change load (a • K) i < a * x.1 i
    simpa only [load, Matrix.smul_apply, smul_eq_mul, mul_add] using
      mul_lt_mul_of_pos_left (hk i) ha
  · change a * x.2 < realGramScore A (a • K)
    rw [realGramScore_smul]
    exact mul_lt_mul_of_pos_left sk ha

private theorem eval_linear {d : ℕ} (f : Resource d →L[ℝ] ℝ) (x : Resource d) :
    f x = (∑ i, x.1 i * f (Pi.single i 1, 0)) + x.2 * f (0, 1) := by
  classical
  have h : x = (∑ i : Fin d, x.1 i • ((Pi.single i 1 : Fin d → ℝ), (0 : ℝ))) +
      x.2 • ((0 : Fin d → ℝ), (1 : ℝ)) := by
    ext j
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
    · simp [Prod.snd_sum]
  conv_lhs => rw [h]
  simp only [map_add, map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]

private theorem bound_on_closed_target {d : ℕ} {A : Fin d → Fin d → ℂ}
    (f : Resource d →L[ℝ] ℝ) (hf : ∀ x ∈ strictTargets A, f x ≤ 0)
    (x : Resource d) (K : Gram d) (hK : K.PosSemidef)
    (hx : ∀ i, load K i ≤ x.1 i) (hy : x.2 ≤ realGramScore A K) : f x ≤ 0 := by
  let u : Resource d := (1, -1)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let a := ε / (|f u| + 1)
  have hden : 0 < |f u| + 1 := by positivity
  have ha : 0 < a := div_pos hε hden
  have hmem : x + a • u ∈ strictTargets A := by
    refine ⟨K, hK, fun i => ?_, ?_⟩
    · change load K i < x.1 i + a * 1
      linarith [hx i]
    · change x.2 + a * (-1) < realGramScore A K
      linarith
  have hs := hf _ hmem
  rw [map_add, ContinuousLinearMap.map_smul, smul_eq_mul] at hs
  have hae : a * (|f u| + 1) = ε := div_mul_cancel₀ _ hden.ne'
  have hlow := mul_le_mul_of_nonneg_left (neg_abs_le (f u)) ha.le
  linarith

private theorem exists_dual_weights {d : ℕ} (A : Fin d → Fin d → ℂ) (m : ℝ)
    (hmax : ∀ K : Gram d, IsQuadraticGram K → realGramScore A K ≤ m) :
    ∃ w : Fin d → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ m ∧
      ∀ K : Gram d, K.PosSemidef → realGramScore A K ≤ ∑ i, w i * load K i := by
  classical
  let q : Resource d := (1, m)
  have hn : q ∉ strictTargets A := by
    rintro ⟨K, hK, hl, hs⟩
    exact (not_lt_of_ge (hmax K ⟨hK, fun i => (hl i).le⟩)) hs
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (strictTargets_convex A)
    (strictTargets_open A) hn
  have hc : ∀ x ∈ strictTargets A, f x ≤ 0 := by
    intro x hx
    by_contra! h
    let a := (|f q| + 1) / f x
    have ha : 0 < a := div_pos (by positivity) h
    have hcontra := hf _ (strictTargets_smul hx ha)
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne'] at hcontra
    linarith [le_abs_self (f q)]
  have hq : 0 ≤ f q := by
    let u : Resource d := (1, -1)
    have hu : u ∈ strictTargets A := ⟨0, .zero, by simp [u, load], by simp [u, realGramScore]⟩
    by_contra! h
    let a := -f q / (|f u| + 1)
    have hden : 0 < |f u| + 1 := by positivity
    have ha : 0 < a := div_pos (by linarith) hden
    have hs := hf _ (strictTargets_smul hu ha)
    rw [ContinuousLinearMap.map_smul, smul_eq_mul] at hs
    have hae : a * (|f u| + 1) = -f q := div_mul_cancel₀ _ hden.ne'
    have hlow := mul_le_mul_of_nonneg_left (neg_abs_le (f u)) ha.le
    linarith
  let c (i : Fin d) := -f (Pi.single i 1, 0)
  let μ := f (0, 1)
  have hc0 (i : Fin d) : 0 ≤ c i := by
    have h := bound_on_closed_target f hc (Pi.single i 1, 0) 0 .zero
      (fun j => by simp [load, Pi.single_apply]; split <;> norm_num)
      (by simp [realGramScore])
    exact neg_nonneg.mpr h
  have hq' : ∑ i, c i ≤ m * μ := by
    rw [eval_linear f q] at hq
    simp only [q, Pi.one_apply, one_mul] at hq
    simpa [c, μ, Finset.sum_neg_distrib] using (neg_le_iff_add_nonneg'.mpr hq)
  have hμ0 : 0 ≤ μ := by
    have h := bound_on_closed_target f hc (0, -1) 0 .zero
      (by simp [load]) (by simp [realGramScore])
    rw [eval_linear] at h
    change (∑ i, (0 : Fin d → ℝ) i * f (Pi.single i 1, 0)) + (-1) * μ ≤ 0 at h
    simpa using h
  have hμ : 0 < μ := by
    refine lt_of_le_of_ne hμ0 ?_
    intro hz
    have hsum : ∑ i, c i ≤ 0 := by simpa [← hz] using hq'
    have hzero (i : Fin d) : c i = 0 :=
      le_antisymm ((Finset.single_le_sum (fun j _ => hc0 j) (Finset.mem_univ i)).trans hsum) (hc0 i)
    have hfzero (x : Resource d) : f x = 0 := by
      rw [eval_linear]
      have hz' (i : Fin d) : f (Pi.single i 1, 0) = 0 := neg_eq_zero.mp (hzero i)
      simp only [hz', mul_zero, Finset.sum_const_zero, ← show μ = f (0, 1) from rfl, ← hz, add_zero]
    have hu : ((1, -1) : Resource d) ∈ strictTargets A :=
      ⟨0, .zero, by simp [load], by simp [realGramScore]⟩
    simpa only [hfzero, lt_self_iff_false] using hf _ hu
  refine ⟨fun i => c i / μ, fun i => div_nonneg (hc0 i) hμ.le, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact (div_le_iff₀ hμ).mpr hq'
  · intro K hK
    have h := bound_on_closed_target f hc (load K, realGramScore A K) K hK
      (fun _ => le_rfl) le_rfl
    rw [eval_linear] at h
    change (∑ i, load K i * f (Pi.single i 1, 0)) + realGramScore A K * μ ≤ 0 at h
    have heq : (∑ i, load K i * f (Pi.single i 1, 0)) = -(∑ i, c i * load K i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by dsimp [c]; ring
    rw [heq] at h
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    exact (le_div_iff₀ hμ).mpr (by linarith)

private theorem outer_psd {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (Matrix.vecMulVec x x).PosSemidef := by
  let M : Matrix ι Unit ℝ := fun i _ => x i
  convert Matrix.posSemidef_self_mul_conjTranspose M using 1
  ext i j
  simp [M, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem trace_outer {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    Matrix.trace (B * Matrix.vecMulVec x x) = dotProduct x (B *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem block_hermitian {d : ℕ} (A : Fin d → Fin d → ℂ)
    (hA : ∀ i j, A i j = A j i) : (quadraticBlock A).IsHermitian := by
  ext (i | i) (j | j) <;> simp [Matrix.conjTranspose_apply, quadraticBlock, hA i j]

private theorem dual_psd {d : ℕ} (A : Fin d → Fin d → ℂ)
    (hA : ∀ i j, A i j = A j i) (w : Fin d → ℝ)
    (hw : ∀ K : Gram d, K.PosSemidef → realGramScore A K ≤ ∑ i, w i * load K i) :
    (repeatedDiagonal w - quadraticBlock A).PosSemidef := by
  classical
  have hdiag : (repeatedDiagonal w).IsHermitian := Matrix.isHermitian_diagonal _
  refine ⟨hdiag.sub (block_hermitian A hA), fun x => ?_⟩
  have h := hw _ (outer_psd x)
  rw [realGramScore_eq_trace A (outer_psd x).isHermitian] at h
  rw [star_trivial, ← trace_outer, Matrix.sub_mul, Matrix.trace_sub]
  apply sub_nonneg.mpr
  apply h.trans_eq
  simp only [Matrix.trace, Matrix.diag, repeatedDiagonal, Matrix.diagonal_mul,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, load, mul_add, Finset.sum_add_distrib]

/-- The nonnegative diagonal dual attains the exact real Gram maximum. -/
theorem exists_optimal_quadraticGram_dual {d : ℕ} (A : Fin d → Fin d → ℂ)
    (hA : ∀ i j, A i j = A j i) :
    ∃ K : Gram d, ∃ w : Fin d → ℝ, IsQuadraticGram K ∧ (∀ i, 0 ≤ w i) ∧
      (repeatedDiagonal w - quadraticBlock A).PosSemidef ∧
      realGramScore A K = ∑ i, w i ∧
      schurAglerNorm (quadraticPolynomial A) = ENNReal.ofReal (∑ i, w i) := by
  obtain ⟨K, hK, hmax⟩ := exists_quadraticGram_maximizer A
  obtain ⟨w, hw, hsum, hbound⟩ := exists_dual_weights A (realGramScore A K) hmax
  have hdual := dual_psd A hA w hbound
  have heq : realGramScore A K = ∑ i, w i :=
    le_antisymm ((hbound K hK.1).trans (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (hw i) (hK.2 i))) hsum
  refine ⟨K, w, hK, hw, hdual, heq, le_antisymm
    (schurAglerNorm_le_of_diagonal_certificate A w hw hdual) ?_⟩
  rw [← heq, schurAglerNorm_realGramProgram]
  exact realGramScore_le_realGramNorm A K hK

/-- The dual value is a minimum, not only a certificate at the primal optimum. -/
theorem exists_minimal_quadraticGram_dual {d : ℕ} (A : Fin d → Fin d → ℂ)
    (hA : ∀ i j, A i j = A j i) :
    ∃ w : Fin d → ℝ, (∀ i, 0 ≤ w i) ∧ (repeatedDiagonal w - quadraticBlock A).PosSemidef ∧
      schurAglerNorm (quadraticPolynomial A) = ENNReal.ofReal (∑ i, w i) ∧
      ∀ v : Fin d → ℝ, (∀ i, 0 ≤ v i) → (repeatedDiagonal v - quadraticBlock A).PosSemidef →
        (∑ i, w i) ≤ ∑ i, v i := by
  obtain ⟨_, w, _, hw, hdual, _, hnorm⟩ := exists_optimal_quadraticGram_dual A hA
  refine ⟨w, hw, hdual, hnorm, fun v hv hvdual => ?_⟩
  have h := schurAglerNorm_le_of_diagonal_certificate A v hv hvdual
  rw [hnorm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => hv i)).mp h

private theorem psd_diagonal_nonneg {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (i : ι) : 0 ≤ B i i := by
  classical
  simpa only [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul]
    using hB.2 (Pi.single i 1)

private theorem psd_column_eq_zero {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (i : ι) (hi : B i i = 0) (j : ι) :
    B j i = 0 := by
  classical
  have h := (hB.dotProduct_mulVec_zero_iff (Pi.single i 1)).mp (by
    simpa only [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul] using hi)
  simpa only [Matrix.mulVec_single_one, Pi.zero_apply] using congrFun h j

/-- A zero dual weight forces the corresponding coefficient row and column to vanish. -/
theorem coefficient_eq_zero_of_dualWeight_eq_zero {d : ℕ}
    (A : Fin d → Fin d → ℂ) (w : Fin d → ℝ)
    (hdual : (repeatedDiagonal w - quadraticBlock A).PosSemidef)
    {i : Fin d} (hi : w i = 0) (j : Fin d) : A j i = 0 := by
  let B := repeatedDiagonal w - quadraticBlock A
  have hl := psd_diagonal_nonneg hdual (.inl i)
  have hr := psd_diagonal_nonneg hdual (.inr i)
  have hRe : (A i i).re = 0 := by
    simp [repeatedDiagonal, quadraticBlock, hi] at hl hr
    linarith
  have hBii : B (.inl i) (.inl i) = 0 := by
    simp [B, repeatedDiagonal, quadraticBlock, hi, hRe]
  have hre : (A j i).re = 0 := by
    rcases eq_or_ne j i with rfl | hji
    · exact hRe
    · have hne : (Sum.inl j : RealGramIndex d) ≠ Sum.inl i := fun h => hji (Sum.inl.inj h)
      have h := psd_column_eq_zero hdual (.inl i) hBii (.inl j)
      simpa [B, repeatedDiagonal, quadraticBlock, Matrix.diagonal_apply_ne _ hne] using h
  have him : (A j i).im = 0 := by
    simpa [B, repeatedDiagonal, quadraticBlock] using
      psd_column_eq_zero hdual (.inl i) hBii (.inr j)
  exact Complex.ext (by simpa using hre) (by simpa using him)

private theorem psd_mul_eq_zero_of_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B K : Matrix ι ι ℝ} (hB : B.PosSemidef) (hK : K.PosSemidef)
    (htrace : Matrix.trace (B * K) = 0) : B * K = 0 := by
  let R := hK.sqrt
  have hR : Rᴴ = R := hK.posSemidef_sqrt.isHermitian
  have hRR : R * R = K := hK.sqrt_mul_self
  have hP : (Rᴴ * B * R).PosSemidef := hB.conjTranspose_mul_mul_same R
  have ht : Matrix.trace (Rᴴ * B * R) = 0 := by
    rwa [hR, Matrix.trace_mul_cycle, hRR, Matrix.trace_mul_comm]
  have hd (i : ι) : (Rᴴ * B * R) i i = 0 :=
    congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (psd_diagonal_nonneg hP)).mp ht) i
  have hBR : B * R = 0 := by
    ext j i
    let x : ι → ℝ := R *ᵥ Pi.single i 1
    have hx : B *ᵥ x = 0 := (hB.dotProduct_mulVec_zero_iff x).mp (by
      have he := hd i
      change star x ⬝ᵥ B *ᵥ x = 0
      rw [show star x = (Pi.single i 1 : ι → ℝ) ᵥ* Rᴴ by
            ext k
            simp only [x, star_trivial, Matrix.mulVec_single_one, Matrix.single_one_vecMul,
              Matrix.transpose_apply, Matrix.conjTranspose_apply],
         Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
         Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
         Matrix.single_one_vecMul, dotProduct_single_one]
      exact he)
    simpa only [x, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.transpose_apply,
      Matrix.zero_apply, Pi.zero_apply] using congrFun hx j
  rw [← hRR, ← Matrix.mul_assoc, hBR, Matrix.zero_mul]

/-- Equality of the primal and dual objectives annihilates the primal matrix
under the dual slack. Each positive weight also saturates its diagonal load. -/
theorem quadraticGram_complementarySlackness {d : ℕ}
    (A : Fin d → Fin d → ℂ) (K : Gram d) (w : Fin d → ℝ)
    (hK : IsQuadraticGram K) (hw : ∀ i, 0 ≤ w i)
    (hdual : (repeatedDiagonal w - quadraticBlock A).PosSemidef)
    (heq : realGramScore A K = ∑ i, w i) :
    (repeatedDiagonal w - quadraticBlock A) * K = 0 ∧
      ∀ i, 0 < w i → K (.inl i) (.inl i) + K (.inr i) (.inr i) = 1 := by
  classical
  let B := repeatedDiagonal w - quadraticBlock A
  let R := hK.1.sqrt
  have hR : Rᴴ = R := hK.1.posSemidef_sqrt.isHermitian
  have hs : 0 ≤ Matrix.trace (B * K) := by
    have hP := hdual.conjTranspose_mul_mul_same R
    have ht : 0 ≤ Matrix.trace (Rᴴ * B * R) :=
      Finset.sum_nonneg fun i _ => psd_diagonal_nonneg hP i
    rwa [hR, Matrix.trace_mul_cycle, show R * R = K from hK.1.sqrt_mul_self,
      Matrix.trace_mul_comm] at ht
  have ht : Matrix.trace (B * K) = -(∑ i, w i * (1 - load K i)) := by
    change Matrix.trace ((repeatedDiagonal w - quadraticBlock A) * K) = _
    rw [Matrix.sub_mul, Matrix.trace_sub, ← realGramScore_eq_trace A hK.1.isHermitian, heq]
    simp only [Matrix.trace, Matrix.diag, repeatedDiagonal, Matrix.diagonal_mul,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, load, mul_one, mul_sub,
      mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hp (i : Fin d) : 0 ≤ w i * (1 - load K i) :=
    mul_nonneg (hw i) (sub_nonneg.mpr (hK.2 i))
  have hz : ∑ i, w i * (1 - load K i) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => hp i)
  have hzero : Matrix.trace (B * K) = 0 := by rw [ht, hz, neg_zero]
  refine ⟨psd_mul_eq_zero_of_trace hdual hK.1 hzero, fun i hi => ?_⟩
  have hzᵢ : w i * (1 - load K i) = 0 :=
    congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hp).mp hz) i
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzᵢ).resolve_left hi.ne')).symm

end Tridisk

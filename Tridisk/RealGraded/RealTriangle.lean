import Tridisk.RealGraded.TriangleCovariance
import Tridisk.RealGraded.CovarianceFactor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The complete finite triangle data for the rank-at-most-two real model. -/

namespace Tridisk.RealGraded

open Complex
open scoped Matrix ComplexConjugate

structure RealTriangle (r Ω : Type) [Fintype r] [Fintype Ω] (V : Matrix r (Fin 3) ℝ) where
  measure : TriangleMeasure Ω (Vᵀ * V)
  coefficients : Matrix r (Fin 3) ℝ
  recover : coefficients * measure.covarianceMatrix = V
  lower : ∀ x, (7 / 10) * measure.mass * (x ⬝ᵥ x) ≤
    realForm (coefficients * measure.covarianceMatrix * coefficientsᵀ) x
  upper : ∀ x, realForm (coefficients * measure.covarianceMatrix
    * coefficientsᵀ) x ≤ measure.mass * (x ⬝ᵥ x)

theorem realForm_gram {r : Type} [Fintype r] (V : Matrix r (Fin 3) ℝ) (h : Fin 3 → ℝ) :
    realForm (Vᵀ * V) h = (V *ᵥ h) ⬝ᵥ (V *ᵥ h) := by
  rw [realForm_eq_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hz : Matrix.vecMul h Vᵀ = V *ᵥ h := by
    ext i
    simp only [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply]
    exact dotProduct_comm ..
  rw [hz]

private def zeroSumEmbedding : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun h := ![h 0, h 1, -h 0 - h 1]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

private theorem zeroSumEmbedding_sum (h : Fin 2 → ℝ) :
    ∑ i, zeroSumEmbedding h i = 0 := by
  simp only [Fin.sum_univ_three, zeroSumEmbedding, LinearMap.coe_mk, AddHom.coe_mk]
  simp

private theorem exists_zeroSum_lift {r : Type} [Fintype r] (hr : Fintype.card r ≤ 2)
    (V : Matrix r (Fin 3) ℝ) (e : Fin 3 → ℝ) (hGram : Vᵀ * V = triangleEntries e)
    (he : ∀ i, 0 < e i) (x : r → ℝ) :
    ∃ h : Fin 3 → ℝ, V *ᵥ h = x ∧ ∑ i, h i = 0 := by
  let J := V.mulVecLin.comp zeroSumEmbedding
  have hJ (h : Fin 2 → ℝ) : J h = V *ᵥ zeroSumEmbedding h := rfl
  have hInj : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).2
    intro h hh
    have hZ := realForm_triangleEntries_zeroSum e (zeroSumEmbedding h) (zeroSumEmbedding_sum h)
    rw [← hGram, realForm_gram, ← hJ, hh] at hZ
    simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_eq_mul, OfNat.ofNat_ne_zero, false_or] at hZ
    have hpos (i : Fin 3) : 0 ≤ e i * zeroSumEmbedding h i ^ 2 :=
      mul_nonneg (he i).le (sq_nonneg _)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).mp hZ
    funext i
    have hh := (mul_eq_zero.mp (hzero (Fin.castSucc i) (Finset.mem_univ _))).resolve_left
      (he (Fin.castSucc i)).ne'
    fin_cases i
    · change (h 0) ^ 2 = 0 at hh; exact pow_eq_zero hh
    · change (h 1) ^ 2 = 0 at hh; exact pow_eq_zero hh
  have hl := LinearMap.finrank_le_finrank_of_injective hInj
  have hd :
      Module.finrank ℝ (Fin 2 → ℝ) = Module.finrank ℝ (r → ℝ) := by
    have hu : Module.finrank ℝ (r → ℝ) ≤ Module.finrank ℝ (Fin 2 → ℝ) := by
      simpa only [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] using hr
    exact le_antisymm hl hu
  obtain ⟨j, hj⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hInj x
  exact ⟨zeroSumEmbedding j, hj, zeroSumEmbedding_sum j⟩

private theorem MakeRealTriangle {r Ω : Type} [Fintype r] [Fintype Ω]
    {V : Matrix r (Fin 3) ℝ} (μ : TriangleMeasure Ω (Vᵀ * V))
    (hpre : ∀ x, ∃ h, V *ᵥ h = x ∧
      μ.mass * realForm μ.covariance h ≤ (10 / 7) * (x ⬝ᵥ x)) :
    Nonempty (RealTriangle r Ω V) := by
  have hm : 0 < μ.mass := by linarith [μ.mass_lower]
  obtain ⟨K, hK, hbounds⟩ := exists_covarianceFactor V μ.covariance μ.covariance_posSemidef
    μ.mass (10 / 7) hm (by norm_num)
    (by intro h; simpa only [realForm_gram] using μ.form_le_mass_covariance h) hpre
  refine ⟨⟨μ, K, hK, fun x => ?_, fun x => (hbounds x).2⟩⟩
  convert (hbounds x).1 using 1
  ring

private theorem triangle_gram_det_nonneg {r : Type} [Fintype r]
    (V : Matrix r (Fin 3) ℝ) : 0 ≤ Matrix.det (Vᵀ * V) := by
  have hPSD : (Vᵀ * V).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self V
  rw [hPSD.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_nonneg fun i _ => hPSD.eigenvalues_nonneg i

private theorem triangle_gram_abs {r : Type} [Fintype r]
    (V : Matrix r (Fin 3) ℝ) (hdiag : ∀ i, (Vᵀ * V) i i = 1) (i j : Fin 3) :
    |(Vᵀ * V) i j| ≤ 1 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => V k i) (fun k => V k j)
  have h0 := hdiag i
  have h1 := hdiag j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] at h0 h1
  rw [h0, h1, mul_one] at hh
  rw [abs_le]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  constructor <;> nlinarith only [hh]

private theorem sign_square {a : ℝ} (h : |a| = 1) : a * a = 1 := by
  rw [← pow_two, ← sq_abs a, h, one_pow]

private theorem sign_diag_square {s : Fin 3 → ℝ} (hs : ∀ i, |s i| = 1) :
    (Matrix.diagonal s : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal s = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j; simp [sign_square (hs i)]
  · simp [Matrix.one_apply, Matrix.diagonal_apply, hij]

private noncomputable def recoverSignMeasure {Ω : Type} [Fintype Ω]
    {C : Fin 3 → Fin 3 → ℝ} (μ : TriangleMeasure Ω C)
    (s : Fin 3 → ℝ) (hs : ∀ i, |s i| = 1) :
    TriangleMeasure Ω (fun i j => s i * s j * C i j) where
  mass := μ.mass
  mass_lower := μ.mass_lower
  mass_upper := μ.mass_upper
  weight := μ.weight
  weight_nonneg := μ.weight_nonneg
  weight_sum := μ.weight_sum
  z a i := (s i : ℂ) * μ.z a i
  norm_z a i := by rw [norm_mul, μ.norm_z, mul_one, Complex.norm_real, Real.norm_eq_abs, hs]
  covariance i j := s i * s j * μ.covariance i j
  bilinear i j := by
    push_cast
    calc
      _ = ((s i : ℂ) * (s j : ℂ)) *
          ((μ.mass : ℂ) * ∑ a, (μ.weight a : ℂ) * (μ.z a i * μ.z a j)) := by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [μ.bilinear]
  hermitian i j := by
    push_cast
    calc
      _ = ((s i : ℂ) * (s j : ℂ)) *
          (∑ a, (μ.weight a : ℂ) * (μ.z a i * conj (μ.z a j))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [map_mul, Complex.conj_ofReal]
        ring
      _ = _ := by rw [μ.hermitian]


private noncomputable def TriangleMeasure.changeGram {Ω : Type} [Fintype Ω]
    {C D : Fin 3 → Fin 3 → ℝ} (μ : TriangleMeasure Ω C) (h : C = D) :
    TriangleMeasure Ω D :=
  ⟨μ.mass, μ.mass_lower, μ.mass_upper, μ.weight, μ.weight_nonneg, μ.weight_sum, μ.z,
    μ.norm_z, μ.covariance, fun i j => by rw [← h]; exact μ.bilinear i j, μ.hermitian⟩

private theorem signed_entries (s : Fin 3 → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.diagonal s * C * Matrix.diagonal s = fun i j => s i * s j * C i j := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

private theorem exists_realTriangle_of_nonneg_parameters {r : Type} [Fintype r]
    (hr : Fintype.card r ≤ 2) (V : Matrix r (Fin 3) ℝ)
    (hspan : Function.Surjective V.mulVec)
    (e : Fin 3 → ℝ) (he : ∀ i, 0 ≤ e i) (hGram : Vᵀ * V = triangleEntries e) :
    ∃ Ω : Type, ∃ inst : Fintype Ω, Nonempty (@RealTriangle r Ω _ inst V) := by
  by_cases hE : ∑ i, e i ≤ 2
  · obtain ⟨μ, hM, hN⟩ := exists_triangleMeasure_sign e he hE
    let ν : TriangleMeasure (Fin 3 ⊕ Unit) (Vᵀ * V) := μ.changeGram hGram.symm
    refine ⟨Fin 3 ⊕ Unit, inferInstance, MakeRealTriangle ν fun x => ?_⟩
    obtain ⟨h, hh⟩ := hspan x
    refine ⟨h, hh, ?_⟩
    have hν : ν.mass = 1 ∧ ν.covariance = Vᵀ * V := ⟨hM, hN.trans hGram.symm⟩
    rw [hν.1, hν.2, one_mul, realForm_gram, hh]
    exact le_mul_of_one_le_left (dot_self_nonneg x) (by norm_num)
  · have hdet := triangle_gram_det_nonneg V
    rw [hGram] at hdet
    have hdiag (i : Fin 3) : (Vᵀ * V) i i = 1 := by rw [hGram]; simp [triangleEntries]
    have hl := triangle_gram_abs V hdiag
    rw [hGram] at hl
    obtain ⟨he', μ, hN⟩ := exists_triangleMeasure_positive e (lt_of_not_ge hE) hl hdet
    let ν : TriangleMeasure (Fin 3 × Bool) (Vᵀ * V) := μ.changeGram hGram.symm
    refine ⟨Fin 3 × Bool, inferInstance, MakeRealTriangle ν fun x => ?_⟩
    obtain ⟨h, hh, hz⟩ := exists_zeroSum_lift hr V e hGram he' x
    refine ⟨h, hh, ?_⟩
    have hν : ν.mass * realForm ν.covariance h ≤ (33 / 28) * realForm (Vᵀ * V) h := by
      change μ.mass * realForm μ.covariance h ≤ (33 / 28) * realForm (Vᵀ * V) h
      rw [hGram]
      exact hN h hz
    rw [realForm_gram, hh] at hν
    exact hν.trans (mul_le_mul_of_nonneg_right (by norm_num) (dot_self_nonneg x))


/-- Every spanning family of real unit columns in dimension at most two has
the full two-moment and covariance data for the compression argument. -/
theorem exists_realTriangle {r : Type} [Fintype r] (hr : Fintype.card r ≤ 2)
    (V : Matrix r (Fin 3) ℝ)
    (hspan : Function.Surjective V.mulVec)
    (hdiag : ∀ i, (Vᵀ * V) i i = 1) :
    ∃ Ω : Type, ∃ inst : Fintype Ω, Nonempty (@RealTriangle r Ω _ inst V) := by
  let C := Vᵀ * V
  have hsym (i j : Fin 3) : C i j = C j i := by
    simp only [C, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  obtain ⟨e, s, hes, hs, he⟩ := exists_nonneg_triangleParameters C hdiag hsym
    (triangle_gram_abs V hdiag)
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal s
  have hS : S * S = 1 := sign_diag_square hs
  have hSt : Sᵀ = S := by
    ext i j
    by_cases hij : i = j
    · subst j; rfl
    · simp [S, Matrix.diagonal_apply, hij, Ne.symm hij]
  let W := V * S
  have hWspan : Function.Surjective W.mulVec := by
    intro x
    obtain ⟨y, hy⟩ := hspan x
    use S *ᵥ y
    change (V * S) *ᵥ (S *ᵥ y) = _
    rw [ Matrix.mulVec_mulVec, Matrix.mul_assoc, hS, Matrix.mul_one, hy]
  have hC : C = S * (Matrix.of (triangleEntries e)) * S := by
    rw [signed_entries]
    ext i j
    exact he i j
  have hGram : Wᵀ * W = triangleEntries e := by
    change (V * S)ᵀ * (V * S) = _
    rw [Matrix.transpose_mul, hSt, Matrix.mul_assoc S, ← Matrix.mul_assoc Vᵀ V]
    change S * (C * S) = _
    rw [hC, Matrix.mul_assoc, hS, Matrix.mul_one, ← Matrix.mul_assoc, hS, Matrix.one_mul]
    rfl
  obtain ⟨Ω, inst, ⟨τ⟩⟩ := exists_realTriangle_of_nonneg_parameters hr W hWspan e hes hGram
  letI : Fintype Ω := inst
  let μ := τ.measure
  have htarget : (fun i j => s i * s j * (Wᵀ * W) i j) = C := by
    change (fun i j => s i * s j * (Wᵀ * W) i j) = _
    rw [hGram]
    exact (funext fun i => funext fun j => he i j).symm
  let ν := (recoverSignMeasure μ s hs).changeGram htarget
  let K := τ.coefficients
  let N : Matrix (Fin 3) (Fin 3) ℝ := μ.covariance
  have hν : ν.covarianceMatrix = S * N * S :=
    (signed_entries s N).symm
  have hK : (K * S) * ν.covarianceMatrix = V := by
    rw [hν, ← Matrix.mul_assoc, Matrix.mul_assoc K S, ← Matrix.mul_assoc S S, hS,
      Matrix.one_mul]
    have hrec : K * N = W := τ.recover
    rw [hrec]
    change (V * S) * S = V
    rw [Matrix.mul_assoc, hS, Matrix.mul_one]
  have hD : (K * S) * ν.covarianceMatrix * (K * S)ᵀ =
      K * N * Kᵀ := by
    rw [hK, Matrix.transpose_mul, hSt, ← Matrix.mul_assoc]
    change W * Kᵀ = _
    rw [show W = K * N from τ.recover.symm]
  refine ⟨Ω, inst, ⟨⟨ν, K * S, hK, fun x => ?_, fun x => ?_⟩⟩⟩
  · rw [hD]
    exact τ.lower x
  · rw [hD]
    exact τ.upper x

end Tridisk.RealGraded

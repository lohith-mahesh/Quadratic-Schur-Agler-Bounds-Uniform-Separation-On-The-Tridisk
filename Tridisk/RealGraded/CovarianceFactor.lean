import Tridisk.RealGraded.CovarianceForms
import Tridisk.Foundations.RealGramFactorRank

/-! Inverse-form estimates without a choice of matrix pseudoinverse. -/

namespace Tridisk.RealGraded

open scoped Matrix

theorem realForm_eq_dot {r : Type} [Fintype r] (C : Matrix r r ℝ) (h : r → ℝ) :
    realForm C h = h ⬝ᵥ (C *ᵥ h) := by
  simp only [realForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


open scoped ComplexConjugate

theorem TriangleMeasure.covariance_symm {Ω : Type} [Fintype Ω]
    {C : Fin 3 → Fin 3 → ℝ} (μ : TriangleMeasure Ω C) :
    ∀ i j, μ.covariance i j = μ.covariance j i := by
  intro i j
  apply Complex.ofReal_injective
  calc
    _ = ∑ a, (μ.weight a : ℂ) * (μ.z a i * conj (μ.z a j)) := (μ.hermitian i j).symm
    _ = conj (∑ a, (μ.weight a : ℂ) * (μ.z a j * conj (μ.z a i))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [mul_comm (μ.z a i)]
    _ = _ := by rw [μ.hermitian, Complex.conj_ofReal]

def TriangleMeasure.covarianceMatrix {Ω : Type} [Fintype Ω]
    {C : Fin 3 → Fin 3 → ℝ} (μ : TriangleMeasure Ω C) : Matrix (Fin 3) (Fin 3) ℝ :=
  μ.covariance

theorem TriangleMeasure.covariance_posSemidef {Ω : Type} [Fintype Ω]
    {C : Fin 3 → Fin 3 → ℝ} (μ : TriangleMeasure Ω C) :
    Matrix.PosSemidef (μ.covariance : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨?_, fun h => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, μ.covariance_symm j i]
  · simp only [star_trivial, ← realForm_eq_dot, realForm_hermitian]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (μ.weight_nonneg a) (sq_nonneg _)

private theorem adjoint_dot {r k : Type} [Fintype r] [Fintype k] (A : Matrix r k ℝ)
    (x : r → ℝ) (y : k → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  ext i
  simp only [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply]
  exact dotProduct_comm ..

theorem dot_self_nonneg {k : Type} [Fintype k] (x : k → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, ← pow_two]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dot_self_pos {k : Type} [Fintype k] {x : k → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  refine (dot_self_nonneg x).lt_of_ne ?_
  intro hz
  apply hx
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (x j))).mp hz.symm i (by simp)
  exact mul_self_eq_zero.mp h

private theorem dot_sq_le {k : Type} [Fintype k] (x y : k → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

private theorem mat_eq_of_mulVec {r k : Type} [Fintype r] [Fintype k] [DecidableEq k] {A B : Matrix r k ℝ}
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using
    congrFun (h (Pi.single j (1 : ℝ))) i

/-- If every vector has a lift whose covariance cost is controlled, the
coefficient map recovering all incoming columns has the inverse-form bounds. -/
theorem exists_covarianceFactor {r : Type} [Fintype r] (V : Matrix r (Fin 3) ℝ)
    (N : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.PosSemidef)
    (M R : ℝ) (hM : 0 < M) (hR : 0 < R)
    (hupper : ∀ h, (V *ᵥ h) ⬝ᵥ (V *ᵥ h) ≤ M * realForm N h)
    (hlower : ∀ x, ∃ h, V *ᵥ h = x ∧ M * realForm N h ≤ R * (x ⬝ᵥ x)) :
    ∃ K : Matrix r (Fin 3) ℝ,
      K * N = V ∧
      ∀ x, M / R * (x ⬝ᵥ x) ≤ realForm (K * N * Kᵀ) x ∧
        realForm (K * N * Kᵀ) x ≤ M * (x ⬝ᵥ x) := by
  obtain ⟨q, F, G, hF, hG⟩ :
      ∃ q, ∃ F : Matrix (Fin 3) (Fin q) ℝ, ∃ G : Matrix (Fin q) (Fin 3) ℝ,
        N = F * Fᵀ ∧ G * F = 1 := by
    obtain ⟨F, G, hF, hG⟩ := exists_fullColumnFactor_of_posSemidef hN
    exact ⟨N.rank, F, G, by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hF, hG⟩
  let U := V * Gᵀ
  have hGt : Fᵀ * Gᵀ = (1 : Matrix (Fin q) (Fin q) ℝ) := by
    rw [← Matrix.transpose_mul, hG, Matrix.transpose_one]
  have hform (h : Fin 3 → ℝ) : realForm N h = (Fᵀ *ᵥ h) ⬝ᵥ (Fᵀ *ᵥ h) := by
    rw [realForm_eq_dot, hF, ← Matrix.mulVec_mulVec, ← adjoint_dot F]
  have hker (h : Fin 3 → ℝ) (hh : Fᵀ *ᵥ h = 0) : V *ᵥ h = 0 := by
    by_cases hn : V *ᵥ h = 0
    · exact hn
    exfalso
    have hu := hupper h
    rw [hform, hh] at hu
    have hp := dot_self_pos hn
    exact (not_le_of_gt hp) (by simpa [dotProduct] using hu)
  have hU : U * Fᵀ = V := by
    apply mat_eq_of_mulVec
    intro h
    have hh : Fᵀ *ᵥ (h - Gᵀ *ᵥ (Fᵀ *ᵥ h)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec _ _ Gᵀ, hGt, Matrix.one_mulVec, sub_self]
    have hv := hker _ hh
    rw [Matrix.mulVec_sub, sub_eq_zero] at hv
    rw [← Matrix.mulVec_mulVec]
    change (V * Gᵀ) *ᵥ (Fᵀ *ᵥ h) = _
    rw [← Matrix.mulVec_mulVec, ← hv]
  let K := U * G
  have hKN : K * N = V := by
    change (U * G) * N = V
    rw [hF, ← Matrix.mul_assoc, Matrix.mul_assoc U G F, hG, Matrix.mul_one, hU]
  have hD : K * N * Kᵀ = U * Uᵀ := by
    calc
      _ = V * (Gᵀ * Uᵀ) := by rw [hKN]; change V * (U * G)ᵀ = _; rw [Matrix.transpose_mul]
      _ = _ := by rw [← hU, Matrix.mul_assoc, ← Matrix.mul_assoc Fᵀ Gᵀ, hGt,
        Matrix.one_mul]
  have hDform (x : r → ℝ) : realForm (K * N * Kᵀ) x = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
    rw [hD, realForm_eq_dot, ← Matrix.mulVec_mulVec, ← adjoint_dot U]
  have hUbound (b : Fin q → ℝ) : (U *ᵥ b) ⬝ᵥ (U *ᵥ b) ≤ M * (b ⬝ᵥ b) := by
    have hb := hupper (Gᵀ *ᵥ b)
    rw [hform, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGt, Matrix.one_mulVec] at hb
    exact hb
  refine ⟨K, hKN, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨h, hh, hcost⟩ := hlower x
    by_cases hx : x = 0
    · simp [hx, hDform]
    let d := (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x)
    have hd : 0 ≤ d := dot_self_nonneg _
    have hp := dot_self_pos hx
    have hCS := dot_sq_le (Uᵀ *ᵥ x) (Fᵀ *ᵥ h)
    rw [adjoint_dot, Matrix.mulVec_mulVec, hU, hh, ← hform] at hCS
    have hb : M * ((x ⬝ᵥ x) ^ 2) ≤ d * (R * (x ⬝ᵥ x)) := by
      calc
        _ ≤ M * (d * realForm N h) := mul_le_mul_of_nonneg_left hCS hM.le
        _ = d * (M * realForm N h) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcost hd
    rw [hDform, ← show d = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) from rfl]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hR).2
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hb]
  · let b := Uᵀ *ᵥ x
    by_cases hb : b = 0
    · rw [hDform]
      change b ⬝ᵥ b ≤ _
      simp only [hb, dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      exact mul_nonneg hM.le (dot_self_nonneg x)
    have hp := dot_self_pos hb
    have hu := hUbound b
    have hCS := dot_sq_le x (U *ᵥ b)
    rw [← adjoint_dot] at hCS
    change (b ⬝ᵥ b) ^ 2 ≤ (x ⬝ᵥ x) * ((U *ᵥ b) ⬝ᵥ (U *ᵥ b)) at hCS
    have haux := hCS.trans (mul_le_mul_of_nonneg_left hu (dot_self_nonneg x))
    rw [hDform]
    change b ⬝ᵥ b ≤ _
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [haux]

end Tridisk.RealGraded

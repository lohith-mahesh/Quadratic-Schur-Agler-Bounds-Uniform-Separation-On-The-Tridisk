import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic

/-! Weak duality for a finite pinned Gram test. The positive residual is
paired with the feasible Gram; the positive dual blocks are paired with
the contraction defects. -/

namespace Tridisk.Certificates.PinnedDual

open Matrix Finset
open scoped Matrix

private theorem trace_psd_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : 0 ≤ A.trace := by
  classical
  apply sum_nonneg
  intro i _
  have h := hA.2 (Pi.single i 1)
  simpa only [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul] using h

private theorem trace_product_psd_nonneg {ι : Type*} [Fintype ι]
    {A G : Matrix ι ι ℝ} (hA : A.PosSemidef) (hG : G.PosSemidef) : 0 ≤ (A*G).trace := by
  classical
  let H := hG.sqrt
  have hH : Hᴴ = H := hG.posSemidef_sqrt.isHermitian
  have h := trace_psd_nonneg (hA.conjTranspose_mul_mul_same H)
  rw [hH, Matrix.trace_mul_cycle, show H*H = G from hG.sqrt_mul_self,
    Matrix.trace_mul_comm] at h
  exact h

private theorem trace_vecMulVec {ι : Type*} [Fintype ι]
    (G : Matrix ι ι ℝ) (hG : G.IsHermitian) (c : ι → ℝ) :
    (vecMulVec c c * G).trace = c ⬝ᵥ (G *ᵥ c) := by
  have h (i j : ι) : G j i = G i j := by
    have he := congrArg (fun U : Matrix ι ι ℝ => U i j) hG
    simpa [Matrix.conjTranspose_apply] using he
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, mul_sum, h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

private theorem trace_conjugate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix ι κ ℝ) (Q : Matrix κ κ ℝ) (G : Matrix ι ι ℝ) :
    (S * Q * Sᵀ * G).trace = (Q * (Sᵀ * G * S)).trace := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm S]
  simp only [Matrix.mul_assoc]

theorem certificate_upper {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq ι] {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {o : ι} (ho : G o o = 1)
    (c : ι → ℝ) (C : ℝ) (P : Matrix ι κ ℝ) (S : τ → Matrix ι κ ℝ)
    (Q : τ → Matrix κ κ ℝ) (hQ : ∀ i, (Q i).PosSemidef)
    (hshift : ∀ i, (Pᵀ*G*P - (S i)ᵀ*G*S i).PosSemidef)
    (hres : (C • Matrix.diagonal (Pi.single o (1 : ℝ)) - vecMulVec c c +
      ∑ i, (S i*Q i*(S i)ᵀ - P*Q i*Pᵀ)).PosSemidef) :
    c ⬝ᵥ (G *ᵥ c) ≤ C := by
  let R := C • Matrix.diagonal (Pi.single o (1 : ℝ)) - vecMulVec c c +
    ∑ i, (S i*Q i*(S i)ᵀ - P*Q i*Pᵀ)
  have hR : 0 ≤ (R*G).trace := trace_product_psd_nonneg hres hG
  have hdiag : (Matrix.diagonal (Pi.single o (1 : ℝ)) * G).trace = 1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, ho, Pi.single_apply, ite_mul]
  have hparts (i : τ) :
      ((S i*Q i*(S i)ᵀ - P*Q i*Pᵀ)*G).trace ≤ 0 := by
    have h := trace_product_psd_nonneg (hQ i) (hshift i)
    rw [Matrix.mul_sub, Matrix.trace_sub] at h
    rw [Matrix.sub_mul, Matrix.trace_sub, trace_conjugate, trace_conjugate]
    exact sub_nonpos.mpr (sub_nonneg.mp h)
  have hsum : (∑ i, ((S i*Q i*(S i)ᵀ-P*Q i*Pᵀ)*G).trace) ≤ 0 :=
    sum_nonpos fun i _ => hparts i
  dsimp [R] at hR
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, hdiag, mul_one,
    trace_vecMulVec G hG.isHermitian] at hR
  simp only [Matrix.sub_mul, Matrix.trace_sub] at hsum
  linarith only [hR, hsum]

end Tridisk.Certificates.PinnedDual

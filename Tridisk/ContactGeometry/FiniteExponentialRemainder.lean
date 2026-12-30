import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic

/-! Uniform Taylor bounds for finite exponential sums with linear frequencies. -/

namespace Tridisk.ContactGeometry

open Complex

private theorem exponential_term_remainder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℂ) (x : E) (hx : ‖x‖≤1) (n : ℕ) :
    ‖exp (L x) - ∑ k ∈ Finset.range n, (L x)^k/(k.factorial:ℂ)‖ ≤
      (‖L‖^n*Real.exp ‖L‖)*‖x‖^n := by
  have h := L.le_opNorm x
  have hL : ‖L x‖≤‖L‖ :=
    h.trans (mul_le_of_le_one_right (norm_nonneg L) hx)
  calc
    _ ≤ ‖L x‖^n * Real.exp ‖L x‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp _ _
    _ ≤ (‖L‖*‖x‖)^n * Real.exp ‖L‖ :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h _) (Real.exp_le_exp.mpr hL)
        (Real.exp_nonneg _) (pow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)
    _ = _ := by rw [mul_pow]; ring

/-- A single order-`n` remainder constant for the unit ball in angle space. -/
theorem finite_exponential_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (f : ι → E →ₗ[ℝ] ℂ) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : E, ‖x‖≤1 →
      ‖(∑ i, c i * exp (f i x)) -
        ∑ i, c i * ∑ k ∈ Finset.range n, (f i x)^k/(k.factorial:ℂ)‖ ≤ C*‖x‖^n := by
  classical
  let L (i : ι) : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (f i)
  let C := ∑ i, ‖c i‖*(‖L i‖^n*Real.exp ‖L i‖)
  refine ⟨C,Finset.sum_nonneg (fun i _ => ?_),?_⟩
  · exact mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _))
  intro x hx
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  simp_rw [← mul_sub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (exponential_term_remainder (L i) x hx n) (norm_nonneg _)

/-- In particular the linear part uses first powers of the frequency. -/
theorem finite_exponential_linear_remainder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (f : ι → E →ₗ[ℝ] ℂ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : E, ‖x‖≤1 →
      ‖(∑ i, c i * exp (f i x)) - ∑ i, c i * (1+f i x)‖ ≤ C*‖x‖^2 := by
  simpa [Finset.sum_range_succ, Nat.factorial] using finite_exponential_remainder c f 2

/-- The quadratic part uses a factor of one half. -/
theorem finite_exponential_quadratic_remainder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (f : ι → E →ₗ[ℝ] ℂ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : E, ‖x‖≤1 →
      ‖(∑ i, c i * exp (f i x)) - ∑ i, c i * (1+f i x+(f i x)^2/2)‖ ≤ C*‖x‖^3 := by
  simpa [Finset.sum_range_succ, Nat.factorial] using finite_exponential_remainder c f 3

end Tridisk.ContactGeometry

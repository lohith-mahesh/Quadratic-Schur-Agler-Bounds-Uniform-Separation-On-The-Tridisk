import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! The ordinary coefficient-dual estimate for the nine nonconstant
monomials (three linear and six quadratic). -/

namespace Tridisk.ContactGeometry

open Finset

theorem coefficient_moment_error (a e : Fin 9 → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖e i‖ ≤ (if i.val < 3 then 46 else 14)*r) :
    ‖∑ i, a i*e i‖ ≤ 100 * Real.sqrt (∑ i, ‖a i‖^2) * r := by
  have hn (i : Fin 9) : 0 ≤ (if i.val < 3 then (46 : ℝ) else 14)*r := by
    split <;> positivity
  have he : ∑ i, ‖e i‖^2 ≤ (100*r)^2 := by
    calc
      _ ≤ ∑ i : Fin 9, ((if i.val < 3 then (46 : ℝ) else 14)*r)^2 :=
        sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) (hn i)).2 (h i)
      _ ≤ _ := by norm_num [Fin.sum_univ_succ]; nlinarith [sq_nonneg r]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖a i‖) (fun i => ‖e i‖)
  have ha : 0 ≤ ∑ i, ‖a i‖^2 := sum_nonneg fun i _ => sq_nonneg _
  have hh : (∑ i, ‖a i‖*‖e i‖)^2 ≤ (∑ i, ‖a i‖^2)*(100*r)^2 :=
    hc.trans (mul_le_mul_of_nonneg_left he ha)
  have hsq : (∑ i, ‖a i‖*‖e i‖) ≤ 100*Real.sqrt (∑ i, ‖a i‖^2)*r := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    have hsq := Real.sq_sqrt ha
    calc
      _ ≤ _ := hh
      _ = _ := by nlinarith only [congrArg (fun t : ℝ => 10000*r^2*t) hsq]
  exact ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])).trans hsq

theorem corrected_operator_square_bound {m B v z : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 9/5) (hB : |B| ≤ 1/1000)
    (hv : 0 ≤ v) (hv' : v ≤ 1/1000) (hz : 0 ≤ z)
    (h : z ≤ 3*m+3*v/(1-B)) : z^2 ≤ (3*m)^2+33*v := by
  have hBc := abs_le.mp hB
  have hc : 0 < (1-B) := by linarith
  have hc' : 3/(1-B) ≤ (151/50 : ℝ) :=
    (div_le_iff₀ hc).2 (by linarith)
  have hZ : z ≤ 3*m+(151/50 : ℝ)*v := by
    have hq := mul_le_mul_of_nonneg_right hc' hv
    linarith only [h, hq, show (3/(1-B))*v = 3*v/(1-B) by ring]
  have hh := (sq_le_sq₀ hz (by positivity)).2 hZ
  have h₁ := mul_le_mul_of_nonneg_right hm' hv
  have h₂ := mul_le_mul_of_nonneg_right hv' hv
  nlinarith only [hh, h₁, h₂, hv]

end Tridisk.ContactGeometry

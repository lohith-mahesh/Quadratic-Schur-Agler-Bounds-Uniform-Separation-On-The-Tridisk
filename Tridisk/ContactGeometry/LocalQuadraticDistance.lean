import Tridisk.ContactGeometry.LocalChartDistance

/-! An ordinary coefficient Euclidean norm controls the six quadratic
monomials uniformly on the torus. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset

private noncomputable def quadraticValues (z : Torus 3) : Fin 6 → ℂ :=
  ![z.val 0*z.val 0,z.val 1*z.val 1,z.val 2*z.val 2,
    z.val 0*z.val 1,z.val 0*z.val 2,z.val 1*z.val 2]

private noncomputable def sixCoefficients (a : Fin 17 → ℝ) : Fin 6 → ℂ :=
  let c := chartCoefficient a
  ![c 4,c 5,c 6,c 7,c 8,c 9]

theorem eval_chartQuadratic_le_distance (a : Fin 17 → ℝ) (z : Torus 3) :
    ‖eval z.val (chartQuadratic a)‖ ≤ Real.sqrt 6*chartDistance a := by
  let w := quadraticValues z
  let c := sixCoefficients a
  have hW (i : Fin 6) : ‖w i‖ = 1 := by
    fin_cases i <;> simp [w, quadraticValues, norm_mul, show ∀ i, ‖z.val i‖ = 1 from z.property]
  have he : eval z.val (chartQuadratic a) = ∑ i, c i*w i := by
    simp [chartQuadratic,c,w,sixCoefficients,quadraticValues,Fin.sum_univ_succ]
    ring
  have hbound : ‖∑ i, c i*w i‖ ≤ ∑ i, ‖c i‖ := by
    simpa [norm_mul,hW] using norm_sum_le univ (fun i => c i*w i)
  have hC : (∑ i, ‖c i‖)^2 ≤ 6 * ∑ i, ‖c i‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 6 => (1 : ℝ)) (fun i => ‖c i‖)
  have hD : (chartDistance a)^2 = ∑ j, (a j)^2 := by
    unfold chartDistance
    exact Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hQ : ∑ i, ‖c i‖^2 ≤ (chartDistance a)^2 := by
    rw [hD, ← chart_coefficient_sum_sq]
    let e : Fin 6 ↪ Fin 10 := ⟨fun i => ⟨i.val+4, by omega⟩, fun i j h =>
      Fin.ext (by have hh := congrArg Fin.val h; dsimp at hh; omega)⟩
    have hce (i : Fin 6) : c i = chartCoefficient a (e i) := by fin_cases i <;> rfl
    calc
      ∑ i, ‖c i‖^2 = ∑ i ∈ (univ : Finset (Fin 6)).map e, ‖chartCoefficient a i‖^2 := by
        rw [Finset.sum_map]
        simp only [hce]
      _ ≤ ∑ i : Fin 10, ‖chartCoefficient a i‖^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg ‖chartCoefficient a i‖)
  rw [he]
  refine hbound.trans ((sq_le_sq₀ (by positivity) (by unfold chartDistance; positivity)).1 ?_)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  exact hC.trans (mul_le_mul_of_nonneg_left hQ (by norm_num))

theorem chartQuadratic_add (a b : Fin 17 → ℝ) :
    chartQuadratic (a+b) = chartQuadratic a+chartQuadratic b := by
  simp [chartQuadratic, chartCoefficient_add, map_add, add_mul]
  ring

theorem local_orbit_variation_error (k e : Fin 17 → ℝ) (z : Torus 3) :
    ‖eval z.val (chartQuadratic k)‖^2 -
        12*chartDistance k*chartDistance e ≤ ‖eval z.val (chartQuadratic (k+e))‖^2 := by
  let u := eval z.val (chartQuadratic k)
  let v := eval z.val (chartQuadratic e)
  rw [chartQuadratic_add, map_add]
  change ‖u‖^2 - 12*chartDistance k*chartDistance e ≤ ‖u+v‖^2
  have h₁ := norm_sub_le (u+v) v
  rw [add_sub_cancel_right] at h₁
  have h₂ := norm_add_le u v
  have hdiff : |‖u+v‖-‖u‖| ≤ ‖v‖ := by
    rw [abs_le]; constructor <;> linarith
  have hU := eval_chartQuadratic_le_distance k z
  have hV := eval_chartQuadratic_le_distance e z
  have hUV := mul_le_mul hU hV (norm_nonneg _) (by unfold chartDistance; positivity)
  rw [mul_mul_mul_comm (Real.sqrt 6), ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at hUV
  have h : ‖u‖^2 - 2*‖u‖*‖v‖ ≤ ‖u+v‖^2 := by
    have ht := mul_le_mul_of_nonneg_left (abs_le.mp hdiff).1 (norm_nonneg u)
    nlinarith only [ht, sq_nonneg (‖u+v‖-‖u‖)]
  nlinarith only [h,hUV]

end Tridisk.ContactGeometry

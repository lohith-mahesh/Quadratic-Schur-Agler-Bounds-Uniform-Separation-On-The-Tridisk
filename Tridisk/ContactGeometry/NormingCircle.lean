import Tridisk.ContactGeometry.NormingAxisMiddleChart
import Tridisk.ContactGeometry.ContactNormalization
import Tridisk.ContactGeometry.NormingAxisEndpoints
import Tridisk.Foundations.Constants
import Mathlib.Tactic.LinearCombination

/-! The reduction from a whole norming axis to the positive-weight
saturated bound, including elimination of zero weights by an explicit
convex limit on each operator test. -/

namespace Tridisk.ContactGeometry

open MvPolynomial
open scoped ENNReal Matrix.L2OpNorm

abbrev SaturatedAxisScalarBound (w : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ z : Torus 3, ‖∑ i, (w i : ℂ) * z.val i‖ + ‖eval z.val (quadraticPolynomial B)‖ ≤ 1

/-- The positive-weight matrix representation transfers to the actual
operator evaluation, with the first homogeneous coordinate pinned. -/
theorem axisMiddle_schurAgler_le_of_factorization
    (w : Fin 3 → ℝ) (B Cmat : Matrix (Fin 3) (Fin 3) ℂ)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (hC : ‖Cmat‖ ≤ 19/20)
    (hrep : ∀ z : Torus 3,
      let S := ∑ i, (w i : ℂ)*z.val i
      eval z.val (quadraticPolynomial B) =
        ∑ i, ∑ j, Cmat i j*((Real.sqrt (w i) : ℂ)*(z.val i-S))*
          ((Real.sqrt (w j) : ℂ)*(z.val j-S))) :
    schurAglerNorm (axisMiddlePolynomial w B) ≤ ENNReal.ofReal (461/380) := by
  have hEq : axisMiddlePolynomial w B =
      X 0 * axisSaturatedLinear w + axisSaturatedQuadratic w Cmat := by
    apply polynomial_eq_of_torus_eval_eq
    intro z
    let Z : Torus 3 := ⟨Fin.cases 1 (fun i => z.val i.succ),
      fun i => Fin.cases (by simp) (fun k => z.property k.succ) i⟩
    have hS : eval z.val (axisSaturatedLinear w) =
        ∑ i, (w i : ℂ)*Z.val i := by
      rw [eval_axisSaturatedLinear]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Z,Fin.cases_zero,Fin.cases_succ,mul_one]
    have hZ (i : Fin 3) : eval z.val (transverseCoordinates i) = Z.val i := by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [transverseCoordinates,Z]
    simp only [axisMiddlePolynomial,map_add,map_mul,eval_rename,eval_pinLift]
    congr 1
    change eval Z.val (quadraticPolynomial B) = _
    rw [hrep Z]
    simp only [axisSaturatedQuadratic,axisSaturatedDeviation,map_sum,map_mul,map_sub,
      eval_C,hZ,hS]
  rw [hEq]
  exact axisSaturated_schurAgler_le Cmat w hw hW hC

private theorem equalWeight_scalar_le (z : Torus 3) :
    ‖∑ i : Fin 3, (1/3 : ℂ)*z.val i‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ _ : Fin 3, (1/3 : ℝ) := Finset.sum_congr rfl fun i _ => by
      rw [norm_mul,z.property i,mul_one,norm_div,norm_one]
      norm_num
    _ ≤ 1 := by norm_num

private theorem axisMiddlePolynomial_convex
    (w v : Fin 3 → ℝ) (B D : Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ) :
    axisMiddlePolynomial (fun i => (1-t)*w i+t*v i)
      (fun i j => (1-t : ℝ)*B i j+(t : ℝ)*D i j) =
      C ((1-t : ℝ) : ℂ)*axisMiddlePolynomial w B+C (t : ℂ)*axisMiddlePolynomial v D := by
  apply MvPolynomial.funext
  intro z
  simp only [axisMiddlePolynomial, map_add, map_mul, eval_X, eval_C, eval_axisSaturatedLinear,
    eval_rename, eval_pinLift, eval_quadraticPolynomial, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  push_cast
  ring

theorem axisMiddle_schurAgler_le_of_positive
    (positive : ∀ (w : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ), B.IsSymm →
      (∀ i, 0 < w i) → (∑ i, w i) = 1 → SaturatedAxisScalarBound w B →
      schurAglerNorm (axisMiddlePolynomial w B) ≤ ENNReal.ofReal (461/380))
    (w : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ) (hB : B.IsSymm)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (hscalar : SaturatedAxisScalarBound w B) :
    schurAglerNorm (axisMiddlePolynomial w B) ≤ ENNReal.ofReal (461/380) := by
  let v : Fin 3 → ℝ := fun _ => 1/3
  let D : Matrix (Fin 3) (Fin 3) ℂ := 0
  have hv : ∀ i, 0 < v i := fun _ => by norm_num [v]
  have hvsum : (∑ i, v i) = 1 := by norm_num [v, Fin.sum_univ_succ]
  have hDsym : D.IsSymm := by simp [D,Matrix.IsSymm]
  have hvscalar : SaturatedAxisScalarBound v D := by
    intro z
    simpa [v,D,quadraticPolynomial] using equalWeight_scalar_le z
  have hR := positive v D hDsym hv hvsum hvscalar
  refine sSup_le ?_
  rintro _ ⟨E,g,hE,hEc,T,rfl⟩
  letI := g
  letI := hE
  letI := hEc
  let p := axisMiddlePolynomial w B
  let R := axisMiddlePolynomial v D
  let n := ‖evaluate p T‖
  let c : ℝ := 461/380
  have hc : 0 ≤ c := by norm_num [c]
  apply ENNReal.ofReal_le_ofReal
  change n ≤ c
  have hR' : ‖evaluate R T‖ ≤ c :=
    (ENNReal.ofReal_le_ofReal_iff hc).mp ((evaluation_le_schurAglerNorm R T).trans hR)
  have hnear (t : ℝ) (ht : 0 < t) (ht' : t < 1) : (1-t)*n ≤ c+t*c := by
    let wt (i : Fin 3) := (1-t)*w i+t*v i
    let Bt : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (1-t : ℝ)*B i j+(t : ℝ)*D i j
    have hsym : Bt.IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply,Bt,hB.apply i j,hDsym.apply i j]
    have hwt (i : Fin 3) : 0 < wt i :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) (hw i)) (mul_pos ht (hv i))
    have hsum : (∑ i, wt i) = 1 := by
      simp only [wt,Finset.sum_add_distrib,← Finset.mul_sum,hW,hvsum]
      ring
    have htScalar : SaturatedAxisScalarBound wt Bt := by
      intro z
      let F (q : Fin 3 → ℝ) := ∑ i, (q i : ℂ)*z.val i
      let G (R : Matrix (Fin 3) (Fin 3) ℂ) := eval z.val (quadraticPolynomial R)
      have hF : F wt = (1-t : ℝ)*F w+(t : ℝ)*F v := by
        simp only [F,wt,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
        push_cast
        ring
      have hG : G Bt = (1-t : ℝ)*G B+(t : ℝ)*G D := by
        simp only [G,Bt,eval_quadraticPolynomial,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
        push_cast
        ring
      change ‖F wt‖+‖G Bt‖ ≤ 1
      rw [hF,hG]
      have hFn := norm_add_le ((1-t : ℝ)*F w) ((t : ℝ)*F v)
      have hGn := norm_add_le ((1-t : ℝ)*G B) ((t : ℝ)*G D)
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht'.le),abs_of_nonneg ht.le] at hFn hGn
      exact (add_le_add hFn hGn).trans (by
        have h₁ := mul_le_mul_of_nonneg_left (hscalar z) (sub_nonneg.mpr ht'.le)
        have h₂ := mul_le_mul_of_nonneg_left (hvscalar z) ht.le
        dsimp [F,G]
        linarith [h₁,h₂])
    have hq := positive wt Bt hsym hwt hsum htScalar
    have hev : evaluate (axisMiddlePolynomial wt Bt) T =
          ((1-t : ℝ) : ℂ) • evaluate p T + (t : ℂ) • evaluate R T := by
      rw [axisMiddlePolynomial_convex]
      simp only [p,R,← evaluationHom_eq_evaluate,map_add,map_mul,← MvPolynomial.algebraMap_eq,
        AlgHom.commutes,Algebra.smul_def]
    have htest := (ENNReal.ofReal_le_ofReal_iff hc).mp
      ((evaluation_le_schurAglerNorm (axisMiddlePolynomial wt Bt) T).trans hq)
    have htri := norm_sub_le (evaluate (axisMiddlePolynomial wt Bt) T) ((t : ℂ) • evaluate R T)
    rw [hev] at htest
    rw [hev,add_sub_cancel_right] at htri
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht'.le),abs_of_nonneg ht.le] at htri
    exact htri.trans (add_le_add htest (mul_le_mul_of_nonneg_left hR' ht.le))
  by_cases hnc : n ≤ c
  · exact hnc
  exfalso
  have hn : c < n := lt_of_not_ge hnc
  let t := min (1/2 : ℝ) ((n-c)/(2*(n+c+1)))
  have hD : 0 < 2*(n+c+1) := by
    have hN : 0 ≤ n := norm_nonneg _
    positivity
  have ht : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hn) hD)
  have ht' : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : t*(2*(n+c+1)) ≤ n-c :=
    (le_div_iff₀ hD).mp (min_le_right (1/2 : ℝ) ((n-c)/(2*(n+c+1))))
  have hbig := hnear t ht ht'
  nlinarith only [hbig,hsmall,ht,hn]

theorem normingAxis_schurAgler_le_of_positive
    (positive : ∀ (w : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ), B.IsSymm →
      (∀ i, 0 < w i) → (∑ i, w i) = 1 → SaturatedAxisScalarBound w B →
      schurAglerNorm (axisMiddlePolynomial w B) ≤ ENNReal.ofReal (461/380))
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2) (h0 : eval (fun _ => 1) p = 1)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val p‖ ≤ 1)
    (haxis : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖eval (axisPoint ζ) p‖ = 1) :
    schurAglerNorm p ≤ ENNReal.ofReal (461/380) := by
  obtain ⟨b,A,hA,rfl⟩ := exists_centeredQuadratic_of_contact p hp h0
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (461/380) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  rcases normingAxis_coefficient_cases b A hA h haxis with
    ⟨hb,h00,h0j⟩ | ⟨hb,h00,h0j⟩ | ⟨_,h00⟩
  · exact (normingAxis_degreeZero_schurAgler_le b A hA hb h00 h0j h).trans h1
  · obtain ⟨w,B,hB,hw,hW,hscalar,hP⟩ := axisMiddleChart_of_degreeOne b A hA hb h00 h0j h
    rw [hP]
    exact axisMiddle_schurAgler_le_of_positive positive w B hB hw hW hscalar
  · exact (normingAxis_degreeTwo_schurAgler_le b A h00 h).trans h1

theorem normingAxis_bound_lt_gamma : (461/380 : ℝ) < gamma := by
  have hs : (7/2 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hg := gamma_sq
  by_contra! hn
  have hh := (sq_le_sq₀ gamma_pos.le (by norm_num : (0:ℝ) ≤ 461/380)).mpr hn
  nlinarith

/-- Restore the original coordinate and torus phases in the whole-axis
bound. The only separate input is the positive-weight saturated theorem. -/
theorem wholeNormingCircle_schurAgler_le_of_positive
    (positive : ∀ (w : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ), B.IsSymm →
      (∀ i, 0 < w i) → (∑ i, w i) = 1 → SaturatedAxisScalarBound w B →
      schurAglerNorm (axisMiddlePolynomial w B) ≤ ENNReal.ofReal (461/380))
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val p‖ ≤ 1)
    (i : Fin 3) (z : Torus 3)
    (haxis : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖eval (Function.update z.val i ζ) p‖ = 1) :
    schurAglerNorm p ≤ ENNReal.ofReal (461/380) := by
  let e := Equiv.swap (0 : Fin 3) i
  let r (j : Fin 3) := z.val (e j)
  let u := eval z.val p
  have he (j : Fin 3) : e (e j) = j := Equiv.swap_apply_self 0 i j
  have hr (j : Fin 3) : ‖r j‖ = 1 := z.property (e j)
  have hu : ‖u‖ = 1 := by
    have hupdate : Function.update z.val i (z.val i) = z.val := by
      funext j
      by_cases hj : j=i <;> simp [Function.update,hj]
    simpa only [u,hupdate] using haxis (z.val i) (z.property i)
  let q := C ((starRingEnd ℂ) u)*coordinateScale r (rename e p)
  have hEval (v : Fin 3 → ℂ) :
      eval v q = (starRingEnd ℂ) u * eval (fun j => z.val j * v (e j)) p := by
    simp [q, eval_coordinateScale, eval_rename, Function.comp_def,r,he]
  have hqDeg : q.totalDegree ≤ 2 := by
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C,zero_add]
    exact (contactNormalization_coordinateScale_degree_le _ _).trans
      ((totalDegree_rename_le _ _).trans hp)
  have hqOne : eval (fun _ => 1) q = 1 := by
    simp only [hEval,mul_one]
    change (starRingEnd ℂ) u * u = 1
    rw [← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,hu,one_pow,Complex.ofReal_one]
  have hqClosed (v : ClosedPolydisk 3) : ‖eval v.val q‖ ≤ 1 := by
    have hv (j : Fin 3) : ‖z.val j*v.val (e j)‖ ≤ 1 := by
      rw [norm_mul,z.property j,one_mul]
      exact v.property (e j)
    have h' := h ⟨fun j => z.val j*v.val (e j),hv⟩
    simpa [hEval,norm_mul,Complex.norm_conj,hu] using h'
  have hqAxis (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
      ‖eval (axisPoint ζ) q‖ = 1 := by
    rw [hEval,norm_mul,Complex.norm_conj,hu,one_mul]
    have hfun :
        (fun j => z.val j * axisPoint ζ (e j)) =
          Function.update z.val i (z.val i*ζ) := by
      funext j
      by_cases hj : j=i
      · subst j
        simp [e,axisPoint]
      · have hne : e j ≠ 0 := by
          intro hzero
          apply hj
          have hh := congrArg e hzero
          simpa [he j,e] using hh
        have hpoint (k : Fin 3) : k ≠ 0 → axisPoint ζ k = 1 := by
          refine Fin.cases (fun hn => False.elim (hn rfl)) (fun _ _ => ?_) k
          simp [axisPoint]
        rw [hpoint _ hne,mul_one,Function.update_of_ne hj]
    rw [hfun]
    exact haxis _ (by rw [norm_mul,z.property,hζ,one_mul])
  have hnorm := normingAxis_schurAgler_le_of_positive positive q hqDeg hqOne hqClosed hqAxis
  have hrename : rename e (rename e p) = p := by
    rw [rename_rename,show (e ∘ e : Fin 3 → Fin 3) = id by funext j; exact he j,rename_id]
    rfl
  have hinv : schurAglerNorm (rename e p) = schurAglerNorm p := by
    apply le_antisymm (schurAglerNorm_rename_le _ _)
    calc
      _ = schurAglerNorm (rename e (rename e p)) := by rw [hrename]
      _ ≤ _ := schurAglerNorm_rename_le _ _
  simpa [q,schurAglerNorm_const_mul,schurAglerNorm_coordinateRotation _ _ hr,
    Complex.norm_conj,hu,hinv] using hnorm

end Tridisk.ContactGeometry


import Tridisk.ContactGeometry.ContactPhase
import Tridisk.ContactGeometry.QuadraticDegreeComponents
import Tridisk.ContactGeometry.SaturatedVariance
import Mathlib.Topology.ClusterPt

/-! Real-form estimate for the homogeneous quadratic over a saturated linear
face. A Cayley path and its exact variance avoid second-derivative conventions. -/

namespace Tridisk.ContactGeometry

open Matrix MvPolynomial Complex Set
open scoped Matrix ComplexConjugate

private theorem eval_lin_change_coordinate {d : ℕ} (l z : Fin d → ℂ) (i : Fin d) (t : ℂ) :
    eval (Function.update z i (z i*t)) (linearComponent l) =
      eval z (linearComponent l) + (l i * z i)*(t-1) := by
  simp only [eval_linearComponent]
  have hh (j : Fin d) : l j * Function.update z i (z i*t) j =
      l j*z j + (if j = i then (l i*z i)*(t-1) else 0) := by
    by_cases hj : j=i
    · subst j
      simp
      ring
    · simp [Function.update_of_ne hj,hj]
  simp [hh,Finset.sum_add_distrib]

/-- Saturation of a positive-coefficient linear component forces the quadratic
coefficient matrix to annihilate the all-ones vector. -/
theorem saturated_row_zero {d : ℕ} (w : Fin d → ℝ) (hw : ∑ i, w i = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsSymm)
    (h : polydiskNorm (linearComponent (fun i => (w i : ℂ)) + quadraticPolynomial A) ≤ 1) :
    A *ᵥ (1 : Fin d → ℂ) = 0 := by
  let l : Fin d → ℂ := fun i => (w i : ℂ)
  let z : Torus d := ⟨1, by intro i; simp⟩
  let q := quadraticPolynomial A
  have hL : eval z.val (linearComponent l) = 1 := by
    simp only [eval_linearComponent,z,Pi.one_apply,mul_one,l]
    exact_mod_cast hw
  have hQ : eval z.val q = 0 := by
    apply norm_eq_zero.mp
    have H := noConstant_pointwise l A h z
    rw [hL,norm_one] at H
    linarith [norm_nonneg (eval z.val q)]
  funext i
  let v := (A *ᵥ (1 : Fin d → ℂ)) i
  have H (σ : ℂ) (hσ : ‖σ‖ = 1) : ((w i : ℂ) + σ*2*v).im=0 := by
    apply (diskContactDerivative (σ*A i i) ((w i : ℂ)+σ*2*v) ?_).1
    intro t ht
    let u := Function.update z.val i (z.val i*t)
    have hu : u ∈ ClosedPolydisk d := by
      intro j
      by_cases he : j=i
      · subst j
        simpa [u,z] using ht
      · simp [u,z,Function.update_of_ne he]
    have he :
        1+((w i : ℂ)+σ*2*v)*(t-1)+σ*A i i*(t-1)^2 =
        eval u (linearComponent l)+σ*eval u q := by
      rw [show eval u (linearComponent l)=_ from eval_lin_change_coordinate l z.val i t,
        show eval u q=_ from eval_quadratic_coordinate_slice A hA z.val i t,hL,hQ]
      simp only [z,l,Pi.one_apply,mul_one,one_pow,zero_add]
      dsimp [v]
      ring
    rw [he]
    calc
      _ ≤ ‖eval u (linearComponent l) + σ*eval u q‖ := Complex.re_le_norm _
      _ ≤ ‖eval u (linearComponent l)‖ + ‖eval u q‖ := by
        simpa [norm_mul,hσ] using norm_add_le (eval u (linearComponent l)) (σ*eval u q)
      _ ≤ _ := noConstant_pointwise_closed l A h ⟨u,hu⟩
  have h1 := H 1 norm_one
  have hI := H Complex.I (by simp)
  change v = 0
  apply Complex.ext <;> simp [Complex.add_im,Complex.mul_im,Complex.mul_re] at h1 hI <;>
    simp <;> linarith

private theorem eval_quad_dot {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (z : Fin d → ℂ) :
    eval z (quadraticPolynomial A) = z ⬝ᵥ A *ᵥ z := by
  rw [eval_quadraticPolynomial]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- The homogeneous quadratic is invariant under translation in the null
all-ones direction, and scales by the square of the scalar. -/
theorem eval_null_ones_affine {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsSymm) (ha : A *ᵥ (1 : Fin d → ℂ) = 0)
    (c t : ℂ) (v : Fin d → ℂ) :
    eval (fun i => c+t*v i) (quadraticPolynomial A) = t^2*eval v (quadraticPolynomial A) := by
  rw [eval_quad_dot,eval_quad_dot]
  have he : (fun i => c+t*v i) = c • (1 : Fin d → ℂ) + t • v := by
    ext i
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ha, smul_zero, zero_add,
    add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
  have hnull : (1 : Fin d → ℂ) ⬝ᵥ A *ᵥ v=0 := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hA.eq,ha, zero_dotProduct]
  simp [hnull,smul_eq_mul,pow_two,mul_assoc]

private theorem cayley_den_ne (t u : ℝ) : 1-(t : ℂ)*I*(u : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp [Complex.sub_re,Complex.mul_re,Complex.mul_im] at hr

/-- On a positive-weight saturated linear face the quadratic obeys the
real-direction variance inequality. -/
theorem saturated_weighted_real_form {d : ℕ} (w : Fin d → ℝ) (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i,w i=1)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsSymm)
    (h : polydiskNorm (linearComponent (fun i => (w i : ℂ)) + quadraticPolynomial A) ≤ 1)
    (u : Fin d → ℝ) :
    ‖eval (fun i => (u i : ℂ)) (quadraticPolynomial A)‖ ≤
      (∑ i, w i*(u i-∑ j,w j*u j)^2)/2 := by
  let q := quadraticPolynomial A
  let l (i : Fin d) := (w i : ℂ)
  let H (t : ℝ) (i : Fin d) := (2*I*(u i : ℂ))/(1-(t : ℂ)*I*(u i : ℂ))
  let z (t : ℝ) (i : Fin d) := 1+(t : ℂ)*H t i
  have hZ (t : ℝ) (i : Fin d) : ‖z t i‖=1 := by
    have he : z t i = (1+(t : ℂ)*I*(u i : ℂ))/(1-(t : ℂ)*I*(u i : ℂ)) := by
      dsimp [z,H]
      field_simp [cayley_den_ne t (u i)]
      ring
    have hconj : conj (1-(t : ℂ)*I*(u i : ℂ)) = 1+(t : ℂ)*I*(u i : ℂ) := by
      simp only [map_sub,map_one,map_mul,Complex.conj_ofReal,Complex.conj_I]
      ring
    rw [he,← hconj,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (cayley_den_ne _ _))]
  let m (t : ℝ) := weightedMean w (z t)
  have hM (t : ℝ) : m t = 1+(t : ℂ)*weightedMean w (H t) := by
    have hW : (∑ i, (w i : ℂ))=1 := by exact_mod_cast hw₁
    simp only [m,weightedMean,z,smul_eq_mul,mul_add,mul_one,Finset.sum_add_distrib,hW,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  let F (t : ℝ) := (1+‖m t‖)*‖eval (H t) q‖
  let K (t : ℝ) := ∑ i, ‖weightedCenter w (H t) i‖^2
  have hK (t : ℝ) :
      t^2*K t = 1-‖m t‖^2 := by
    have hC (i : Fin d) : weightedCenter w (z t) i = (t : ℂ)*weightedCenter w (H t) i := by
      change (Real.sqrt (w i) : ℂ)*(z t i - m t) = _
      rw [hM]
      dsimp [weightedCenter,z]
      ring
    have hv := weightedCenter_sum_norm_sq w hw₀ hw₁ (z t)
    simp only [hC,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum,
      hZ,one_pow,mul_one,hw₁] at hv
    exact hv
  have hF (t : ℝ) (ht : t ≠ 0) : F t ≤ K t := by
    let a : Torus d := ⟨z t,hZ t⟩
    have Hbound := noConstant_pointwise l A h a
    have hM' : eval (z t) (linearComponent l)=m t := by
      simp [m,weightedMean,eval_linearComponent,l,smul_eq_mul]
    change ‖eval (z t) (linearComponent l)‖ + ‖eval (z t) q‖ ≤ 1 at Hbound
    have hrow := saturated_row_zero w hw₁ A hA h
    rw [hM',show eval (z t) q=_ from eval_null_ones_affine A hA hrow 1 (t:ℂ) (H t),
      norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at Hbound
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ht)
    rw [hK]
    have hh := mul_le_mul_of_nonneg_right Hbound (show 0 ≤ 1+‖m t‖ by positivity)
    dsimp [F]
    nlinarith only [hh]
  have cH (i : Fin d) : Continuous (fun t => H t i) := by
    dsimp [H]
    exact continuous_const.div (by fun_prop) (fun t => cayley_den_ne t (u i))
  have cZ (i : Fin d) : Continuous (fun t => z t i) := by dsimp [z]; fun_prop
  have cm : Continuous m := by
    dsimp [m,weightedMean]
    exact continuous_finset_sum _ (fun i _ => by fun_prop)
  have cF : Continuous F := by
    dsimp [F]
    exact (continuous_const.add cm.norm).mul
      (((continuous_scalar_eval q).comp (continuous_pi cH)).norm)
  have cK : Continuous K := by
    dsimp [K,weightedCenter,weightedMean]
    apply continuous_finset_sum
    intro i _
    fun_prop
  have hzero : F 0 ≤ K 0 := (isClosed_le cF cK).closure_subset_iff.mpr
      (show ({0}ᶜ : Set ℝ) ⊆ {t | F t ≤ K t} from fun t ht => hF t ht)
      ((dense_compl_singleton (0:ℝ)).closure_eq.symm ▸ Set.mem_univ 0)
  have hM0 : m 0=1 := by rw [hM]; simp
  have hH0 (i : Fin d) : H 0 i = (2*I)*(u i : ℂ) := by simp [H]
  have hQ0 : eval (H 0) q = (2*I)^2*eval (fun i => (u i : ℂ)) q := by
    change eval (H 0) (quadraticPolynomial A) =
      (2*I)^2*eval (fun i => (u i : ℂ)) (quadraticPolynomial A)
    simp only [eval_quadraticPolynomial,hH0,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  let μ := ∑ i,w i*u i
  have hMean : weightedMean w (H 0) = 2*I*(μ : ℂ) := by
    simp only [weightedMean,hH0,smul_eq_mul,μ,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hW0 (i : Fin d) : weightedCenter w (H 0) i = 2*I*((Real.sqrt (w i)*(u i-μ) : ℝ) : ℂ) := by
    simp only [weightedCenter,smul_eq_mul,hH0,hMean]
    push_cast
    ring
  have hK0 : K 0 = 4*(∑ i,w i*(u i-μ)^2) := by
    simp only [K,hW0,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw₀ _),sq_abs,← Finset.mul_sum]
    norm_num
  have hF0 : F 0 = 8*‖eval (fun i => (u i : ℂ)) q‖ := by
    simp only [F,hM0,norm_one,hQ0,norm_mul,norm_pow,Complex.norm_I,mul_one]
    norm_num
    ring
  rw [hF0,hK0] at hzero
  linarith

end Tridisk.ContactGeometry

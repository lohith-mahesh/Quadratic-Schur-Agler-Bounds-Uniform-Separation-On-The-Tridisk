import Tridisk.ContactGeometry.QuadraticDegreeComponents
import Tridisk.ContactGeometry.SaturatedVariance
import Tridisk.ContactGeometry.SaturationGeometry
import Tridisk.ContactGeometry.TakagiCorners

/-! A high Takagi vector in the weighted real plane supplies a torus test
via its three-point circumcircle. -/

namespace Tridisk.ContactGeometry

open Matrix MvPolynomial Complex
open scoped Matrix Matrix.L2OpNorm ComplexConjugate

theorem weightedMean_affine {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∑ i,w i=1)
    (z : ι → ℂ) (a b : ℂ) :
    weightedMean w (fun i => a+b*z i)=a+b*weightedMean w z := by
  have hW : (∑ i, (w i : ℂ))=1 := by exact_mod_cast hw
  simp only [weightedMean,smul_eq_mul,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hW,one_mul,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

noncomputable def weightedCenterEuclidean {d : ℕ} (w : Fin d → ℝ) (z : Fin d → ℂ) :
    EuclideanSpace ℂ (Fin d) := (WithLp.equiv 2 (Fin d → ℂ)).symm (weightedCenter w z)

theorem weightedCenter_torus_norm_sq {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i,0≤w i)
    (hW : ∑ i,w i=1) (z : Torus d) :
    ‖weightedCenterEuclidean w z.val‖^2 = 1-‖weightedMean w z.val‖^2 := by
  rw [weightedCenterEuclidean,PiLp.norm_sq_eq_of_L2]
  have hz (i : Fin d) : ‖z.val i‖=1 := z.property i
  simpa only [hz,one_pow,mul_one,hW] using weightedCenter_sum_norm_sq w hw hW z.val

private theorem phase_real_of_collinear (w : Fin 3 → ℝ) (hw : ∀ i, 0<w i)
    (x : EuclideanSpace ℂ (Fin 3)) (hx : ‖x‖=1)
    (z : Fin 3 → ℂ) (hz : ∀ i,z i=x i/(Real.sqrt (w i) : ℂ))
    (hcol : ∀ i j, (z i*conj (z j)).im=0) :
    ∃ ρ : ℂ, ‖ρ‖=1 ∧ ∀ i,(ρ*x i).im=0 := by
  have hex : ∃ j, x j ≠ 0 := by
    by_contra! hh
    have he : x=0 := by ext i; exact hh i
    simp [he] at hx
  obtain ⟨j,hj⟩ := hex
  have hzj : z j ≠ 0 := by rw [hz]; exact div_ne_zero hj (by exact_mod_cast (Real.sqrt_pos.mpr (hw j)).ne')
  let ρ := aligningPhase (z j)
  refine ⟨ρ,aligningPhase_unit _,?_⟩
  intro i
  have hki : (Real.sqrt (w i) : ℂ)*z i=x i := by
    rw [hz,mul_div_cancel₀ _ (by exact_mod_cast (Real.sqrt_pos.mpr (hw i)).ne')]
  have e : ρ*x i = ((Real.sqrt (w i)/‖z j‖ : ℝ) : ℂ)*(z i*conj (z j)) := by
    rw [← hki]
    simp only [ρ,aligningPhase,if_neg hzj,Complex.ofReal_div]
    ring
  simp [e,Complex.mul_im,hcol i j]

/-- A unit Takagi vector with value above one half, orthogonal to the weighted
constant direction, is a positive multiple of a torus-centered vector. -/
theorem weighted_torus_of_takagi (w : Fin 3 → ℝ) (hw : ∀ i,0<w i) (hW : ∑ i,w i=1)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsSymm)
    (he : A *ᵥ (fun i => (Real.sqrt (w i) : ℂ)) = 0)
    (hreal : ∀ v : Fin 3 → ℝ, ‖matrixQuadratic A (fun i => (v i : ℂ))‖ ≤ (∑ i,(v i)^2)/2)
    (x : EuclideanSpace ℂ (Fin 3)) (hx : ‖x‖=1) (hr : 1/2<‖A‖)
    (hAx : A *ᵥ (x : Fin 3 → ℂ) = (‖A‖ : ℂ) • pointwiseConj x) :
    ∃ z : Torus 3, ∃ t : ℝ, 0<t ∧
      weightedCenterEuclidean w z.val = (t : ℂ) • x := by
  let r := ‖A‖
  let e (i : Fin 3) := (Real.sqrt (w i) : ℂ)
  let p (i : Fin 3) := x i / e i
  have he₀ (i : Fin 3) : e i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw i)).ne'
  have hdot : e ⬝ᵥ A *ᵥ (x : Fin 3 → ℂ) = 0 := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hA.eq,show A *ᵥ e=0 from he,
      zero_dotProduct]
  have hsx : e ⬝ᵥ pointwiseConj x=0 := by
    rw [hAx,dotProduct_smul,smul_eq_mul] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left (by exact_mod_cast (show 0<r by linarith).ne')
  have hex : e ⬝ᵥ (x : Fin 3 → ℂ)=0 := by
    have H := congrArg (conj : ℂ → ℂ) hsx
    simpa [dotProduct,e,map_sum,map_mul,pointwiseConj] using H
  have hmean : weightedMean w p = 0 := by
    rw [← hex]
    simp only [weightedMean,smul_eq_mul,dotProduct,p]
    apply Finset.sum_congr rfl
    intro i _
    have hsq : e i ^ 2=(w i : ℂ) := by
      dsimp [e]
      exact_mod_cast (Real.sq_sqrt (hw i).le)
    rw [← hsq]
    field_simp [he₀ i]
    ring
  have hdet : circumcircleDet (p 0) (p 1) (p 2) ≠ 0 := by
    intro hflat
    have hcol := im_pair_eq_zero_of_weighted_det_zero p w hW (by simpa [weightedMean,smul_eq_mul] using hmean) hflat
    obtain ⟨ρ,hρ,hρx⟩ := phase_real_of_collinear w hw x hx p (fun _ => rfl) hcol
    let v (i : Fin 3) := (ρ*x i).re
    have hv : (fun i => (v i : ℂ) : EuclideanSpace ℂ (Fin 3)) = ρ • x := by
      ext i
      apply Complex.ext <;> simp [v,PiLp.smul_apply,smul_eq_mul,hρx i]
    have hn : (∑ i, (v i)^2)=1 := by
      have H := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => ‖z‖^2) hv
      simpa [PiLp.norm_sq_eq_of_L2,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_smul,hρ,hx] using H
    have H := hreal v
    rw [hv,matrixQuadratic_smul,matrixQuadratic_takagi A x r hAx,norm_mul,norm_pow,hρ,
      one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),hx,one_pow,
      mul_one,hn] at H
    linarith
  obtain ⟨c,R,hR,h0,h1,h2⟩ := exists_circumcircle_of_det_ne_zero _ _ _ hdet
  have hpr (i : Fin 3) : ‖p i-c‖=R := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  let z : Torus 3 := ⟨fun i => (p i-c)/(R : ℂ), fun i => by
    rw [norm_div,hpr,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,div_self hR.ne']⟩
  refine ⟨z,1/R,by positivity,?_⟩
  have hZ : z.val = fun i => -(c/(R : ℂ)) + ((1/R : ℝ):ℂ)*p i := by
    ext i
    simp [z]
    ring
  have hmZ : weightedMean w z.val = -(c/(R : ℂ)) := by
    rw [hZ,weightedMean_affine _ hW,hmean,mul_zero,add_zero]
  ext i
  change e i*(z.val i-weightedMean w z.val) = _
  rw [hmZ]
  simp only [PiLp.smul_apply,smul_eq_mul]
  have hi := congrFun hZ i
  change z.val i = _ at hi
  rw [hi]
  have hpx : e i*p i=x i := by
    dsimp [p]
    rw [mul_div_cancel₀ _ (he₀ i)]
  linear_combination ((1/R : ℝ) : ℂ)*hpx

end Tridisk.ContactGeometry

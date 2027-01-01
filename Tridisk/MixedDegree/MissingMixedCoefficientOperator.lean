import Tridisk.MixedDegree.MissingMixedCoefficient
import Tridisk.MixedDegree.PinnedSliceEnvelope
import Tridisk.Foundations.Constants

/-! The operator bound for tridisk quadratics with one missing mixed coefficient. -/

namespace Tridisk.MixedDegree

open scoped ENNReal Matrix
open MvPolynomial

private theorem missingMixed_sa_rename_le (p : Polynomial 3) (f : Fin 3 → Fin 3) :
    schurAglerNorm (rename f p) ≤ schurAglerNorm p := by
  refine sSup_le ?_
  rintro _ ⟨E,g,h,hc,T,rfl⟩
  letI := g
  letI := h
  letI := hc
  let T' : ContractionTuple 3 E :=
    ⟨fun i => T.operator (f i), fun i => T.contractive (f i), fun i j => T.commutes (f i) (f j)⟩
  have he : (evaluationHom T).comp (rename f) = evaluationHom T' := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [T']
  have he' := congrArg (fun g : Polynomial 3 →ₐ[ℂ] Operator E => g p) he
  simp only [AlgHom.comp_apply,evaluationHom_eq_evaluate] at he'
  rw [he']
  exact evaluation_le_schurAglerNorm p T'

private theorem missingMixed_sa_inverse (p : Polynomial 3) (σ : Equiv.Perm (Fin 3)) :
    rename σ.symm (rename σ p) = p := by
  rw [rename_rename,show (σ.symm ∘ σ : Fin 3 → Fin 3) = id by funext i; simp,rename_id]
  rfl

private theorem missingMixed_sa_scalar_rename_le (p : Polynomial 3) (f : Fin 3 → Fin 3) :
    polydiskNorm (rename f p) ≤ polydiskNorm p := by
  simp only [polydiskNorm_eq_torusNorm]
  refine iSup_le fun z => ?_
  let w : Torus 3 := ⟨z.val ∘ f, fun i => z.property (f i)⟩
  rw [eval_rename]
  exact le_iSup (fun t : Torus 3 => ENNReal.ofReal ‖eval t.val p‖) w

private theorem missingMixed_sa_canonical (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (hm : p.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) = 0) :
    schurAglerNorm p ≤ ENNReal.ofReal ((1+1/(4*Real.sqrt 2))*(polydiskNorm p).toReal) := by
  let S := (polydiskNorm p).toReal
  let t := p.coeff 0
  let a := p.coeff (Finsupp.single 0 1)
  let c := p.coeff (Finsupp.single 1 1)
  let f := p.coeff (Finsupp.single 2 1)
  let ax := p.coeff (Finsupp.single 0 2)
  let ay := p.coeff (Finsupp.single 1 2)
  let az := p.coeff (Finsupp.single 2 2)
  let b := p.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)
  let e := p.coeff (Finsupp.single 1 1 + Finsupp.single 2 1)
  let d (z : ℂ) := t+f*z+az*z^2
  let dx : Polynomial 2 :=
    C t+C f*X 1+C az*X 1^2+C c*X 0+C e*X 0*X 1+C ay*X 0^2
  let bx : Polynomial 2 := C a+C b*X 1
  let dy : Polynomial 2 :=
    C t+C f*X 1+C az*X 1^2+C a*X 0+C b*X 0*X 1+C ax*X 0^2
  let byy : Polynomial 2 := C c+C e*X 1
  have hp' : p = C t+C a*X 0+C c*X 1+C f*X 2+C ax*X 0^2+C ay*X 1^2+
      C az*X 2^2+C b*X 0*X 2+C e*X 1*X 2 :=
    missingMixed_polynomial_X_chart p hp hm
  have hT (x y z : ℂ) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
      ‖d z+(a+b*z)*x+(c+e*z)*y+ax*x^2+ay*y^2‖ ≤ S := by
    let v : Torus 3 := ⟨![x,y,z],by intro i; fin_cases i <;> simp [hx,hy,hz]⟩
    have hv : ENNReal.ofReal ‖eval v.val p‖ ≤ torusNorm p :=
      le_iSup (fun w : Torus 3 => ENNReal.ofReal ‖eval w.val p‖) v
    have hfin : polydiskNorm p ≠ ⊤ := by
      rw [polydiskNorm_eq_torusNorm]
      exact (torusNorm_lt_top p).ne
    rw [← polydiskNorm_eq_torusNorm] at hv
    have hEval : eval v.val p = d z+(a+b*z)*x+(c+e*z)*y+ax*x^2+ay*y^2 := by
      conv_lhs => rw [hp']
      simp [v,d] <;> ring
    have hh := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hv
    rwa [hEval] at hh
  have hsum (F : ℝ) : (S-F)+(F+S/(Real.sqrt 2)/4) =
      (1+1/(4*Real.sqrt 2))*S := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
    field_simp [hs]
    <;> ring
  rcases missingMixed_exists_slice_envelope d a b c e ax ay S ENNReal.toReal_nonneg hT with
    ⟨hA,hC,hx⟩ | ⟨hA,hC,hy⟩
  · let σ : Fin 3 → Fin 3 := ![1,2,0]
    have hform : rename σ (pinnedSlicePolynomial dx bx ax) = p := by
      rw [hp']
      simp [pinnedSlicePolynomial,dx,bx,σ,Fin.castSucc,rename_C,map_add,map_mul,map_pow]
      <;> ring
    have hs := schurAglerNorm_pinnedSlice_le dx bx ax (S-‖ax‖) (‖ax‖+S/(Real.sqrt 2)/4)
      hA hC (le_add_of_nonneg_right (by have hs₀ : 0 ≤ S := ENNReal.toReal_nonneg; positivity)) (by
        intro y z hy0 hz u
        convert hx u y z hy0 hz using 2 <;> simp [dx,bx,d] <;> ring)
    rw [hsum] at hs
    calc
      schurAglerNorm p = schurAglerNorm (rename σ _) := congrArg schurAglerNorm hform.symm
      _ ≤ _ := (missingMixed_sa_rename_le _ _).trans hs
  · let σ : Fin 3 → Fin 3 := ![0,2,1]
    have hform : rename σ (pinnedSlicePolynomial dy byy ay) = p := by
      rw [hp']
      simp [pinnedSlicePolynomial,dy,byy,σ,Fin.castSucc,rename_C,map_add,map_mul,map_pow]
      <;> ring
    have hs := schurAglerNorm_pinnedSlice_le dy byy ay (S-‖ay‖) (‖ay‖+S/(Real.sqrt 2)/4)
      hA hC (le_add_of_nonneg_right (by have hs₀ : 0 ≤ S := ENNReal.toReal_nonneg; positivity)) (by
        intro x z hx0 hz u
        convert hy x u z hx0 hz using 2 <;> simp [dy,byy,d] <;> ring)
    rw [hsum] at hs
    calc
      schurAglerNorm p = schurAglerNorm (rename σ _) := congrArg schurAglerNorm hform.symm
      _ ≤ _ := (missingMixed_sa_rename_le _ _).trans hs

/-- A missing mixed coefficient gives the quantitative Schur–Agler bound in §4.3. -/
theorem schurAglerNorm_le_of_missingMixedCoefficient (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (i j : Fin 3) (hij : i ≠ j)
    (hm : p.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0) :
    schurAglerNorm p ≤ ENNReal.ofReal ((1+1/(4*Real.sqrt 2))*(polydiskNorm p).toReal) := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap i 0
  have hei : e i = 0 := Equiv.swap_apply_left _ _
  have hej : e j ≠ 0 := by
    rw [← hei]
    exact fun h => hij (e.injective h).symm
  let σ : Equiv.Perm (Fin 3) := e.trans (Equiv.swap (e j) 1)
  have hsi : σ i = 0 := by
    change Equiv.swap (e j) 1 (e i) = 0
    rw [hei,Equiv.swap_apply_of_ne_of_ne (Ne.symm hej) (by decide)]
  have hsj : σ j = 1 := Equiv.swap_apply_left _ _
  let q := rename σ p
  have hdeg : q.totalDegree ≤ 2 := (totalDegree_rename_le σ p).trans hp
  have hcoeff : q.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) = 0 := by
    have hh := coeff_rename_mapDomain σ σ.injective p (Finsupp.single i 1 + Finsupp.single j 1)
    rwa [Finsupp.mapDomain_add,Finsupp.mapDomain_single,Finsupp.mapDomain_single,hsi,hsj,hm] at hh
  have hback : rename σ.symm q = p := missingMixed_sa_inverse p σ
  have hnorm : polydiskNorm q = polydiskNorm p := by
    refine le_antisymm (missingMixed_sa_scalar_rename_le p σ) ?_
    rw [← hback]
    exact missingMixed_sa_scalar_rename_le q σ.symm
  have h := missingMixed_sa_canonical q hdeg hcoeff
  rw [hnorm] at h
  calc
    schurAglerNorm p = schurAglerNorm (rename σ.symm q) := congrArg schurAglerNorm hback.symm
    _ ≤ schurAglerNorm q := missingMixed_sa_rename_le q σ.symm
    _ ≤ _ := h

/-- The slice factor is strictly smaller than the equilateral constant. -/
theorem missingMixedCoefficient_factor_lt_gamma : 1 + 1/(4*Real.sqrt 2) < gamma := by
  have hs : (5 : ℝ) / 4 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hb : (1 : ℝ) / (4 * Real.sqrt 2) < 1 / 5 :=
    (div_lt_iff₀ (by positivity : 0 < 4 * Real.sqrt 2)).2 (by linarith)
  linarith only [hb,gamma_bounds.1]

/-- The exact bound is strict relative to the equilateral constant at every
positive scalar norm. -/
theorem schurAglerNorm_lt_gamma_of_missingMixedCoefficient (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (hS : polydiskNorm p ≠ 0)
    (i j : Fin 3) (hij : i ≠ j)
    (hm : p.coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0) :
    schurAglerNorm p < ENNReal.ofReal gamma * polydiskNorm p := by
  have ht : polydiskNorm p ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top p).ne
  have hs := ENNReal.toReal_pos hS ht
  calc
    schurAglerNorm p ≤ _ := schurAglerNorm_le_of_missingMixedCoefficient p hp i j hij hm
    _ < ENNReal.ofReal (gamma*(polydiskNorm p).toReal) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos gamma_pos hs)).2
        (mul_lt_mul_of_pos_right missingMixedCoefficient_factor_lt_gamma hs)
    _ = _ := by rw [ENNReal.ofReal_mul gamma_pos.le,ENNReal.ofReal_toReal ht]

end Tridisk.MixedDegree

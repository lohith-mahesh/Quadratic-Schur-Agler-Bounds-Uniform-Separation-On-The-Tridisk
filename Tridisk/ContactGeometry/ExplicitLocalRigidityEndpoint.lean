import Tridisk.ContactGeometry.LocalScalarChart
import Tridisk.ContactGeometry.ScalarOrbitVariation
import Tridisk.ContactGeometry.LocalRigidityBootstrap
import Tridisk.ContactGeometry.ExplicitKernelEnergy

/-! Transfer the quantitative contact and moment estimates to the
strict chart comparison at radius 1/4000. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Finset Tridisk.FiniteMoments Tridisk.Certificates.ContactMinor
open scoped ENNReal InnerProductSpace

private theorem explicit_chart_orbit_lower (a : Fin 17 → ℝ) (ha : (modelChartValue a).re = 0) :
    equilateralSize^2+orbitEnergy (chartQuadratic a) ≤
      ((torusNorm (equilateralPolynomial+chartQuadratic a)).toReal)^2 := by
  let q := equilateralPolynomial+chartQuadratic a
  let T := (torusNorm q).toReal
  let x := fun i : Fin 3 × Bool => eval (orbitPoint i.1 i.2).val equilateralPolynomial
  let h := fun i : Fin 3 × Bool => eval (orbitPoint i.1 i.2).val (chartQuadratic a)
  have hfirst : ∑ i, (star (x i)*h i).re = 0 := gauge_orbit_sum_zero a ha
  have hUpper (i : Fin 3 × Bool) : ‖x i+h i‖ ≤ T := by
    have hp := ENNReal.toReal_mono (torusNorm_lt_top q).ne
      (le_iSup (fun w : Torus 3 => ENNReal.ofReal ‖eval w.val q‖) (orbitPoint i.1 i.2))
    simpa [q,x,h,T] using hp
  have hd := orbit_variation_lower x h (show 0 ≤ T from ENNReal.toReal_nonneg)
    (fun i => orbitPoint_equilateral_norm i.1 i.2) hUpper hfirst
  simpa [h,T,q,orbitEnergy,Fintype.card_prod] using hd

/-- Close the radius 1/4000 chart argument once the quantitative scalar
excess, contact correction, and pinned moment error have been supplied.
The sharp energy estimate and the kernel operator bound are theorems. -/
theorem pinned_chart_local_rigidity_of_explicit_reduction
    (a : Fin 17 → ℝ) (k : Fin 3 → ℝ) (σ : ℝ)
    (hg : (modelChartValue a).re = 0)
    (ha : 0 < chartDistance a) (hs : chartDistance a ≤ 1/4000)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1009/1000)
    (hS : Real.sqrt (centerEnergy k) = σ*chartDistance a/20)
    (hδ : (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal -
      equilateralSize ≤ (5/4)*σ^2*(chartDistance a)^2)
    (hCorr : chartDistance (a-chartVector (Real.sqrt 13) k) ≤
      (88/5)*((polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize))
    (hCross : gamma^2*orbitEnergy (contactPolynomial (chartVector (Real.sqrt 13) k)) -
      464*Real.sqrt (centerEnergy k)*
        ((polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal-equilateralSize) ≤
      gamma^2*orbitEnergy (chartQuadratic a))
    (hOperator : (pinnedNorm 2 (equilateralPolynomial+contactPolynomial a)).toReal ≤
      (pinnedNorm 2 (equilateralPolynomial+contactPolynomial (chartVector (Real.sqrt 13) k))).toReal +
        ‖chartCoefficient a 0‖+(777/4)*σ^3*(chartDistance a)^3+
        (441/4)*σ^4*(chartDistance a)^4) :
    (pinnedNorm 2 (equilateralPolynomial+contactPolynomial a)).toReal <
      gamma*(polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal := by
  let ε := chartDistance a
  let K := chartVector (Real.sqrt 13) k
  let V := centerEnergy k
  let L := chartDistance K
  let T := (torusNorm (equilateralPolynomial+chartQuadratic a)).toReal
  let U := (polydiskNorm (equilateralPolynomial+contactPolynomial a)).toReal
  let P := (pinnedNorm 2 (equilateralPolynomial+contactPolynomial K)).toReal
  let M := 3*(alpha+1)
  let δ := U-equilateralSize
  change δ ≤ (5/4)*σ^2*ε^2 at hδ
  change chartDistance (a-K) ≤ (88/5)*δ at hCorr
  have hCorr' : chartDistance (a-K) ≤ 22*σ^2*ε^2 := by linarith only [hCorr,hδ]
  have htriangle := chartDistance_triangle K (a-K)
  rw [show K+(a-K)=a by abel] at htriangle
  have hLlo : ε-22*σ^2*ε^2 ≤ L := by
    change ε ≤ L+chartDistance (a-K) at htriangle
    linarith only [htriangle,hCorr']
  have hLhi : L ≤ ε+22*σ^2*ε^2 := by
    have hh := chartDistance_reverse K (a-K)
    rw [show K+(a-K)=a by abel] at hh
    change L ≤ ε+chartDistance (a-K) at hh
    linarith only [hh,hCorr']
  have hσ₂ : σ^2 ≤ (1009/1000 : ℝ)^2 :=
    (sq_le_sq₀ hσ (by norm_num)).2 hσ'
  have hε₂ : ε^2 ≤ (1/4000 : ℝ)^2 := (sq_le_sq₀ ha.le (by norm_num)).2 hs
  have hσε := mul_le_mul hσ₂ hε₂ (sq_nonneg ε) (by positivity : 0 ≤ (1009/1000 : ℝ)^2)
  have hsmall : L ≤ 1/1000 := by linarith only [hLhi,hσε,hs]
  have hP := kernel_operator_square k hsmall
  change P^2 ≤ M^2+33*V at hP
  have hmargin := explicit_kernel_energy_margin k
  change L^2/4+145*V ≤ gamma^2*orbitEnergy (contactPolynomial K)-33*V at hmargin
  have hM : gamma*equilateralSize = M := by
    dsimp [M,equilateralSize]
    field_simp [gamma_pos.ne']
  have hScalar : equilateralSize^2+orbitEnergy (chartQuadratic a) ≤ T^2 :=
    explicit_chart_orbit_lower a hg
  have hScalar' :=
    mul_le_mul_of_nonneg_left hScalar (sq_nonneg gamma)
  rw [mul_add, ← mul_pow gamma equilateralSize, hM] at hScalar'
  have hV₀ : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : V = (σ*ε/20)^2 := by
    have h := congrArg (fun x : ℝ => x^2) (show Real.sqrt V = σ*ε/20 from hS)
    change (Real.sqrt V)^2 = (σ*ε/20)^2 at h
    rw [Real.sq_sqrt hV₀] at h
    exact h
  change gamma^2*orbitEnergy (contactPolynomial K) -
    464*Real.sqrt V*δ ≤ gamma^2*orbitEnergy (chartQuadratic a) at hCross
  have hLoss : 464*Real.sqrt V*δ ≤ 29*σ^3*ε^3 := by
    have he := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 464*Real.sqrt V by positivity)
    rw [show Real.sqrt V = σ*ε/20 from hS] at he ⊢
    nlinarith only [he]
  have hSquare : L^2/4+145*(σ*ε/20)^2-29*σ^3*ε^3 ≤ (gamma*T)^2-P^2 := by
    rw [← hV,mul_pow]
    linarith only [hCross,hLoss,hP,hScalar',hmargin]
  have hEven := local_chart_even a
  change ‖chartCoefficient a 0‖ + T ≤ U at hEven
  have hM₀ : 0 ≤ M := by dsimp [M]; linarith only [alpha_bounds.1]
  have hM₁ : M ≤ 27/5 := by dsimp [M]; linarith only [alpha_bounds.2]
  have hP₀ : 0 ≤ P := ENNReal.toReal_nonneg
  have hx : 0 ≤ gamma*T := mul_nonneg gamma_pos.le ENNReal.toReal_nonneg
  have hP₁ : P ≤ 6 := by
    have hk : chartDistance (chartVector (Real.sqrt 13) k) ≤ 1/1000 := hsmall
    obtain ⟨_,_,hVk⟩ := kernel_small_mixed k hk
    have hM₂ := (sq_le_sq₀ hM₀ (by norm_num : (0 : ℝ) ≤ 27/5)).2 hM₁
    apply (sq_le_sq₀ hP₀ (by norm_num : (0 : ℝ) ≤ 6)).1
    change V ≤ _ at hVk
    nlinarith only [hP,hVk,hM₂]
  have hδ' : δ ≤ 1/1000000 := by linarith only [hδ,hσε]
  have hx₁ : gamma*T ≤ 6 := by
    have htu : T ≤ equilateralSize+1/1000000 := by
      dsimp only [δ] at hδ'
      linarith only [hδ',hEven,norm_nonneg (chartCoefficient a 0)]
    have h := mul_le_mul_of_nonneg_left htu gamma_pos.le
    rw [mul_add,hM] at h
    linarith only [h,hM₁,gamma_bounds.2]
  have hclose := local_rigidity_of_quantitative_reduction ε σ L (gamma*T) P _
    ‖chartCoefficient a 0‖ ha hs hσ hσ' hx hP₀ (by linarith only [hP₁,hx₁])
    hLlo hSquare hOperator
  have hterm := mul_le_mul_of_nonneg_left hEven gamma_pos.le
  rw [mul_add] at hterm
  have hgamma : ‖chartCoefficient a 0‖ ≤ gamma*‖chartCoefficient a 0‖ := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (show 1 ≤ gamma by linarith only [gamma_bounds.1]) (norm_nonneg (chartCoefficient a 0)))
  change _ < gamma*U
  linarith only [hclose,hterm,hgamma]

end Tridisk.ContactGeometry

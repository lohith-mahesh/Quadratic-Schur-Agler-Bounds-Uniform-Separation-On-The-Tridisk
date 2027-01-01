import Tridisk.ContactGeometry.LocalScalars

/-! The numerical bootstrap and final gap estimate for the explicit
(1/4000) rigidity radius. The hypotheses are the normalized moment estimates;
these lemmas do not assert those estimates for any particular moment functional. -/

namespace Tridisk.ContactGeometry

private theorem local_defect_completed_square {A G u τ b : ℝ}
    (hA : 0 ≤ A) (hu : 0 ≤ u) (hAG : (23/25 : ℝ) ≤ 4*A*G)
    (h : A*τ^2+G*u ≤ b*τ) : (23/25 : ℝ)*u ≤ b^2 := by
  have h₁ := mul_le_mul_of_nonneg_right hAG hu
  have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*A by positivity)
  nlinarith only [h₁,h₂,sq_nonneg (2*A*τ-b)]

/-- A combined quadratic and linear moment error of size
`√482 * ε * τ` gives the preliminary scalar excess bound. -/
theorem local_rigidity_coarse_scalar_excess (ε δ τ G : ℝ)
    (hδ : 0 ≤ δ) (hG : 231/1000 ≤ G)
    (h : τ^2+G*δ ≤ (Real.sqrt 482*ε)*τ) :
    δ ≤ 525*ε^2 := by
  have hh := local_defect_completed_square (A := 1) (G := G) (u := δ)
    (b := Real.sqrt 482*ε) (τ := τ) zero_le_one hδ
    (by linarith only [hG]) (by simpa only [one_mul] using h)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 482)] at hh
  nlinarith only [hh,sq_nonneg ε]

/-- Bootstrapping the two normalized defect estimates, with
(u=\delta/\epsilon^2), (\tau=\sqrt d/\epsilon) and
(\sigma=20\sqrt v/\epsilon). -/
theorem local_rigidity_defect_bootstrap
    (ε u σ τ G : ℝ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1/4000) (hu : 0 ≤ u) (hu₁ : u ≤ 525)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hG : 231/1000 ≤ G)
    (hcoarse : (1-9*ε)*τ^2+G*u ≤ (10+88*ε*u)*τ)
    (hfine : (1-9*ε)*τ^2+G*u ≤ (σ+148*ε*u)*τ)
    (hkernel : σ ≤ 1+(33/2)*ε*u) :
    u < 2 ∧ u ≤ (5/4)*σ^2 ∧ σ ≤ 1009/1000 ∧ τ ≤ (21/20)*σ := by
  let A := 1-9*ε
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hA' : (3991/4000 : ℝ) ≤ A := by dsimp [A]; linarith
  have hG₀ : 0 ≤ G := by linarith
  have hAG : (23/25 : ℝ) ≤ 4*A*G := by
    have h := mul_le_mul hA' hG (by norm_num : (0 : ℝ) ≤ 231/1000) hA
    nlinarith only [h]
  have hεu : ε*u ≤ (1/4000)*u := mul_le_mul_of_nonneg_right hε hu
  have hcoarse' : (23/25 : ℝ)*u ≤ (10+(11/500)*u)^2 := by
    refine (local_defect_completed_square hA hu hAG hcoarse).trans ?_
    apply (sq_le_sq₀ (by positivity) (by positivity)).2
    linarith
  have hu₃₀₀ : u < 300 := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu₁)
    nlinarith only [hh,hcoarse',h,hu₁]
  have hfine' : (23/25 : ℝ)*u ≤ (σ+(37/1000)*u)^2 := by
    refine (local_defect_completed_square hA hu hAG hfine).trans ?_
    apply (sq_le_sq₀ (by positivity) (by positivity)).2
    linarith
  have hstep : (23/25 : ℝ)*u ≤ (1+(329/8000)*u)^2 := by
    refine hfine'.trans ?_
    apply (sq_le_sq₀ (by positivity) (by positivity)).2
    linarith
  have hu₂ : u < 2 := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu₃₀₀.le)
    nlinarith only [hh,hstep,h,hu₃₀₀]
  have hσ₁ : σ ≤ 1009/1000 := by linarith only [hkernel,hεu,hu₂]
  have huσ : u ≤ (5/4)*σ^2 := by
    have hσu := mul_le_mul_of_nonneg_right hσ₁ hu
    have huu := mul_le_mul_of_nonneg_right hu₂.le hu
    nlinarith only [hσu,huu,hfine',hu]
  have hτ' : τ ≤ (21/20)*σ := by
    by_cases hh : τ = 0
    · rw [hh]
      positivity
    have ht : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hh)
    have hh₁ : A*τ ≤ σ+148*ε*u := by
      apply le_of_mul_le_mul_right ?_ ht
      have hi : (1-9*ε)*τ^2 ≤ (σ+148*ε*u)*τ :=
        (le_add_of_nonneg_right (mul_nonneg hG₀ hu)).trans hfine
      simpa only [A,pow_two,mul_assoc] using hi
    have hσ₂ := mul_le_mul_of_nonneg_right hσ₁ hσ
    have hh₂ := mul_le_mul_of_nonneg_right hA' hτ
    have hku : 148*ε*u ≤ (47/1000)*σ := by
      nlinarith only [hεu,huσ,hσ₂,hσ]
    have hh₃ := hh₂.trans (hh₁.trans (add_le_add_left hku σ))
    linarith only [hh₃,hσ]
  exact ⟨hu₂,huσ,hσ₁,hτ'⟩

/-- The final normalized scalar-operator gap is positive throughout the
closed range of the bootstrap parameter. -/
theorem local_rigidity_normalized_gap (σ : ℝ) (hσ : 0 ≤ σ)
    (hσ' : σ ≤ 1009/1000) :
    0 < (247/1000 : ℝ)+(29/80)*σ^2-(59/100)*σ^3-(83/1000000)*σ^4 := by
  have h₂ := (sq_le_sq₀ hσ (by norm_num : (0 : ℝ) ≤ 1009/1000)).2 hσ'
  have h₃ := mul_le_mul_of_nonneg_right hσ' (sq_nonneg σ)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg σ)
  nlinarith only [h₂,h₃,h₄]

/-- Convert the squared orbit gap to the strict comparison after the
cubic and quartic correction losses. -/
theorem local_rigidity_gap_of_squared
    (ε σ x y : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ 1/4000)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1009/1000)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x+y ≤ 12)
    (hgap : ((247/1000 : ℝ)+(29/80)*σ^2)*ε^2-29*σ^3*ε^3 ≤ x^2-y^2) :
    y+(777/4)*σ^3*ε^3+(441/4)*σ^4*ε^4 < x := by
  let L : ℝ := (777/4)*σ^3*ε^3+(441/4)*σ^4*ε^4
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hε₂ := (sq_le_sq₀ hε.le (by norm_num : (0 : ℝ) ≤ 1/4000)).2 hε'
  have h₃ := mul_le_mul_of_nonneg_right hε' (show 0 ≤ σ^3*ε^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hε₂ (show 0 ≤ σ^4*ε^2 by positivity)
  have hpos := mul_pos (local_rigidity_normalized_gap σ hσ hσ') (pow_pos hε 2)
  have htiny : (1323/(4000^2 : ℝ))*σ^4*ε^2 ≤ (83/1000000)*σ^4*ε^2 := by
    have h := mul_le_mul_of_nonneg_right (show (1323/(4000^2 : ℝ)) ≤ 83/1000000 by norm_num)
      (show 0 ≤ σ^4*ε^2 by positivity)
    simpa only [mul_assoc] using h
  have hbig : 12*L < x^2-y^2 := by
    dsimp [L]
    nlinarith only [hgap,h₃,h₄,hpos,htiny]
  by_contra! h
  have hh : x-y ≤ L := by dsimp [L]; linarith only [h]
  have hh' := mul_le_mul hh hsum (add_nonneg hx hy) hL
  nlinarith only [hh',hbig]

/-- Combine the quantitative collar, centered energy, and correction loss.
This conditional closing lemma does not supply the analytic collar or
moment error estimates themselves. -/
theorem local_rigidity_of_quantitative_reduction
    (ε σ k x y upper c : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ 1/4000)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1009/1000)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x+y ≤ 12)
    (hK : ε-22*σ^2*ε^2 ≤ k)
    (hEnergy : k^2/4+145*(σ*ε/20)^2-29*σ^3*ε^3 ≤ x^2-y^2)
    (hOperator : upper ≤ y+c+(777/4)*σ^3*ε^3+(441/4)*σ^4*ε^4) :
    upper < x+c := by
  have hσ₂ := (sq_le_sq₀ hσ (by norm_num : (0 : ℝ) ≤ 1009/1000)).2 hσ'
  have hε₂ : ε^2 ≤ (1/4000)*ε := by
    simpa [pow_two] using mul_le_mul_of_nonneg_right hε' hε.le
  have hh : σ^2*ε^2 ≤ (1009/1000 : ℝ)^2*((1/4000)*ε) := mul_le_mul hσ₂ hε₂ (sq_nonneg ε)
    (show 0 ≤ ((1009/1000 : ℝ)^2) by positivity)
  have hK' : (497/500 : ℝ)*ε ≤ k := by linarith only [hK,hh,hε]
  have hk₀ : 0 ≤ k := (by positivity : 0 ≤ (497/500 : ℝ)*ε).trans hK'
  have hk₂ := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ (497/500)*ε) hk₀).2 hK'
  have hgap : ((247/1000 : ℝ)+(29/80)*σ^2)*ε^2-29*σ^3*ε^3 ≤ x^2-y^2 := by
    nlinarith only [hEnergy,hk₂,sq_nonneg ε]
  have h := local_rigidity_gap_of_squared ε σ x y hε hε' hσ hσ' hx hy hsum hgap
  linarith only [h,hOperator]

end Tridisk.ContactGeometry

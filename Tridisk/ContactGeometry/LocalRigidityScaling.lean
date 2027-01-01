import Tridisk.ContactGeometry.LocalRigidityBootstrap

/-! Unnormalized bootstrap and correction costs at the explicit radius. -/

namespace Tridisk.ContactGeometry

/-- Normalize the two upper estimates using the same supporting defect,
and return the bounds on scalar excess and the square root of the defect. -/
theorem local_rigidity_bootstrap_scaling (ε δ s τ₀ G : ℝ)
    (hε : 0 < ε) (hε' : ε ≤ 1/4000)
    (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hτ : 0 ≤ τ₀)
    (hG : 231/1000 ≤ G)
    (hR₂ : τ₀^2+G*δ ≤ (Real.sqrt 482*ε)*τ₀)
    (hR₃c : (1-9*ε)*τ₀^2+G*δ ≤ (10*ε+88*δ)*τ₀)
    (hR₃f : (1-9*ε)*τ₀^2+G*δ ≤ (20*s+148*δ)*τ₀)
    (hK : 20*s ≤ ε+(33/2)*δ) :
    let σ := 20*s/ε
    s = σ*ε/20 ∧ 0 ≤ σ ∧ σ ≤ 1009/1000 ∧
      δ ≤ (5/4)*σ^2*ε^2 ∧ τ₀ ≤ (21/20)*σ*ε := by
  let u := δ/ε^2
  let τ := τ₀/ε
  let σ := 20*s/ε
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hτ' : 0 ≤ τ := by dsimp [τ]; positivity
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hδeq : δ = u*ε^2 := by dsimp [u]; field_simp [hε.ne']
  have hτeq : τ₀ = τ*ε := by dsimp [τ]; field_simp [hε.ne']
  have hσeq : 20*s = σ*ε := by dsimp [σ]; field_simp [hε.ne']
  have hε₂ : 0 < ε^2 := pow_pos hε _
  have hcoarse := local_rigidity_coarse_scalar_excess ε δ τ₀ G hδ hG hR₂
  have hu' : u ≤ 525 := (div_le_iff₀ hε₂).2 (by nlinarith only [hcoarse])
  have hcn : (1-9*ε)*τ^2+G*u ≤ (10+88*ε*u)*τ := by
    apply le_of_mul_le_mul_right _ hε₂
    rw [hτeq,hδeq] at hR₃c
    nlinarith only [hR₃c]
  have hfn : (1-9*ε)*τ^2+G*u ≤ (σ+148*ε*u)*τ := by
    apply le_of_mul_le_mul_right _ hε₂
    rw [hσeq,hτeq,hδeq] at hR₃f
    nlinarith only [hR₃f]
  have hkn : σ ≤ 1+(33/2)*ε*u := by
    apply le_of_mul_le_mul_right _ hε
    rw [hσeq,hδeq] at hK
    nlinarith only [hK]
  obtain ⟨_,hU,hSig,hT⟩ := local_rigidity_defect_bootstrap ε u σ τ G hε.le hε' hu hu' hσ hτ' hG hcn hfn hkn
  exact ⟨by linarith only [hσeq],hσ,hSig,by
    rw [hδeq]
    exact mul_le_mul_of_nonneg_right hU hε₂.le,by
    rw [hτeq]
    exact mul_le_mul_of_nonneg_right hT hε.le⟩

/-- The two correction losses of the pinned comparison, expressed in the
normalized collar variables. -/
theorem local_rigidity_correction_cost {ε δ σ τ₀ : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 ≤ σ) (_hδ : 0 ≤ δ) (hτ : 0 ≤ τ₀)
    (hδ' : δ ≤ (5/4)*σ^2*ε^2) (hτ' : τ₀ ≤ (21/20)*σ*ε) :
    148*δ*τ₀+80*δ*τ₀^2 ≤ (777/4)*σ^3*ε^3+(441/4)*σ^4*ε^4 := by
  have hτ₂ := (sq_le_sq₀ hτ (by positivity)).2 hτ'
  have h₁ := mul_le_mul hδ' hτ' hτ (by positivity : 0 ≤ (5/4)*σ^2*ε^2)
  have h₂ := mul_le_mul hδ' hτ₂ (sq_nonneg τ₀) (by positivity : 0 ≤ (5/4)*σ^2*ε^2)
  linarith only [show δ*τ₀ ≤ ((5/4)*(21/20))*σ^3*ε^3 by linear_combination h₁,
    show δ*τ₀^2 ≤ ((5/4)*(21/20)^2)*σ^4*ε^4 by linear_combination h₂]

end Tridisk.ContactGeometry

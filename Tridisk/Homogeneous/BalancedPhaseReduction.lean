import Tridisk.Homogeneous.BalancedAngularReduction
import Tridisk.Homogeneous.BalancedZeroPhase
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The three half-angle regimes reduce rigidity to their corresponding
scalar probes. The separation and zero-phase tests are explicit inputs. -/

namespace Tridisk.Certificates.BalancedPlane

open ComplexConjugate Real

private def conjugateTorus (z : Torus 3) : Torus 3 :=
  ⟨fun j => conj (z.val j), fun j => by rw [Complex.norm_conj, z.property]⟩

private theorem planeForm_conj (θ : ℝ) (ν l : ℂ) (z : Torus 3) :
    planeForm θ (conj ν) (conj l) z.val =
      conj (planeForm θ ν l (conjugateTorus z).val) := by
  have hc : conj (Complex.cos (θ:ℂ)) = Complex.cos (θ:ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hs : conj (Complex.sin (θ:ℂ)) = Complex.sin (θ:ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  simp [planeForm, planeU, planeV, V, conjugateTorus, Complex.conj_ofNat, hc, hs]

theorem balanced_circle_angle (a b : ℝ) (hab : a^2 + b^2 = 1) :
    ∃ θ : ℝ, cos θ = a ∧ sin θ = b := by
  let ν : ℂ := ⟨a,b⟩
  have hn : ‖ν‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [ν]
    nlinarith
  have h := Complex.norm_mul_exp_arg_mul_I ν
  rw [hn, Complex.ofReal_one, one_mul] at h
  exact ⟨Complex.arg ν, by simpa [ν, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h,
    by simpa [ν, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im h⟩

/-- If the three probe regimes and the zero-phase rigidity check are
available, all the balanced-plane weights are forced. -/
theorem balanced_plane_phase_rigidity
    (hsmall : ∀ θ h : ℝ, ∀ l : ℂ, θ ∈ Set.Icc 0 (π/6) → 0 < h → h ≤ 1/16 →
      (∀ z : Torus 3, ‖planeForm θ ((cayley h)^2) l z.val‖ ≤ rho) → False)
    (hmid : ∀ {x : Fin 2 → ℝ}, 0 ≤ x 0 → x 0 ≤ 9/32 →
      1/16 ≤ x 1 → x 1 ≤ 9/16 → Excluded x)
    (hlarge : ∀ r h : ℝ, 9/16 ≤ h → h ≤ 1 → ∀ l : ℂ,
      ∃ z : Torus 3, rho < ‖F r h z.val + l * V z.val‖)
    (hzero : ∀ r : ℝ, ∀ l : ℂ,
      (∀ z : Torus 3, ‖F r 0 z.val + l * V z.val‖ ≤ rho) → l = (lambdaStar : ℂ))
    (θ : ℝ) (ν l : ℂ) (hν : ‖ν‖ = 1) (hl : ‖l‖ ≤ 1)
    (hn : ∀ z : Torus 3, ‖planeForm θ ν l z.val‖ ≤ rho) :
    ν = 1 ∧ l = (lambdaStar : ℂ) := by
  obtain ⟨a,ha,hn'⟩ := balanced_bound_in_canonical_sector θ ν l hn
  have run (ω : ℝ) (hw : ω ∈ Set.Icc 0 (π/2)) (l' : ℂ) (hl' : ‖l'‖ ≤ 1)
      (hN : ∀ z : Torus 3, ‖planeForm a (Complex.exp ((2*(ω:ℂ))*Complex.I)) l' z.val‖ ≤ rho) :
      Complex.exp ((2*(ω:ℂ))*Complex.I) = 1 ∧ l' = (lambdaStar : ℂ) := by
    obtain ⟨hca,hcw,hr,hh⟩ := balanced_half_angle_bounds a ω ha hw
    let r := tan (a/2)
    let h := tan (ω/2)
    have he : (cayley h)^2 = Complex.exp ((2*(ω:ℂ))*Complex.I) := by
      rw [cayley_tan_half ω hcw, pow_two, ← Complex.exp_add]
      congr 1
      ring
    have hN' (z : Torus 3) : ‖F r h z.val + l' * V z.val‖ ≤ rho := by
      rw [F_tan_half a ω hca hcw]
      exact hN z
    have hz : h = 0 := by
      by_contra hne
      have hp : 0 < h := lt_of_le_of_ne hh.1 (Ne.symm hne)
      by_cases hsmall' : h ≤ 1/16
      · exact hsmall a h l' ha hp hsmall' (by simpa only [he] using hN)
      by_cases hmid' : h ≤ 9/16
      · obtain ⟨z,hz⟩ := hmid (x := ![r,h]) hr.1 hr.2 (le_of_not_ge hsmall') hmid' l' hl'
        exact not_le_of_gt hz (hN' z)
      · obtain ⟨z,hz⟩ := hlarge r h (le_of_not_ge hmid') hh.2 l'
        exact not_le_of_gt hz (hN' z)
    rw [hz] at he
    have hc0 : cayley 0 = 1 := by apply Complex.ext <;> norm_num [cayley]
    rw [hc0,one_pow] at he
    exact ⟨he.symm,hzero r l' (by simpa only [hz] using hN')⟩
  let ω := Complex.arg ν / 2
  have hφ : Complex.exp ((2*(ω:ℂ))*Complex.I) = ν := by
    have h := Complex.norm_mul_exp_arg_mul_I ν
    rw [hν, Complex.ofReal_one, one_mul] at h
    rw [← h]
    congr 1
    dsimp [ω]
    push_cast
    ring
  by_cases hw : 0 ≤ ω
  · have hwmax : ω ≤ π/2 := by
      dsimp only [ω]
      linarith [Complex.arg_le_pi ν]
    rw [← hφ]
    exact run ω ⟨hw,hwmax⟩ l hl (by simpa only [hφ] using hn')
  · have hφ' : Complex.exp ((2*((-ω:ℝ):ℂ))*Complex.I) = conj ν := by
      rw [← hφ, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofNat]
    obtain ⟨hnν,hnl⟩ := run (-ω) ⟨by linarith, by dsimp [ω]; linarith [Complex.neg_pi_lt_arg ν]⟩
      (conj l) (by simpa using hl) (fun z => by
        rw [hφ', planeForm_conj, Complex.norm_conj]
        exact hn' (conjugateTorus z))
    rw [hφ'] at hnν
    exact ⟨by simpa using congrArg conj hnν, by simpa using congrArg conj hnl⟩

end Tridisk.Certificates.BalancedPlane

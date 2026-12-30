import Tridisk.ContactGeometry.ContactPhase
import Tridisk.ContactGeometry.QuadraticDegreeComponents

/-! Saturation of the quadratic part forces every linear coefficient to vanish. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Matrix Complex
open scoped ComplexConjugate

private theorem eval_linear_slice {d : ℕ} (l z : Fin d → ℂ) (i : Fin d) (t : ℂ) :
    eval (Function.update z i (z i * t)) (linearComponent l) =
      eval z (linearComponent l) + (l i * z i) * (t - 1) := by
  simp only [eval_linearComponent]
  have H (j : Fin d) : l j * Function.update z i (z i*t) j =
      l j * z j + (if j = i then (l i*z i)*(t-1) else 0) := by
    by_cases h : j = i
    · subst j
      simp
      ring
    · simp [Function.update_of_ne h,h]
  simp [H, Finset.sum_add_distrib]

/-- If the homogeneous quadratic part of a normalized zero-constant
polynomial has scalar norm one, the linear part vanishes. -/
theorem linear_vanishes_of_quadratic_saturated {d : ℕ}
    (l : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsSymm)
    (h : polydiskNorm (linearComponent l + quadraticPolynomial A) ≤ 1)
    (hQ : polydiskNorm (quadraticPolynomial A) = 1) : l = 0 := by
  let q := quadraticPolynomial A
  obtain ⟨z, hz⟩ := exists_torus_norming_point q
  rw [← polydiskNorm_eq_torusNorm, hQ] at hz
  have hZ : ‖eval z.val q‖ = 1 := by
    have hn := congrArg ENNReal.toReal hz
    simpa using hn.symm
  have hL : eval z.val (linearComponent l) = 0 := by
    apply norm_eq_zero.mp
    linarith [noConstant_pointwise l A h z, norm_nonneg (eval z.val (linearComponent l))]
  let v := eval z.val q
  have hv : ‖v‖ = 1 := hZ
  ext i
  let B := conj v * (2 * (z.val i * (A *ᵥ z.val) i))
  let C := conj v * (A i i * (z.val i)^2)
  let L := conj v * (l i * z.val i)
  have hreal (σ : ℂ) (hσ : ‖σ‖ = 1) : (B + σ*L).im = 0 := by
    apply (diskContactDerivative C (B + σ*L) ?_).1
    intro t ht
    let w := Function.update z.val i (z.val i*t)
    have hw : w ∈ ClosedPolydisk d := by
      intro j
      by_cases hj : j=i
      · subst j
        simpa [w, norm_mul, z.property i] using ht
      · simp [w, Function.update_of_ne hj, z.property j]
    have hm : 1 + (B + σ*L)*(t-1) + C*(t-1)^2 =
        conj v * (eval w q + σ*eval w (linearComponent l)) := by
      rw [show eval w q = _ from eval_quadratic_coordinate_slice A hA z.val i t,
        show eval w (linearComponent l) = _ from eval_linear_slice l z.val i t,
        hL, zero_add]
      change _ = conj v * (v + _ + _ + _)
      dsimp [B,C,L]
      linear_combination -(mul_conj_eq_one_of_norm_one hv)
    rw [hm]
    calc
      _ ≤ ‖conj v * (eval w q + σ*eval w (linearComponent l))‖ := Complex.re_le_norm _
      _ ≤ ‖eval w q‖ + ‖eval w (linearComponent l)‖ := by
        simpa [norm_mul,hv,hσ] using norm_add_le (eval w q) (σ*eval w (linearComponent l))
      _ ≤ _ := by
        rw [add_comm]
        exact noConstant_pointwise_closed l A h ⟨w,hw⟩
  have h1 := hreal 1 norm_one
  have hm1 := hreal (-1) (by simp)
  have hI := hreal Complex.I (by simp)
  have hL0 : L = 0 := by
    apply Complex.ext <;>
      simp [Complex.add_im,Complex.mul_im] at h1 hm1 hI <;> simp <;> linarith
  change l i = 0
  have hz₀ : z.val i ≠ 0 := by
    intro he
    simpa [he] using z.property i
  have hv₀ : conj v ≠ 0 := by
    intro he
    have hconj : ‖conj v‖ = 1 := by simpa using hv
    simpa [he] using hconj
  exact ((mul_eq_zero.mp hL0).resolve_left hv₀ |> mul_eq_zero.mp).resolve_right hz₀

end Tridisk.ContactGeometry

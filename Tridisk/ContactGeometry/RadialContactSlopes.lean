import Tridisk.ContactGeometry.CenteredQuadratic
import Tridisk.ContactGeometry.DiskContactDerivative
import Mathlib.Tactic.FieldSimp

/-! Real radial slopes and their total bound at a normalized contact.
The upper bound uses the reversed degree-two disk polynomial. -/

namespace Tridisk.ContactGeometry

open Complex MvPolynomial
open scoped ENNReal

private theorem diskQuadratic_bound_of_boundary (a b c : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖a+b*z+c*z^2‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖a+b*z+c*z^2‖ ≤ 1 := by
  let P : Polynomial 1 := C a+C b*X 0+C c*(X 0)^2
  have hp : torusNorm P ≤ 1 := by
    apply iSup_le
    intro y
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    simpa [P] using h (y.val 0) (y.property 0)
  let y : ClosedPolydisk 1 := ⟨fun _ => z, fun _ => hz⟩
  have hle := le_iSup (fun q : ClosedPolydisk 1 => ENNReal.ofReal ‖eval q.val P‖) y
  apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
  rw [ENNReal.ofReal_one]
  rw [← polydiskNorm_eq_torusNorm] at hp
  simpa [P,y] using hle.trans hp

private theorem diskContact_radialSlope_le_two (b a : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖1+b*(z-1)+a*(z-1)^2‖ ≤ 1) : b.re ≤ 2 := by
  let c0 : ℂ := 1-b+a
  let c1 : ℂ := b-2*a
  have hrev (z : ℂ) (hz : ‖z‖ = 1) : ‖a+c1*z+c0*z^2‖ ≤ 1 := by
    have hzne : z ≠ 0 := by
      intro hn
      rw [hn, norm_zero] at hz
      norm_num at hz
    have hzInv : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
    have he : a+c1*z+c0*z^2 = z^2*(1+b*(z⁻¹-1)+a*(z⁻¹-1)^2) := by
      dsimp [c0,c1]
      field_simp [hzne]
      ring
    rw [he, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact h z⁻¹ hzInv
  have hdisk (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖1+(2-b)*(z-1)+c0*(z-1)^2‖ ≤ 1 := by
    rw [show 1+(2-b)*(z-1)+c0*(z-1)^2 = a+c1*z+c0*z^2 by dsimp [c0,c1]; ring]
    exact diskQuadratic_bound_of_boundary a c1 c0 hrev z hz
  have hb := (diskContactDerivative c0 (2-b) (fun z hz => (re_le_norm _).trans (hdisk z hz))).2
  norm_num [sub_re] at hb
  linarith

theorem centeredQuadratic_at_contact_radialSlope (b : Fin 3 → ℂ)
    (A : Fin 3 → Fin 3 → ℂ)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val (centeredQuadratic b A)‖ ≤ 1) :
    (∀ i, (b i).im = 0) ∧ (∀ i, 0 ≤ (b i).re) ∧ (∑ i, (b i).re) ≤ 2 := by
  have hsingle (i : Fin 3) (s : ℂ) (hs : ‖s‖ ≤ 1) :
      ‖1+b i*(s-1)+A i i*(s-1)^2‖ ≤ 1 := by
    let z : ClosedPolydisk 3 := ⟨Function.update (fun _ => 1) i s, fun j => by
      by_cases hj : j=i <;> simp [Function.update, hj, hs]⟩
    simpa only [z, eval_centeredQuadratic_update b A (fun _ => 1) i rfl s,
      eval_centeredQuadratic, sub_self, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero] using h z
  have htotal (s : ℂ) (hs : ‖s‖ = 1) :
      ‖1+(∑ i, b i)*(s-1)+(∑ i, ∑ j, A i j)*(s-1)^2‖ ≤ 1 := by
    convert h (⟨fun _ => s, fun _ => hs.le⟩ : ClosedPolydisk 3) using 2
    rw [eval_centeredQuadratic]
    simp [Fin.sum_univ_succ]
    ring
  have hslope (i : Fin 3) := diskContactDerivative (A i i) (b i)
    (fun s hs => (re_le_norm _).trans (hsingle i s hs))
  refine ⟨fun i => (hslope i).1, fun i => (hslope i).2, ?_⟩
  have ht := diskContact_radialSlope_le_two (∑ i, b i) (∑ i, ∑ j, A i j) htotal
  simpa only [Complex.re_sum] using ht

end Tridisk.ContactGeometry


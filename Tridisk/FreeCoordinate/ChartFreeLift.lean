import Tridisk.FreeCoordinate.FourContactPlanar
import Tridisk.FreeCoordinate.QuadraticTorusContactFace
import Tridisk.Certificates.PinnedDualGram
import Tridisk.MixedDegree.HomogeneousLift
import Mathlib.Algebra.MvPolynomial.Funext

/-! The free homogeneous lift in the ordinary coefficient chart, with
the scalar norm computed on the torus. -/

namespace Tridisk.FreeCoordinate

open ContactGeometry FiniteMoments MvPolynomial
open Certificates.PinnedDual FourContact
open scoped ENNReal

private theorem certificateIndex_surjective : Function.Surjective certificateIndex := by
  intro a
  have hs : a.val 0 + a.val 1 + a.val 2 ≤ 2 := by
    simpa [degree, Fin.sum_univ_succ, Nat.add_assoc] using a.property
  have hv (i : Fin 3) : a.val i < 3 := by
    fin_cases i
    · change a.val 0 < 3
      omega
    · change a.val 1 < 3
      omega
    · change a.val 2 < 3
      omega
  let u : Fin 3 → Fin 3 := fun i => ⟨a.val i, hv i⟩
  have h : ∀ t : Fin 3 → Fin 3, (t 0).val + (t 1).val + (t 2).val ≤ 2 →
      ∃ j : Fin 10, ∀ i, certificateExponent j i = (t i).val := by decide +kernel
  obtain ⟨j,hj⟩ := h u hs
  exact ⟨j, Subtype.ext (funext hj)⟩

theorem chartPoly_certificate_sum (x : OrdinaryChart) :
    chartPoly x = ∑ m : Fin 10, monomial (asFinsupp (certificateExponent m))
      (x (certificateIndex m)) := by
  rw [chartPoly_apply]
  let e := Equiv.ofBijective certificateIndex ⟨certificateIndex_injective, certificateIndex_surjective⟩
  exact (Equiv.sum_comp e (fun a => monomial (asFinsupp a.val) (x a))).symm

noncomputable def chartFreeMatrix (x : OrdinaryChart) : Fin 4 → Fin 4 → ℂ :=
  freeLiftMatrix (fun m => x (certificateIndex m))

noncomputable def chartFreeLift (x : OrdinaryChart) : Polynomial 4 :=
  quadraticPolynomial (chartFreeMatrix x)

theorem chartPoly_eval_certificate_sum (x : OrdinaryChart) (w : Fin 3 → ℂ) :
    eval w (chartPoly x) = ∑ m : Fin 10, x (certificateIndex m) *
      ∏ i, w i ^ certificateExponent m i := by
  have he (m : Fin 10) : (asFinsupp (certificateExponent m)).prod (fun i n => w i ^ n) =
      ∏ i, w i ^ certificateExponent m i := by
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (w i))]
    simp only [asFinsupp_apply]
  simp only [chartPoly_certificate_sum, map_sum, eval_monomial, he]

theorem chartFreeLift_eval (x : OrdinaryChart) (z : Fin 4 → ℂ) (hz : z 0 ≠ 0) :
    eval z (chartFreeLift x) = z 0 ^ 2 * eval (fun i : Fin 3 => z i.succ / z 0) (chartPoly x) := by
  rw [chartFreeLift, eval_quadraticPolynomial, chartPoly_eval_certificate_sum]
  have h₁ := mul_div_cancel₀ (z 1) hz
  have h₂ := mul_div_cancel₀ (z 2) hz
  have h₃ := mul_div_cancel₀ (z 3) hz
  simp [chartFreeMatrix, freeLiftMatrix, certificateExponent, Fin.sum_univ_succ,
    Fin.prod_univ_succ]
  generalize z 1 / z 0 = a at h₁ ⊢
  generalize z 2 / z 0 = b at h₂ ⊢
  generalize z 3 / z 0 = c at h₃ ⊢
  rw [← h₁, ← h₂, ← h₃]
  ring

theorem pinLift_chartFreeLift (x : OrdinaryChart) : pinLift (chartFreeLift x) = chartPoly x := by
  apply MvPolynomial.funext
  intro w
  rw [eval_pinLift, chartFreeLift_eval _ _ (by simp)]
  simp

theorem chartFreeLift_norm (x : OrdinaryChart) :
    polydiskNorm (chartFreeLift x) = polydiskNorm (chartPoly x) := by
  simp only [polydiskNorm_eq_torusNorm]
  apply le_antisymm
  · refine iSup_le fun z => ?_
    have hz : z.val 0 ≠ 0 := by
      intro h
      have h₀ := z.property 0
      rw [h, norm_zero] at h₀
      exact zero_ne_one h₀
    let w : Torus 3 := ⟨fun i => z.val i.succ / z.val 0, fun i => by
      rw [norm_div, z.property i.succ, z.property 0, div_one]⟩
    change ENNReal.ofReal ‖eval z.val (chartFreeLift x)‖ ≤ torusNorm (chartPoly x)
    rw [chartFreeLift_eval _ _ hz, norm_mul, norm_pow, z.property 0, one_pow, one_mul]
    exact le_iSup (fun w : Torus 3 => ENNReal.ofReal ‖eval w.val (chartPoly x)‖) w
  · refine iSup_le fun w => ?_
    let z : Torus 4 := ⟨Fin.cases 1 w.val, fun i => Fin.cases (by simp) (fun j => w.property j) i⟩
    have hz : z.val 0 = 1 := rfl
    have he : eval z.val (chartFreeLift x) = eval w.val (chartPoly x) := by
      rw [chartFreeLift_eval _ _ (hz ▸ one_ne_zero), hz, one_pow, one_mul]
      simp [z, Fin.cases_succ]
    change ENNReal.ofReal ‖eval w.val (chartPoly x)‖ ≤ torusNorm (chartFreeLift x)
    rw [← he]
    exact le_iSup (fun z : Torus 4 => ENNReal.ofReal ‖eval z.val (chartFreeLift x)‖) z

end Tridisk.FreeCoordinate

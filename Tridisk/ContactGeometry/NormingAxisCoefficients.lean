import Tridisk.ContactGeometry.CenteredQuadratic
import Tridisk.ContactGeometry.CircleSlice
import Tridisk.ContactGeometry.DiskContactDerivative
import Mathlib.Tactic.LinearCombination

/-! An entirely norming coordinate circle forces one of three coefficient
patterns. The middle pattern is a saturated linear factor in the free
coordinate, plus a transverse quadratic. -/

namespace Tridisk.ContactGeometry

open Complex MvPolynomial
open scoped ComplexConjugate

private theorem realAffine_on_circle (u v : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → (u+v*z).im = 0) : v = 0 := by
  have h1 := h 1 norm_one
  have h2 := h (-1) (by simp)
  have h3 := h I (by simp)
  simp [add_im, mul_im] at h1 h2 h3
  apply Complex.ext <;> simp <;> linarith

private theorem rotatedAffine_on_circle (u v : ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → (conj z*(u+v*z)).im = 0) : u = 0 := by
  have h' (z : ℂ) (hz : ‖z‖ = 1) : (v+u*z).im = 0 := by
    have hz' : ‖conj z‖ = 1 := by simpa using hz
    have hprod : z*conj z = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow, ofReal_one]
    have hzfix : conj (conj z) * (u+v*conj z) = v+u*z := by
      rw [conj_conj]
      calc
        _ = v*(z*conj z)+u*z := by ring
        _ = _ := by rw [hprod,mul_one]
    simpa only [hzfix] using h (conj z) hz'
  exact realAffine_on_circle v u h'

noncomputable def axisPoint (ζ : ℂ) : Fin 3 → ℂ :=
  Fin.cases ζ (fun _ => 1)

theorem eval_centeredQuadratic_axisPoint (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ)
    (ζ : ℂ) :
    eval (axisPoint ζ) (centeredQuadratic b A) = 1 + b 0*(ζ-1)+A 0 0*(ζ-1)^2 := by
  rw [eval_centeredQuadratic]
  simp [axisPoint, Fin.sum_univ_succ]
  ring

private theorem normalizedAxis_transverseSlope
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) (hA : ∀ i j, A i j = A j i)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val (centeredQuadratic b A)‖ ≤ 1)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (i : Fin 2)
    (u : ℂ) (hu : ‖u‖ = 1) (hval : eval (axisPoint ζ) (centeredQuadratic b A) = u) :
    let d := conj u*(b i.succ+2*A 0 i.succ*(ζ-1))
    d.im = 0 ∧ 0 ≤ d.re := by
  let d := conj u*(b i.succ+2*A 0 i.succ*(ζ-1))
  let c := conj u*A i.succ i.succ
  have hunit : conj u*u = 1 := by
    rw [← normSq_eq_conj_mul_self, ← Complex.sq_norm, hu, one_pow, ofReal_one]
  have hslice (s : ℂ) (hs : ‖s‖ ≤ 1) : ‖1+d*(s-1)+c*(s-1)^2‖ ≤ 1 := by
    let z : ClosedPolydisk 3 := ⟨Function.update (axisPoint ζ) i.succ s, fun j => by
      by_cases hj : j=i.succ
      · simpa [Function.update,hj] using hs
      · rw [Function.update_of_ne hj]
        refine Fin.cases ?_ (fun _ => ?_) j
        · simpa [axisPoint] using hζ.le
        · simp [axisPoint]⟩
    have hEval : eval z.val (centeredQuadratic b A) =
        u + (b i.succ+2*A 0 i.succ*(ζ-1))*(s-1) + A i.succ i.succ*(s-1)^2 := by
      rw [eval_centeredQuadratic_update b A (axisPoint ζ) i.succ (by simp [axisPoint]), hval]
      simp [axisPoint, Fin.sum_univ_succ, hA i.succ 0] <;> ring_nf <;> simp
    rw [show 1+d*(s-1)+c*(s-1)^2 = conj u * eval z.val (centeredQuadratic b A) by
      rw [hEval]; dsimp [d,c]
      linear_combination -hunit,
      norm_mul, norm_conj, hu, one_mul]
    exact h z
  exact diskContactDerivative c d (fun s hs => (re_le_norm _).trans (hslice s hs))

theorem normingAxis_coefficient_cases
    (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) (hA : ∀ i j, A i j = A j i)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val (centeredQuadratic b A)‖ ≤ 1)
    (haxis : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      ‖eval (axisPoint ζ) (centeredQuadratic b A)‖ = 1) :
    (b 0 = 0 ∧ A 0 0 = 0 ∧ (∀ i : Fin 2, A 0 i.succ = 0)) ∨
      (b 0 = 1 ∧ A 0 0 = 0 ∧
        (∀ i : Fin 2, 2*A 0 i.succ = b i.succ ∧ (b i.succ).im = 0 ∧ 0 ≤ (b i.succ).re)) ∨
      (b 0 = 2 ∧ A 0 0 = 1) := by
  have hraw (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
      ‖(1-b 0+A 0 0)+(b 0-2*A 0 0)*ζ + A 0 0*ζ^2‖ = 1 := by
    rw [show (1-b 0+A 0 0)+(b 0-2*A 0 0)*ζ + A 0 0*ζ^2 =
      1+b 0*(ζ-1)+A 0 0*(ζ-1)^2 by ring, ← eval_centeredQuadratic_axisPoint]
    exact haxis ζ hζ
  rcases normingCircle_coefficients _ _ _ hraw with ⟨_, hb', h00⟩ | ⟨h₀, _, h00⟩ | ⟨h₀,h₁,_⟩
  · have hb : b 0 = 0 := by simpa [h00] using hb'
    refine Or.inl ⟨hb,h00, fun i => ?_⟩
    have hval (ζ : ℂ) : eval (axisPoint ζ) (centeredQuadratic b A) = 1 := by
      simp [eval_centeredQuadratic_axisPoint, hb, h00]
    have hv := realAffine_on_circle (b i.succ-2*A 0 i.succ) (2*A 0 i.succ)
      (fun ζ hζ => by
        have hs := (normalizedAxis_transverseSlope b A hA h ζ hζ i 1 norm_one (hval ζ)).1
        simpa only [map_one, one_mul,
          show b i.succ+2*A 0 i.succ*(ζ-1) =
            b i.succ-2*A 0 i.succ+(2*A 0 i.succ)*ζ by ring] using hs)
    exact (mul_eq_zero.mp hv).resolve_left (by norm_num)
  · have hb : b 0 = 1 := by linear_combination -h₀+h00
    refine Or.inr (Or.inl ⟨hb,h00,fun i => ?_⟩)
    have hval (ζ : ℂ) : eval (axisPoint ζ) (centeredQuadratic b A) = ζ := by
      simp [eval_centeredQuadratic_axisPoint, hb, h00]
    have hu := rotatedAffine_on_circle (b i.succ-2*A 0 i.succ) (2*A 0 i.succ)
      (fun ζ hζ => by
        have hs := (normalizedAxis_transverseSlope b A hA h ζ hζ i ζ hζ (hval ζ)).1
        simpa only [show b i.succ+2*A 0 i.succ*(ζ-1) =
          b i.succ-2*A 0 i.succ+(2*A 0 i.succ)*ζ by ring] using hs)
    have hs := normalizedAxis_transverseSlope b A hA h 1 norm_one i 1 norm_one (hval 1)
    exact ⟨(sub_eq_zero.mp hu).symm, by simpa using hs⟩
  · exact Or.inr (Or.inr ⟨by linear_combination -2*h₀-h₁, by linear_combination -h₀-h₁⟩)

end Tridisk.ContactGeometry


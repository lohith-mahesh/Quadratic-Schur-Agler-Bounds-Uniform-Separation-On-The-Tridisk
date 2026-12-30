import Tridisk.FreeCoordinate.TorusContactFace
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A zero diagonal direction at a scalar torus contact lies in the full
kernel of the negative semidefinite angular Hessian. -/

namespace Tridisk.FreeCoordinate

open Complex ContactGeometry

variable {ι : Type*} [Fintype ι] {d : ℕ}

private theorem torusContactHessian_diag_nonpos (m : ι → Fin d →₀ ℕ) (z : Torus d)
    {q : ι → ℂ} (hq : q ∈ torusCoefficientBall m)
    (hnorm : ‖MvPolynomial.eval z.val (coefficientPolynomial m q)‖ = 1)
    (w : Fin d → ℝ) :
    torusContactHessian (coefficientPolynomial m q) z.val w w ≤ 0 := by
  rw [coefficientMoment_hessian]
  exact (coefficientMoment_contact m w z hq (by rwa [coefficientMoment_zero])).2

theorem torusFlatFace_hessian_null (m : ι → Fin d →₀ ℕ) (z : Torus d) (v : Fin d → ℝ)
    {p q : ι → ℂ} (hnorm : ‖coefficientMoment m z.val v 0 p‖ = 1)
    (hq : q ∈ torusFlatFace m z v p) (w : Fin d → ℝ) :
    torusContactHessian (coefficientPolynomial m q) z.val v w = 0 := by
  let H := torusContactHessian (coefficientPolynomial m q) z.val
  have hdiag (u : Fin d → ℝ) : H u u ≤ 0 :=
    torusContactHessian_diag_nonpos m z hq.1 (by rw [← coefficientMoment_zero m z.val v, hq.2.1, hnorm]) u
  have hzero : H v v = 0 := torusFlatFace_hessian m z v hq
  have hsym (a b) : H a b = H b a := torusContactHessian_symm _ _ a b
  have hadd (a b c) : H a (b + c) = H a b + H a c :=
    (torusContactHessianLinear (coefficientPolynomial m q) z.val a).map_add b c
  have hsmul (a c) (t : ℝ) : H a (t • c) = t * H a c :=
    (torusContactHessianLinear (coefficientPolynomial m q) z.val a).map_smul t c
  let F (t : ℝ) := t * (2 * H v w) + t ^ 2 * H w w
  have hF (t : ℝ) : F t = H (v + t • w) (v + t • w) := by
    rw [hadd, hsmul, hsym (v + t • w) v, hsym (v + t • w) w, hadd, hadd,
      hsmul, hsmul, ← hsym v w, hzero]
    dsimp [F]
    ring
  have hMax : IsLocalMax F 0 := Filter.Eventually.of_forall fun t ↦ by
    rw [hF, hF, zero_smul, add_zero, hzero]
    exact hdiag _
  have hd : HasDerivAt F (2 * H v w) 0 := by
    have h₁ := hasDerivAt_mul_const (x := (0 : ℝ)) (2 * H v w)
    have h₂ := ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (H w w)
    simpa [F] using h₁.add h₂
  have he := hMax.hasDerivAt_eq_zero hd
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

end Tridisk.FreeCoordinate

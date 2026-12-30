import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! Exact jets of finite exponential sums on the curved contact path.
The phase is quadratic in the real path parameter. -/

namespace Tridisk.ContactGeometry

open Complex Polynomial

private noncomputable def curvedPhase (a b : ℂ) : ℂ[X] :=
  C a * X + C b * X^2

private noncomputable def curvedMultiplier (a b : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => (curvedMultiplier a b n).derivative +
      curvedMultiplier a b n * (curvedPhase a b).derivative

variable {ι : Type*} [Fintype ι]

noncomputable def curvedJet (c a b : ι → ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j, (c j * ((curvedMultiplier (a j) (b j) n).eval (t : ℂ) *
    exp ((curvedPhase (a j) (b j)).eval (t : ℂ)))).re

theorem curvedJet_zero (c a b : ι → ℂ) (t : ℝ) :
    curvedJet c a b 0 t =
      ∑ j, (c j * exp (a j * (t : ℂ) + b j * (t : ℂ)^2)).re := by
  simp [curvedJet,curvedMultiplier,curvedPhase]

theorem hasDerivAt_curvedJet (c a b : ι → ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (curvedJet c a b n) (curvedJet c a b (n+1) t) t := by
  unfold curvedJet
  apply HasDerivAt.sum
  intro j _
  let P := curvedMultiplier (a j) (b j) n
  let Q := curvedPhase (a j) (b j)
  have hP := P.hasDerivAt (t : ℂ)
  have hQ := Q.hasDerivAt (t : ℂ)
  have he := (Complex.hasDerivAt_exp (Q.eval (t : ℂ))).comp (t : ℂ) hQ
  have h := ((hP.mul he).const_mul (c j)).real_of_complex
  convert h using 1
  simp only [curvedMultiplier,P,Q,eval_add,eval_mul,Function.comp_apply]
  congr 1
  ring

theorem curvedJet_origin_zero (c a b : ι → ℂ) :
    curvedJet c a b 0 0 = ∑ j, (c j).re := by
  simp [curvedJet_zero]

theorem curvedJet_origin_one (c a b : ι → ℂ) :
    curvedJet c a b 1 0 = ∑ j, (c j*a j).re := by
  simp [curvedJet,curvedMultiplier,curvedPhase,derivative_add,derivative_mul,derivative_pow]

theorem curvedJet_origin_two (c a b : ι → ℂ) :
    curvedJet c a b 2 0 = ∑ j, (c j*((a j)^2+2*b j)).re := by
  unfold curvedJet
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg Complex.re
  simp [curvedMultiplier,curvedPhase,derivative_add,derivative_mul,derivative_pow]; ring_nf; simp

theorem curvedJet_origin_three (c a b : ι → ℂ) :
    curvedJet c a b 3 0 = ∑ j, (c j*((a j)^3+6*(a j)*(b j))).re := by
  unfold curvedJet
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg Complex.re
  simp [curvedMultiplier,curvedPhase,derivative_add,derivative_mul,derivative_pow]; ring_nf; simp

theorem curvedJet_origin_four (c a b : ι → ℂ) :
    curvedJet c a b 4 0 =
      ∑ j, (c j*((a j)^4+12*(a j)^2*(b j)+12*(b j)^2)).re := by
  unfold curvedJet
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg Complex.re
  simp [curvedMultiplier,curvedPhase,derivative_add,derivative_mul,derivative_pow]; ring_nf; simp

end Tridisk.ContactGeometry


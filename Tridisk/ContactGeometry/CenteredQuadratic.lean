import Tridisk.MixedDegree.HomogeneousLift
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Coefficient chart for a quadratic at the all-ones torus point. -/

namespace Tridisk.ContactGeometry

open MvPolynomial

noncomputable def centeredQuadratic (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) :
    Polynomial 3 :=
  1 + (∑ i, C (b i) * (X i - 1)) +
    ∑ i, ∑ j, C (A i j) * (X i - 1) * (X j - 1)

theorem eval_centeredQuadratic (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ)
    (z : Fin 3 → ℂ) :
    eval z (centeredQuadratic b A) =
      1 + (∑ i, b i * (z i - 1)) + ∑ i, ∑ j, A i j * (z i - 1) * (z j - 1) := by
  simp [centeredQuadratic]

theorem exists_centeredQuadratic_of_contact (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (hcontact : eval (fun _ => 1) p = 1) :
    ∃ (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ),
      (∀ i j, A i j = A j i) ∧ p = centeredQuadratic b A := by
  obtain ⟨B, hSym, hB⟩ := exists_symmetric_homogeneousLift p hp
  let b (i : Fin 3) : ℂ := ∑ j : Fin 4, (B i.succ j + B j i.succ)
  let A (i j : Fin 3) : ℂ := B i.succ j.succ
  have hpoint (z : Fin 3 → ℂ) : eval z p =
      ∑ i : Fin 4, ∑ j : Fin 4, B i j * Fin.cases 1 z i * Fin.cases 1 z j := by
    calc
      _ = eval z (pinLift (quadraticPolynomial B)) := by rw [hB, pinLift_homogeneousLift]
      _ = _ := by simp only [eval_pinLift,eval_quadraticPolynomial,mul_assoc]
  have hone : (∑ i : Fin 4, ∑ j : Fin 4, B i j) = 1 := by
    rw [hpoint] at hcontact
    have hc (i : Fin 4) :
        Fin.cases (motive := fun _ : Fin 4 => ℂ) 1 (fun _ => 1) i = (1 : ℂ) := by
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    simpa only [hc, mul_one] using hcontact
  refine ⟨b, A, fun i j => hSym.apply j.succ i.succ, ?_⟩
  apply MvPolynomial.funext
  intro z
  rw [hpoint, eval_centeredQuadratic]
  let δ (i : Fin 4) : ℂ := Fin.cases 0 (fun k => z k-1) i
  have hd (i : Fin 4) : Fin.cases 1 z i = 1+δ i := by
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [δ]
  simp_rw [hd, show ∀ c x y : ℂ, c*(1+x)*(1+y) = c+c*x+c*y+c*x*y by
    intros; ring, Finset.sum_add_distrib]
  rw [hone]
  have hlin :
      (∑ i : Fin 4, ∑ j : Fin 4, B i j*δ i)+(∑ i : Fin 4, ∑ j : Fin 4, B i j*δ j) =
      ∑ i : Fin 4, (∑ j : Fin 4, (B i j+B j i))*δ i := by
    have hs : (∑ i : Fin 4, ∑ j : Fin 4, B i j*δ j) =
        ∑ j : Fin 4, ∑ i : Fin 4, B i j*δ j := Finset.sum_comm
    rw [hs, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      simp only [add_mul]
  have hlin' :
      (∑ i : Fin 4, ∑ j : Fin 4, B i j*δ i)+(∑ i : Fin 4, ∑ j : Fin 4, B i j*δ j) =
      ∑ i : Fin 3, b i*(z i-1) := by
    rw [hlin, Fin.sum_univ_succ]
    simp [δ,b]
  have hquad : (∑ i : Fin 4, ∑ j : Fin 4, B i j*δ i*δ j) =
      ∑ i : Fin 3, ∑ j : Fin 3, A i j*(z i-1)*(z j-1) := by
    rw [Fin.sum_univ_succ]
    simp only [δ,Fin.cases_zero,Fin.cases_succ,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp [δ,A]
  rw [hquad, add_assoc (1:ℂ),hlin']

/-- Relative to a point whose coordinate `i` is one, its one-variable
slice has the displayed linear slope and quadratic coefficient. -/
theorem eval_centeredQuadratic_update (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ)
    (z : Fin 3 → ℂ) (i : Fin 3) (hz : z i = 1) (s : ℂ) :
    eval (Function.update z i s) (centeredQuadratic b A) =
      eval z (centeredQuadratic b A) +
      (b i + ∑ j, (A i j+A j i)*(z j-1))*(s-1) + A i i*(s-1)^2 := by
  rw [eval_centeredQuadratic, eval_centeredQuadratic]
  fin_cases i
  · change z 0 = 1 at hz
    simp [Fin.sum_univ_succ, Function.update, hz]
    ring
  · change z 1 = 1 at hz
    simp [Fin.sum_univ_succ, Function.update, hz]
    ring
  · change z 2 = 1 at hz
    simp [Fin.sum_univ_succ, Function.update, hz]
    ring

end Tridisk.ContactGeometry


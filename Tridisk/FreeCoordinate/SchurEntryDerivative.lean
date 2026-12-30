import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Entrywise differentiation of a finite matrix Schur block over the reals. -/

namespace Tridisk.FreeCoordinate.SchurEntryDerivative

open Filter Matrix
open scoped Topology BigOperators

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

def EntryDeriv (A : ℝ → Matrix ι κ ℝ) (A' : Matrix ι κ ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) 0

theorem EntryDeriv.sub
    {A B : ℝ → Matrix ι κ ℝ} {A' B' : Matrix ι κ ℝ}
    (ha : EntryDeriv A A') (hb : EntryDeriv B B') :
    EntryDeriv (fun t => A t - B t) (A' - B') :=
  fun i j => (ha i j).sub (hb i j)

theorem EntryDeriv.mul
    {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ μ ℝ}
    {A' : Matrix ι κ ℝ} {B' : Matrix κ μ ℝ}
    (ha : EntryDeriv A A') (hb : EntryDeriv B B') :
    EntryDeriv (fun t => A t * B t) (A' * B 0 + A 0 * B') := by
  intro i j
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.sum (fun k _ => (ha i k).mul (hb k j))

private theorem det_differentiable (A : ℝ → Matrix ι ι ℝ)
    (ha : ∀ i j, DifferentiableAt ℝ (fun t => A t i j) 0) :
    DifferentiableAt ℝ (fun t => (A t).det) 0 := by
  classical
  simp only [Matrix.det_apply]
  apply DifferentiableAt.sum
  intro σ _
  exact (DifferentiableAt.finset_prod (fun i _ => ha (σ i) i)).const_smul (↑(Equiv.Perm.sign σ) : ℤ)

private theorem inverse_differentiable
    (A : ℝ → Matrix ι ι ℝ) {A' : Matrix ι ι ℝ}
    (ha : EntryDeriv A A') (hd : (A 0).det ≠ 0) (i j : ι) :
    DifferentiableAt ℝ (fun t => (A t)⁻¹ i j) 0 := by
  have hA := det_differentiable A (fun i j => (ha i j).differentiableAt)
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply (hA.inv hd).mul
  apply det_differentiable
  intro k l
  by_cases h : k = j
  · simpa [Matrix.updateRow_apply,h] using
      (differentiableAt_const (c := (Pi.single i (1:ℝ)) l) : DifferentiableAt ℝ _ 0)
  · simpa [Matrix.updateRow_apply,h] using (ha k l).differentiableAt

theorem EntryDeriv.inv
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ}
    (ha : EntryDeriv A A') (hdet : (A 0).det ≠ 0) :
    EntryDeriv (fun t => (A t)⁻¹) (-((A 0)⁻¹ * A' * (A 0)⁻¹)) := by
  let X : ℝ → Matrix ι ι ℝ := fun t => (A t)⁻¹
  let X' : Matrix ι ι ℝ := fun i j => deriv (fun t => X t i j) 0
  have hX : EntryDeriv X X' := fun i j => (inverse_differentiable A ha hdet i j).hasDerivAt
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), (A t).det ≠ 0 :=
    ((det_differentiable A (fun i j => (ha i j).differentiableAt)).continuousAt.tendsto).eventually_ne hdet
  have hz : A' * X 0 + A 0 * X' = 0 := by
    ext i j
    have hp := (ha.mul hX) i j
    have he : (fun t => (A t * X t) i j) =ᶠ[𝓝 (0:ℝ)] fun _ => (1 : Matrix ι ι ℝ) i j := by
      filter_upwards [hnear] with t ht
      change (A t * (A t)⁻¹) i j = _
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)]
    exact hp.unique ((hasDerivAt_const 0 ((1 : Matrix ι ι ℝ) i j)).congr_of_eventuallyEq he)
  have hleft : X 0 * A 0 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have h' := congrArg (fun a => X 0 * a) hz
  change X 0 * (A' * X 0 + A 0 * X') = X 0 * 0 at h'
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hleft,Matrix.one_mul,Matrix.mul_zero] at h'
  have hval : X' = -(X 0 * A' * X 0) := eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using h')
  rw [hval] at hX
  exact hX

theorem schur
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {C : ℝ → Matrix μ ι ℝ} {D : ℝ → Matrix μ κ ℝ}
    {A' : Matrix ι ι ℝ} {B' : Matrix ι κ ℝ}
    {C' : Matrix μ ι ℝ} {D' : Matrix μ κ ℝ}
    (ha : EntryDeriv A A') (hb : EntryDeriv B B') (hc : EntryDeriv C C')
    (hd : EntryDeriv D D') (hdet : (A 0).det ≠ 0) :
    let X := (A 0)⁻¹
    EntryDeriv (fun t => D t - C t * (A t)⁻¹ * B t)
      (D' - C' * (X * B 0) + (C 0 * X * A' * (X * B 0) - C 0 * X * B')) := by
  dsimp only
  have h := hd.sub ((hc.mul (ha.inv hdet)).mul hb)
  convert h using 1
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  abel

end Tridisk.FreeCoordinate.SchurEntryDerivative

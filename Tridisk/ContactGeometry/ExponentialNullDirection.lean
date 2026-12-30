import Tridisk.ContactGeometry.CurvedContactJets
import Tridisk.ContactGeometry.LeadingContactDerivative
import Tridisk.ContactGeometry.NullDirectionBlock
import Mathlib.Tactic.Linarith

/-! Necessary angular jet conditions at a degenerate contact of a finite
exponential sum. The block inequality does not exclude the branch. -/

namespace Tridisk.ContactGeometry

open Complex
open scoped Topology

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

noncomputable def exponentialContactValue (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ) (x : E) : ℝ :=
  ∑ j, (c j * exp (ω j x)).re

noncomputable def exponentialContactGradient (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ) (v : E) : ℝ :=
  ∑ j, (c j * ω j v).re

noncomputable def exponentialContactHessian (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ)
    (v w : E) : ℝ :=
  ∑ j, (c j * ω j v * ω j w).re

theorem exponentialContactHessian_symm (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ)
    (v w : E) : exponentialContactHessian c ω v w = exponentialContactHessian c ω w v := by
  unfold exponentialContactHessian
  exact Finset.sum_congr rfl fun j _ => by congr 1; ring

noncomputable def exponentialContactHessianLinear (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ)
    (v : E) : E →ₗ[ℝ] ℝ where
  toFun w := exponentialContactHessian c ω v w
  map_add' x y := by simp [exponentialContactHessian,map_add,mul_add,add_re,Finset.sum_add_distrib]
  map_smul' t w := by
    simp only [exponentialContactHessian,map_smul,Complex.real_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Complex.re_ofReal_mul]
      congr 1
      ring

noncomputable def exponentialContactCubic (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ)
    (v : E) : E →ₗ[ℝ] ℝ where
  toFun w := ∑ j, (c j * (ω j v)^2 * ω j w).re
  map_add' x y := by simp [map_add,mul_add,add_re,Finset.sum_add_distrib]
  map_smul' t w := by
    simp only [map_smul,Complex.real_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Complex.re_ofReal_mul]
      congr 1
      ring

noncomputable def exponentialContactQuartic (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ) (v : E) : ℝ :=
  ∑ j, (c j * (ω j v)^4).re

noncomputable def exponentialContactPath (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ)
    (v w : E) : ℕ → ℝ → ℝ :=
  curvedJet c (fun j => ω j v) (fun j => ω j w)

theorem exponentialContactPath_zero (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ)
    (v w : E) (t : ℝ) :
    exponentialContactPath c ω v w 0 t =
      exponentialContactValue c ω (t • v+t^2 • w) := by
  rw [exponentialContactPath,curvedJet_zero,exponentialContactValue]
  simp only [map_add,map_smul,Complex.real_smul,Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : ω j v * (t : ℂ) + ω j w * (t : ℂ)^2 =
      (t : ℂ) * ω j v + (t : ℂ)^2 * ω j w := by ring
  rw [he]

theorem exponentialContactPath_one (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ) (v w : E) :
    exponentialContactPath c ω v w 1 0 = exponentialContactGradient c ω v :=
  curvedJet_origin_one _ _ _

theorem exponentialContactPath_two (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ) (v w : E) :
    exponentialContactPath c ω v w 2 0 =
      exponentialContactHessian c ω v v + 2 * exponentialContactGradient c ω w := by
  rw [exponentialContactPath,curvedJet_origin_two]
  simp only [exponentialContactHessian,exponentialContactGradient,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.re_ofReal_mul,← Complex.add_re]
  congr 1
  push_cast
  ring

theorem exponentialContactPath_three (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ) (v w : E) :
    exponentialContactPath c ω v w 3 0 =
      exponentialContactCubic c ω v v + 6 * exponentialContactHessian c ω v w := by
  rw [exponentialContactPath,curvedJet_origin_three]
  simp only [exponentialContactHessian,exponentialContactCubic,LinearMap.coe_mk,
    AddHom.coe_mk,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.re_ofReal_mul,← Complex.add_re]
  congr 1
  push_cast
  ring

theorem exponentialContactPath_four (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ) (v w : E) :
    exponentialContactPath c ω v w 4 0 =
      exponentialContactQuartic c ω v + 12 * exponentialContactCubic c ω v w +
        12 * exponentialContactHessian c ω w w := by
  rw [exponentialContactPath,curvedJet_origin_four]
  simp only [exponentialContactQuartic,exponentialContactHessian,exponentialContactCubic,
    LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [← Complex.re_ofReal_mul,← Complex.add_re]
  congr 1
  push_cast
  ring

theorem exponentialContact_nullDirection_condition
    (c : ι → ℂ) (ω : ι → E →ₗ[ℝ] ℂ) (v : E)
    (hmax : ∀ x, exponentialContactValue c ω x ≤ exponentialContactValue c ω 0)
    (hv : ∀ w, exponentialContactHessian c ω v w = 0) :
    exponentialContactCubic c ω v v = 0 ∧
      ∀ w : E, ∀ s : ℝ, 0 ≤ -exponentialContactHessian c ω w w -
        s * exponentialContactCubic c ω v w - s^2 * exponentialContactQuartic c ω v / 12 := by
  let g (u w : E) := exponentialContactPath c ω u w
  have hMaxPath (u w : E) (t : ℝ) : g u w 0 t ≤ g u w 0 0 := by
    calc
      _ = exponentialContactValue c ω (t • u+t^2 • w) := exponentialContactPath_zero _ _ _ _ _
      _ ≤ exponentialContactValue c ω 0 := hmax _
      _ = _ := by simp [g,exponentialContactPath_zero]
  have hDeriv (u w : E) (m : ℕ) (t : ℝ) :
      HasDerivAt (g u w m) (g u w (m+1) t) t := hasDerivAt_curvedJet _ _ _ _ _
  have hFirst (u : E) : exponentialContactGradient c ω u = 0 := by
    have hf : IsLocalMax (g u 0 0) 0 := Filter.Eventually.of_forall (hMaxPath u 0)
    have h := hf.hasDerivAt_eq_zero (hDeriv u 0 0 0)
    exact (exponentialContactPath_one c ω u 0).symm.trans h
  have hSecond (w : E) : exponentialContactHessian c ω w w ≤ 0 := by
    have h := topDerivative_nonpos_at_maximum (g w 0) 2 (by decide)
      (hDeriv w 0) (hMaxPath w 0) (by
        intro m hm hm'
        have h1 : m = 1 := by omega
        subst m
        exact (exponentialContactPath_one c ω w 0).trans (hFirst w))
    simpa [g,exponentialContactPath_two,hFirst] using h
  have hCub (u : E) (hu : exponentialContactHessian c ω u u = 0) :
      exponentialContactCubic c ω u u ≤ 0 := by
    have h := topDerivative_nonpos_at_maximum (g u 0) 3 (by decide)
      (hDeriv u 0) (hMaxPath u 0) (by
        intro m hm hm'
        have hc : m=1 ∨ m=2 := by omega
        rcases hc with rfl | rfl
        · exact (exponentialContactPath_one c ω u 0).trans (hFirst u)
        · simp [g,exponentialContactPath_two,hu,hFirst])
    simpa [g,exponentialContactPath_three,exponentialContactHessian] using h
  have hNegH : exponentialContactHessian c ω (-v) (-v) = 0 := by
    simpa [exponentialContactHessian] using hv v
  have hNegC : exponentialContactCubic c ω (-v) (-v) = -exponentialContactCubic c ω v v := by
    simp only [exponentialContactCubic,LinearMap.coe_mk,AddHom.coe_mk,map_neg,neg_sq,
      mul_neg,Complex.neg_re,Finset.sum_neg_distrib]
  have hcubic : exponentialContactCubic c ω v v = 0 := by
    have h₁ := hCub v (hv v)
    have h₂ := hCub (-v) hNegH
    rw [hNegC] at h₂
    linarith
  refine ⟨hcubic,?_⟩
  let Q (w : E) := -exponentialContactHessian c ω w w
  let L := -exponentialContactCubic c ω v
  let a := -exponentialContactQuartic c ω v / 12
  have hQ (k : ℝ) (w : E) : Q (k • w) = k^2 * Q w := by
    have hval : exponentialContactHessian c ω (k • w) (k • w) =
        k^2 * exponentialContactHessian c ω w w := by
      unfold exponentialContactHessian
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_smul,Complex.real_smul]
      rw [← Complex.re_ofReal_mul]
      congr 1
      push_cast
      ring
    dsimp only [Q]
    rw [hval,mul_neg]
  have hexp (w : E) : 0 ≤ Q w + L w + a := by
    have h := topDerivative_nonpos_at_maximum (g v w) 4 (by decide)
      (hDeriv v w) (hMaxPath v w) (by
        intro m hm hm'
        have hc : m=1 ∨ m=2 ∨ m=3 := by omega
        rcases hc with rfl | rfl | rfl
        · exact (exponentialContactPath_one c ω v w).trans (hFirst v)
        · simp [g,exponentialContactPath_two,hv,hFirst]
        · simp [g,exponentialContactPath_three,hv,hcubic])
    rw [show g v w 4 0 = _ from exponentialContactPath_four c ω v w] at h
    dsimp [Q,L,a]
    linarith
  intro w s
  have h := nullDirectionBlock_nonneg Q L hQ (fun w => by dsimp [Q]; linarith [hSecond w])
    hexp w s
  dsimp [Q,L,a] at h
  linarith only [h]

end Tridisk.ContactGeometry


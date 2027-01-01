import Tridisk.MixedDegree.PinnedSliceLens
import Tridisk.MixedDegree.PinnedSliceRadial

/-! Torus sign probes for the lens containing the affine coefficients. -/

namespace Tridisk.MixedDegree

open Complex

private theorem norm_complex_of_squares (x y : ℝ) (h : x^2+y^2=1) :
    ‖(⟨x,y⟩ : ℂ)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [Complex.sq_norm,Complex.normSq_apply]
  change x*x+y*y=1^2
  nlinarith only [h]

/-- The complementary homogeneous scalar chart produces the signed-probe
hypothesis of the real lens lemma directly from torus tests. -/
theorem pinnedSliceLens_of_torus_signs {n : ℕ}
    (d : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (b : (Fin n → ℂ) →ₗ[ℂ] ℂ) (a D : ℝ)
    (hd : d (fun _ => 1) (fun _ => 1) = (D : ℂ))
    (h : ∀ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) → ∀ w : ℂ, ‖w‖ = 1 →
      ‖d z z + b z*w + (a : ℂ)*w^2‖ ≤ 1)
    (σ : Fin n → ℝ) (hs : ∀ j, σ j=1 ∨ σ j= -1)
    (hΔ : 0 < 1-a-D) (hU : 0 < 2*a+(1-a-D)) (hU' : 2*a+(1-a-D) < 11/25) :
    let v := b (fun j => (σ j : ℂ))
    (|v.re|+2*(2*a+(1-a-D)))^2/(8*(2*a+(1-a-D)))+v.im^2/(8*(1-a-D)) ≤ 1 := by
  let m : Fin n → ℂ := fun _ => 1
  let q : Fin n → ℂ := fun j => (σ j : ℂ)
  let v := b q
  change (|v.re|+2*(2*a+(1-a-D)))^2/(8*(2*a+(1-a-D)))+v.im^2/(8*(1-a-D)) ≤ 1
  have hq (j : Fin n) : ‖q j‖ = 1 := by
    rcases hs j with hJ|hJ <;> simp [q,hJ]
  have hV : ‖v‖ ≤ 1 := norm_linearCoefficient_le_one_of_torus _ _ _ (h q hq)
  have hV2 : v.re^2+v.im^2 ≤ 1 := by
    have hh := (sq_le_sq₀ (norm_nonneg v) zero_le_one).2 hV
    rw [Complex.sq_norm,Complex.normSq_apply] at hh
    nlinarith only [hh]
  have hqD : (d q q).re ≤ 1-a-|v.re| := by
    have hp := (Complex.re_le_norm _).trans (h q hq 1 (by simp))
    have hn := (Complex.re_le_norm _).trans (h q hq (-1) (by simp))
    simp [Complex.add_re,Complex.ofReal_re] at hp hn
    rcases le_total 0 v.re with hy|hy
    · rw [abs_of_nonneg hy]
      change (d q q).re + v.re + a ≤ 1 at hp
      linarith only [hp]
    · rw [abs_of_nonpos hy]
      change (d q q).re + -v.re + a ≤ 1 at hn
      linarith only [hn]
  apply pinnedSliceLens_of_signed_probe _ _ _ _ hU hΔ hU' hV2
  intro c s hcs t ht ht'
  let r := Real.sqrt (1-t^2)
  have hR : r^2 = 1-t^2 := Real.sq_sqrt (by
    have hP := mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 1+t by linarith)
    nlinarith only [hP])
  let ip := (t : ℂ)*I
  let zp := (r : ℂ) • m + ip • q
  let zm := (r : ℂ) • m - ip • q
  have hzp (j : Fin n) : ‖zp j‖ = 1 := by
    have hZ : zp j = ⟨r,t*σ j⟩ := by apply Complex.ext <;> simp [zp,m,q,ip]
    rw [hZ]
    apply norm_complex_of_squares
    rcases hs j with hJ|hJ <;> rw [hJ] <;> nlinarith only [hR]
  have hzm (j : Fin n) : ‖zm j‖ = 1 := by
    have hZ : zm j = ⟨r,-(t*σ j)⟩ := by apply Complex.ext <;> simp [zm,m,q,ip]
    rw [hZ]
    apply norm_complex_of_squares
    rcases hs j with hJ|hJ <;> rw [hJ] <;> nlinarith only [hR]
  let w : ℂ := ⟨-c,-s⟩
  have hw : ‖w‖ = 1 := norm_complex_of_squares _ _ (by simpa only [neg_sq] using hcs)
  let P (z : Fin n → ℂ) (u : ℂ) := d z z + b z*u + (a : ℂ)*u^2
  have hsum : P zp w + P zm (-w) =
      2*((r : ℂ)^2*(D : ℂ)+ip^2*d q q+ip*v*w+(a : ℂ)*w^2) := by
    dsimp [P,zp,zm,v]
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul,show d m m = (D : ℂ) from hd]
    have hScale : d (r • m) (r • m) = (r : ℂ)^2*(D : ℂ) := by
      change d ((r : ℂ) • m) ((r : ℂ) • m) = _
      have ho : d ((r : ℂ) • m) = (r : ℂ) • d m := d.map_smul _ _
      have hi := (d ((r : ℂ) • m)).map_smul (r : ℂ) m
      rw [hi,ho,LinearMap.smul_apply,show d m m = (D : ℂ) from hd]
      simp only [smul_eq_mul,pow_two,mul_assoc]
    rw [hScale]
    ring
  have hp := (Complex.re_le_norm _).trans (h zp hzp w hw)
  have hn := (Complex.re_le_norm _).trans (h zm hzm (-w) (by simpa using hw))
  change (P zp w).re ≤ 1 at hp
  change (P zm (-w)).re ≤ 1 at hn
  have he := congrArg Complex.re hsum
  simp only [Complex.add_re] at he
  have hE : (2*((r : ℂ)^2*(D : ℂ)+ip^2*d q q+ip*v*w+(a : ℂ)*w^2) : ℂ).re =
      2*(r^2*D-t^2*(d q q).re+t*(v.im*c+v.re*s)+a*(c^2-s^2)) := by
    simp [ip,w,pow_two]
    ring
  rw [hE] at he
  have hsum' : r^2*D-t^2*(d q q).re+t*(v.im*c+v.re*s)+a*(c^2-s^2) ≤ 1 := by
    linarith only [he,hp,hn]
  rw [hR] at hsum'
  have hb := mul_le_mul_of_nonneg_left hqD (sq_nonneg t)
  have hc := congrArg (fun x : ℝ => (1-a-D)*x) hcs
  have heq :
      (1-a-D)*c^2+(2*a+(1-a-D))*s^2 = 1-D-a*(c^2-s^2) := by
    change (1-a-D)*(c^2+s^2) = (1-a-D)*1 at hc
    nlinarith only [congrArg (fun x : ℝ => a*x) hcs,hc]
  rw [heq]
  nlinarith only [hsum',hb]

end Tridisk.MixedDegree

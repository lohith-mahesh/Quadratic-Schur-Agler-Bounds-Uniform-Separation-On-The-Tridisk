import Tridisk.MixedDegree.PinnedSliceRadialPolynomial

/-! Integer-only radial Bernstein checker. No rational normalization, gcd, generic
vectors, binomial coefficients or nested sums occur in the executable checker. -/

namespace Tridisk.Certificates

open Tridisk.MixedDegree

/-- Raw fraction; denominator positivity is certified before interpreting it. -/
structure RadialRawRat where
  num : ℤ
  den : ℕ
  deriving Repr, DecidableEq

noncomputable def RadialRawRat.val (x : RadialRawRat) : ℝ := (x.num : ℝ)/(x.den : ℝ)

def RadialRawRat.good (x : RadialRawRat) : Bool := decide (0 < x.den)

def RadialRawRat.le (x y : RadialRawRat) : Bool :=
  decide (x.num * (y.den : ℤ) ≤ y.num * (x.den : ℤ))

def RadialRawRat.lt (x y : RadialRawRat) : Bool :=
  decide (x.num * (y.den : ℤ) < y.num * (x.den : ℤ))

theorem RadialRawRat.den_pos {x : RadialRawRat} (hx : x.good = true) :
    0 < (x.den : ℝ) := by
  exact_mod_cast (of_decide_eq_true hx : 0 < x.den)

theorem RadialRawRat.le_sound {x y : RadialRawRat} (hx : x.good = true) (hy : y.good = true)
    (h : x.le y = true) : x.val ≤ y.val := by
  exact (div_le_div_iff₀ (den_pos hx) (den_pos hy)).2 (by
    exact_mod_cast (of_decide_eq_true h : x.num * (y.den : ℤ) ≤ y.num * (x.den : ℤ)))

theorem RadialRawRat.lt_sound {x y : RadialRawRat} (hx : x.good = true) (hy : y.good = true)
    (h : x.lt y = true) : x.val < y.val := by
  exact (div_lt_div_iff₀ (den_pos hx) (den_pos hy)).2 (by
    exact_mod_cast (of_decide_eq_true h : x.num * (y.den : ℤ) < y.num * (x.den : ℤ)))

private structure Sextic where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ

private def Sextic.nonneg (p : Sextic) : Bool :=
  decide (0 ≤ p.c0) && decide (0 ≤ p.c1) && decide (0 ≤ p.c2) &&
  decide (0 ≤ p.c3) && decide (0 ≤ p.c4) && decide (0 ≤ p.c5) && decide (0 ≤ p.c6)

private noncomputable def Sextic.value (p : Sextic) (x : ℝ) : ℝ :=
  p.c0 + p.c1*x + p.c2*x^2 + p.c3*x^3 + p.c4*x^4 + p.c5*x^5 + p.c6*x^6

private noncomputable def Sextic.bernstein (p : Sextic) (x : ℝ) : ℝ :=
  p.c0*(1-x)^6 + 6*p.c1*x*(1-x)^5 + 15*p.c2*x^2*(1-x)^4 +
  20*p.c3*x^3*(1-x)^3 + 15*p.c4*x^4*(1-x)^2 + 6*p.c5*x^5*(1-x) + p.c6*x^6

private theorem Sextic.bernstein_nonneg (p : Sextic) (x : ℝ) (hp : p.nonneg = true)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ p.bernstein x := by
  simp only [Sextic.nonneg, Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨hc0,hc1⟩,hc2⟩,hc3⟩,hc4⟩,hc5⟩,hc6⟩
  have h0 : (0:ℝ) ≤ p.c0 := by exact_mod_cast hc0
  have h1 : (0:ℝ) ≤ p.c1 := by exact_mod_cast hc1
  have h2 : (0:ℝ) ≤ p.c2 := by exact_mod_cast hc2
  have h3 : (0:ℝ) ≤ p.c3 := by exact_mod_cast hc3
  have h4 : (0:ℝ) ≤ p.c4 := by exact_mod_cast hc4
  have h5 : (0:ℝ) ≤ p.c5 := by exact_mod_cast hc5
  have h6 : (0:ℝ) ≤ p.c6 := by exact_mod_cast hc6
  have hy : 0 ≤ 1-x := sub_nonneg.mpr hx'
  unfold Sextic.bernstein
  positivity

private def Sextic.change (p : Sextic) (L U R : ℤ) : Sextic :=
  let d := U-L
  let q0 := p.c0*R^6
  let q1 := p.c1*R^5
  let q2 := p.c2*R^4
  let q3 := p.c3*R^3
  let q4 := p.c4*R^2
  let q5 := p.c5*R
  let q6 := p.c6
  ⟨q0+q1*L+q2*L^2+q3*L^3+q4*L^4+q5*L^5+q6*L^6,
   d*(q1+2*q2*L+3*q3*L^2+4*q4*L^3+5*q5*L^4+6*q6*L^5),
   d^2*(q2+3*q3*L+6*q4*L^2+10*q5*L^3+15*q6*L^4),
   d^3*(q3+4*q4*L+10*q5*L^2+20*q6*L^3),
   d^4*(q4+5*q5*L+15*q6*L^2), d^5*(q5+6*q6*L), d^6*q6⟩

private theorem Sextic.change_value (p : Sextic) (L U R : ℤ) (lo hi x : ℝ)
    (hL : (L : ℝ) = (R : ℝ)*lo) (hU : (U : ℝ) = (R : ℝ)*hi) :
    (p.change L U R).value x = (R : ℝ)^6*p.value (lo+(hi-lo)*x) := by
  simp only [Sextic.change, Sextic.value, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_pow, hL, hU]
  ring

private def Sextic.toBernstein (p : Sextic) : Sextic :=
  let t := 60*p.c0
  ⟨t, t+10*p.c1, t+20*p.c1+4*p.c2, t+30*p.c1+12*p.c2+3*p.c3,
   t+40*p.c1+24*p.c2+12*p.c3+4*p.c4,
   t+50*p.c1+40*p.c2+30*p.c3+20*p.c4+10*p.c5,
   60*(p.c0+p.c1+p.c2+p.c3+p.c4+p.c5+p.c6)⟩

private theorem Sextic.toBernstein_value (p : Sextic) (x : ℝ) :
    p.toBernstein.bernstein x = 60*p.value x := by
  simp only [Sextic.toBernstein, Sextic.bernstein, Sextic.value,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

private def rawPower (a g β h : RadialRawRat) : Sextic :=
  let E := (g.den : ℤ)*β.den
  let K := E*a.den
  let G := g.num*(β.den : ℤ)+β.num*(g.den : ℤ)
  let N := ((β.den : ℤ)-β.num)*(g.den : ℤ)
  let T := 2*h.num*a.num*E
  let z0 := G*a.den*h.den
  let z1 := G*a.den*h.num+T
  let z2 := N*a.den*h.den
  let z3 := N*a.den*h.num-T
  let Δ := (h.den : ℤ)^2-h.num^2
  ⟨Δ*z0^2, 2*Δ*z0*z1, Δ*(z1^2+2*z0*z2)-K^2*(h.den : ℤ)^4,
   2*Δ*(z0*z3+z1*z2)-2*K^2*(h.den : ℤ)^3*h.num,
   Δ*(z2^2+2*z1*z3), 2*Δ*z2*z3+2*K^2*(h.den : ℤ)*h.num^3,
   Δ*z3^2+K^2*h.num^4⟩

private theorem rawPower_value (a g β h : RadialRawRat) (x : ℝ)
    (ha : a.good = true) (hg : g.good = true) (hβ : β.good = true) (hh : h.good = true)
    (h0 : 0 ≤ h.val) (h1 : h.val < 1) :
    (rawPower a g β h).value x =
      ((g.den : ℝ)*β.den*a.den*h.den)^2*((h.den : ℝ)^2-(h.num : ℝ)^2)*
      pinnedSliceRadialCapPolynomial a.val g.val β.val h.val x := by
  have haD := RadialRawRat.den_pos ha
  have hgD := RadialRawRat.den_pos hg
  have hβD := RadialRawRat.den_pos hβ
  have hhD := RadialRawRat.den_pos hh
  have hN0 : 0 ≤ (h.num : ℝ) := by simpa only [zero_mul] using (le_div_iff₀ hhD).1 h0
  have hN1 : (h.num : ℝ) < (h.den : ℝ) := (div_lt_one hhD).1 h1
  have hΔ : 0 < (h.den : ℝ)^2-(h.num : ℝ)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hN1) (show 0 < (h.den : ℝ)+(h.num : ℝ) by positivity)]
  have hv : h.val^2/(1-h.val^2) = (h.num : ℝ)^2/((h.den : ℝ)^2-(h.num : ℝ)^2) := by
    unfold RadialRawRat.val
    have hF : 0 < 1-((h.num : ℝ)/(h.den : ℝ))^2 := by
      change 0 < 1-h.val^2
      nlinarith only [mul_pos (show 0 < 1-h.val by linarith) (show 0 < 1+h.val by positivity)]
    apply (div_eq_div_iff hF.ne' hΔ.ne').2
    field_simp [hhD.ne']
    <;> ring
  simp only [rawPower, Sextic.value, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_pow, Int.cast_ofNat, pinnedSliceRadialCapPolynomial, pinnedSliceRadialCapL, hv]
  unfold RadialRawRat.val
  field_simp [haD.ne',hgD.ne',hβD.ne',hhD.ne',hΔ.ne']
  <;> ring

/-- Fully integer Bernstein test for the given external parameters and endpoints.
Parameter constraints and endpoint order are checked separately by the cover. -/
def pinnedSliceRadialRawPiece (a g β h lo hi : RadialRawRat) : Bool :=
  let L := lo.num*(hi.den : ℤ)
  let U := hi.num*(lo.den : ℤ)
  let R := (lo.den : ℤ)*hi.den
  (((rawPower a g β h).change L U R).toBernstein).nonneg

theorem pinnedSliceRadialRawPiece_sound (a g β h lo hi : RadialRawRat) (x : ℝ)
    (ha : a.good = true) (hg : g.good = true) (hβ : β.good = true) (hh : h.good = true)
    (hlo : lo.good = true) (hhi : hi.good = true)
    (hh0 : 0 ≤ h.val) (hh1 : h.val < 1) (hlt : lo.val < hi.val)
    (hlx : lo.val ≤ x) (hxu : x ≤ hi.val)
    (hc : pinnedSliceRadialRawPiece a g β h lo hi = true) :
    0 ≤ pinnedSliceRadialCapPolynomial a.val g.val β.val h.val x := by
  let L := lo.num*(hi.den : ℤ)
  let U := hi.num*(lo.den : ℤ)
  let R := (lo.den : ℤ)*hi.den
  have hL₀ := RadialRawRat.den_pos hlo
  have hU₀ := RadialRawRat.den_pos hhi
  have hD₀ := RadialRawRat.den_pos hh
  have hR : 0 < (R : ℝ) := by dsimp [R]; push_cast; positivity
  have hL : (L : ℝ) = (R : ℝ)*lo.val := by
    simp only [L,R,RadialRawRat.val,Int.cast_mul,Int.cast_natCast]
    field_simp [hL₀.ne']
    <;> ring
  have hU : (U : ℝ) = (R : ℝ)*hi.val := by
    simp only [U,R,RadialRawRat.val,Int.cast_mul,Int.cast_natCast]
    field_simp [hU₀.ne']
    <;> ring
  have hδ : 0 < hi.val-lo.val := sub_pos.mpr hlt
  let y := (x-lo.val)/(hi.val-lo.val)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hlx) hδ.le
  have hy' : y ≤ 1 := (div_le_one hδ).2 (sub_le_sub_right hxu _)
  have he : lo.val+(hi.val-lo.val)*y = x := by dsimp [y]; field_simp [hδ.ne'] <;> ring
  let p := rawPower a g β h
  have hnon := Sextic.bernstein_nonneg ((p.change L U R).toBernstein) y hc hy hy'
  rw [Sextic.toBernstein_value,Sextic.change_value _ _ _ _ _ _ _ hL hU,he] at hnon
  change 0 ≤ 60 * ((R : ℝ)^6 * (rawPower a g β h).value x) at hnon
  rw [rawPower_value a g β h x ha hg hβ hh hh0 hh1] at hnon
  have haD := RadialRawRat.den_pos ha
  have hgD := RadialRawRat.den_pos hg
  have hβD := RadialRawRat.den_pos hβ
  have hhD := RadialRawRat.den_pos hh
  have hN0 : 0 ≤ (h.num : ℝ) := by simpa only [zero_mul] using (le_div_iff₀ hhD).1 hh0
  have hN1 : (h.num : ℝ) < (h.den : ℝ) := (div_lt_one hhD).1 hh1
  have hΔ : 0 < (h.den : ℝ)^2-(h.num : ℝ)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hN1) (show 0 < (h.den : ℝ)+(h.num : ℝ) by positivity)]
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right hnon (by norm_num : (0:ℝ)<60)) (by positivity)) (by positivity)

end Tridisk.Certificates

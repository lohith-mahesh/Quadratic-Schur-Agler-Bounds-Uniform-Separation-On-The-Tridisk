import Tridisk.Certificates.SymmetricLargeWitness

/-! Tensor Bernstein interpolation with the positive Cayley denominator
cleared. A bound on the nine normalized control functionals gives the
same bound throughout the real rectangle, without derivative estimates. -/

namespace Tridisk.SymmetricLarge

def linControl (a b : ℚ) : Fin 3 → ℚ := ![a,(a+b)/2,b]
def sqControl (a b : ℚ) : Fin 3 → ℚ := ![a^2,a*b,b^2]

def controlForm (s t t₂ u u₂ : ℚ) : Form :=
  ![(1,0),(t,0),(t₂,0),
    ((1-t₂)*s*(1-u₂)/(1+u₂),(1-t₂)*2*u/(1+u₂))]

noncomputable def gap (C : Fin 4 → ℂ) (M s t t₂ u u₂ : ℝ) : ℝ :=
  (M-(C 0).re-(C 1).re*t-(C 2).re*t₂)*(1+u₂) -
    (1-t₂)*((C 3).re*s*(1-u₂)-(C 3).im*2*u)

noncomputable def cayley (s u : ℝ) : ℂ :=
  ⟨s*(1-u^2)/(1+u^2), 2*u/(1+u^2)⟩

private theorem pairing_control (C : Fin 4 → ℂ) (s t t₂ u u₂ : ℚ) :
    pairing C (controlForm s t t₂ u u₂) =
      (C 0).re+(C 1).re*(t : ℝ)+(C 2).re*(t₂ : ℝ) +
       (1-(t₂ : ℝ))*((C 3).re*(s : ℝ)*(1-(u₂ : ℝ))-(C 3).im*2*(u : ℝ))/(1+(u₂ : ℝ)) := by
  simp [pairing,controlForm,Fin.sum_univ_four,qtoC,Complex.mul_re]
  ring

private theorem gap_nonneg_of_control (C : Fin 4 → ℂ) (M : ℝ)
    (s t t₂ u u₂ : ℚ) (hu : (0:ℝ) < 1 + (u₂ : ℝ))
    (h : pairing C (controlForm s t t₂ u u₂) ≤ M) :
    0 ≤ gap C M s t t₂ u u₂ := by
  rw [pairing_control] at h
  have H := (div_le_iff₀ hu).mp
    (show (1-(t₂ : ℝ))*((C 3).re*(s : ℝ)*(1-(u₂ : ℝ))-(C 3).im*2*(u : ℝ))/(1+(u₂ : ℝ)) ≤
      M-((C 0).re+(C 1).re*(t : ℝ)+(C 2).re*(t₂ : ℝ)) by linarith only [h])
  unfold gap
  linarith only [H]

private theorem quad_nonneg (A B D l r x : ℝ) (hlr : l < r)
    (hl : l ≤ x) (hr : x ≤ r)
    (h₀ : 0 ≤ A+B*l+D*l^2)
    (h₁ : 0 ≤ A+B*((l+r)/2)+D*(l*r))
    (h₂ : 0 ≤ A+B*r+D*r^2) :
    0 ≤ A+B*x+D*x^2 := by
  let q := (x-l)/(r-l)
  have hd : 0 < r-l := sub_pos.mpr hlr
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hq' : q ≤ 1 := (div_le_one hd).mpr (by linarith only [hr])
  have hx : x = (1-q)*l+q*r := by
    dsimp [q]
    field_simp [hd.ne']
    ring
  have h : A+B*x+D*x^2 = (1-q)^2*(A+B*l+D*l^2) +
      (2*q*(1-q))*(A+B*((l+r)/2)+D*(l*r)) + q^2*(A+B*r+D*r^2) := by
    rw [hx]
    ring
  rw [h]
  exact add_nonneg
    (add_nonneg (mul_nonneg (sq_nonneg _) h₀)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq) (sub_nonneg.mpr hq')) h₁))
    (mul_nonneg (sq_nonneg _) h₂)

/-- The nine rational Bernstein controls suffice on the entire rectangle. -/
theorem rectangle_sound (C : Fin 4 → ℂ) (M : ℝ) (s a b c d : ℚ)
    (hab : a < b) (hcd : c < d) (hc : 0 ≤ c)
    (h : ∀ i j, pairing C
      (controlForm s (linControl a b i) (sqControl a b i)
        (linControl c d j) (sqControl c d j)) ≤ M)
    (t u : ℝ) (ha : (a:ℝ) ≤ t) (hb : t ≤ (b:ℝ))
    (hu₀ : (c:ℝ) ≤ u) (hu₁ : u ≤ (d:ℝ)) :
    (C 0+C 1*(t : ℂ)+C 2*(t : ℂ)^2+C 3*((1-t^2 : ℝ) : ℂ)*cayley (s : ℝ) u).re ≤ M := by
  have h₀ : ∀ i j, 0 ≤ gap C M s (linControl a b i) (sqControl a b i)
      (linControl c d j) (sqControl c d j) := by
    intro i j
    apply gap_nonneg_of_control _ _ _ _ _ _ _ _ (h i j)
    have hz : 0 ≤ (sqControl c d j : ℝ) := by
      have hc' : 0 ≤ (c:ℝ) := by exact_mod_cast hc
      have hd' : 0 ≤ (d:ℝ) := by exact_mod_cast hc.trans hcd.le
      fin_cases j <;> simp [sqControl] <;> positivity
    linarith only [hz]
  have h₁ (i : Fin 3) :
      0 ≤ gap C M s (linControl a b i) (sqControl a b i) u (u^2) := by
    let A := M-(C 0).re-(C 1).re*(linControl a b i)-(C 2).re*(sqControl a b i)
    let B : ℝ := 1-(sqControl a b i : ℝ)
    let K := (C 3).re*(s:ℝ)
    let J := (C 3).im*2
    have fold (x y : ℝ) : gap C M s (linControl a b i) (sqControl a b i) x y =
        (A-B*K)+(B*J)*x+(A+B*K)*y := by
      dsimp [gap,A,B,K,J]
      ring
    rw [fold]
    apply quad_nonneg _ _ _ _ _ _ (by exact_mod_cast hcd) hu₀ hu₁
    all_goals
      first
      | have H := h₀ i 0; rw [fold] at H
        simpa [linControl,sqControl] using H
      | have H := h₀ i 1; rw [fold] at H
        simpa [linControl,sqControl] using H
      | have H := h₀ i 2; rw [fold] at H
        simpa [linControl,sqControl] using H
  have h₂ : 0 ≤ gap C M s t (t^2) u (u^2) := by
    let A := 1+u^2
    let B := (C 3).re*(s:ℝ)*(1-u^2)-(C 3).im*2*u
    have fold (x y : ℝ) : gap C M s x y u (u^2) =
        ((M-(C 0).re)*A-B)+(-(C 1).re*A)*x+(B-(C 2).re*A)*y := by
      dsimp [gap,A,B]
      ring
    rw [fold]
    apply quad_nonneg _ _ _ _ _ _ (by exact_mod_cast hab) ha hb
    all_goals
      first
      | have H := h₁ 0; rw [fold] at H
        simpa [linControl,sqControl] using H
      | have H := h₁ 1; rw [fold] at H
        simpa [linControl,sqControl] using H
      | have H := h₁ 2; rw [fold] at H
        simpa [linControl,sqControl] using H
  have tu : 0 < (1+u^2 : ℝ) := by positivity
  have hlin : (1-t^2)*((C 3).re*(s:ℝ)*(1-u^2)-(C 3).im*2*u)/(1+u^2) ≤
      M-(C 0).re-(C 1).re*t-(C 2).re*t^2 :=
    (div_le_iff₀ tu).mpr (sub_nonneg.mp h₂)
  have he : (C 0+C 1*(t : ℂ)+C 2*(t : ℂ)^2+C 3*((1-t^2 : ℝ) : ℂ)*cayley (s : ℝ) u).re =
      (C 0).re+(C 1).re*t+(C 2).re*t^2 +
      (1-t^2)*((C 3).re*(s:ℝ)*(1-u^2)-(C 3).im*2*u)/(1+u^2) := by
    rw [← Complex.ofReal_pow]
    simp [cayley,pow_two,Complex.mul_re,Complex.mul_im]
    ring
  rw [he]
  linarith only [hlin]

end Tridisk.SymmetricLarge

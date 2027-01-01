import Tridisk.Certificates.SymmetricLargeInterpolation

/-! Phase reductions for the large-mean symmetric chart. Common input
rotations, output rotations and conjugation preserve the two hypotheses
of a rational witness. The two Cayley arcs cover the upper semicircle. -/

namespace Tridisk.SymmetricLarge

open scoped Matrix ComplexConjugate

private theorem exists_align_re (x : ℂ) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ (r*x).re = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨1, norm_one, by simp [hx]⟩
  · have h := norm_pos_iff.mpr hx
    let r : ℂ := conj x / (‖x‖ : ℂ)
    refine ⟨r, ?_, ?_⟩
    · simp [r, norm_div, abs_of_nonneg h.le, h.ne']
    · have he : r*x = (‖x‖ : ℂ) := by
        have hd : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
        dsimp [r]
        rw [div_mul_eq_mul_div]
        apply (div_eq_iff hd).2
        rw [mul_comm (conj x) x, Complex.mul_conj, ← Complex.sq_norm,
          Complex.ofReal_pow, pow_two]
      simp [he]

private theorem eval_rotate (g z w : ℂ) (i : Fin 4) :
    evaluation (g*z) w i = g^(if i = 0 then 0 else if i = 1 then 1 else 2) *
      evaluation z w i := by
  fin_cases i <;> simp [evaluation] <;> ring

private theorem eval_conj (z w : ℂ) (i : Fin 4) :
    evaluation (conj z) (conj w) i = conj (evaluation z w i) := by
  fin_cases i <;> simp [evaluation,Complex.conj_ofNat]

private theorem norm_coeff_rotate (C : Fin 4 → ℂ) (S : ℝ) (hC : coeffBound C S)
    (r g : ℂ) (hr : ‖r‖ = 1) (hg : ‖g‖ = 1) :
    coeffBound (fun i => r*C i*g^(if i = 0 then 0 else if i = 1 then 1 else 2)) S := by
  intro i
  simpa only [norm_mul, norm_pow, hr, hg, one_pow, one_mul, mul_one] using hC i

private theorem torus_rotate (C : Fin 4 → ℂ) (S : ℝ) (hC : torusBound C S)
    (r g : ℂ) (hr : ‖r‖ = 1) (hg : ‖g‖ = 1) :
    torusBound (fun i => r*C i*g^(if i = 0 then 0 else if i = 1 then 1 else 2)) S := by
  intro z w hz hw
  have h := hC (g*z) w (by rw [norm_mul,hg,hz,mul_one]) hw
  have he : (∑ i : Fin 4, (r*C i*g^(if i=0 then 0 else if i=1 then 1 else 2)) *
          evaluation z w i) =
      r * (∑ i : Fin 4, C i * evaluation (g*z) w i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_rotate]; ring
  rwa [he,norm_mul,hr,one_mul]

private theorem norm_coeff_conj (C : Fin 4 → ℂ) (S : ℝ) (hC : coeffBound C S) :
    coeffBound (fun i => conj (C i)) S := fun i => by simpa using hC i

private theorem torus_conj (C : Fin 4 → ℂ) (S : ℝ) (hC : torusBound C S) :
    torusBound (fun i => conj (C i)) S := by
  intro z w hz hw
  have H := hC (conj z) (conj w) (by simpa) (by simpa)
  have he : (∑ i : Fin 4, conj (C i) * evaluation z w i) =
      conj (∑ i : Fin 4, C i * evaluation (conj z) (conj w) i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_conj,map_mul,Complex.conj_conj]
  simpa only [he,Complex.norm_conj] using H

private theorem cayley_upper {z : ℂ} (hz : ‖z‖ = 1) (hy : 0 ≤ z.im) :
    ∃ s u : ℝ, (s=1 ∨ s = -1) ∧ 0 ≤ u ∧ u ≤ 1 ∧ z = cayley s u := by
  let x := |z.re|
  let y := z.im
  have hx : 0 ≤ x := abs_nonneg _
  have hxy : x^2+y^2 = 1 := by
    dsimp [x,y]
    rw [sq_abs]
    have h := Complex.sq_norm z
    rw [hz,one_pow,Complex.normSq_apply] at h
    nlinarith only [h]
  have hY : y ≤ 1 := by
    by_contra! h
    have hyy : 1 < y^2 := by
      nlinarith only [h,mul_pos (sub_pos.mpr h) (show 0 < y+1 by linarith)]
    linarith only [hxy, sq_nonneg x, hyy]
  let u : ℝ := y/(1+x)
  have hp : 0 < 1+x := by linarith
  have hu : 0 ≤ u := div_nonneg hy hp.le
  have hu' : u ≤ 1 := (div_le_one hp).2 (by linarith)
  have hd : 0 < 1+u^2 := by positivity
  have huprod : u*(1+x) = y := (div_mul_cancel₀ y hp.ne')
  have hden : (1+u^2)*(1+x) = 2 := by
    have hsq := congrArg (·^2) huprod
    change (u*(1+x))^2 = y^2 at hsq
    have hm : (1+x)*((1+u^2)*(1+x)-2)=0 := by nlinarith only [hsq,hxy]
    rcases mul_eq_zero.mp hm with h | h
    · exact (hp.ne' h).elim
    · linarith
  have hIm : 2*u/(1+u^2)=y := by
    apply (div_eq_iff hd.ne').2
    calc
      2*u = ((1+u^2)*(1+x))*u := by rw [hden]
      _ = (1+u^2)*y := by rw [mul_assoc,mul_comm (1+x) u,huprod]
      _ = _ := mul_comm _ _
  have hRe : (1-u^2)/(1+u^2)=x := by
    apply (div_eq_iff hd.ne').2
    nlinarith only [hden]
  by_cases h : 0 ≤ z.re
  · refine ⟨1,u,Or.inl rfl,hu,hu',?_⟩
    apply Complex.ext
    · simpa [cayley,x,abs_of_nonneg h] using hRe.symm
    · exact hIm.symm
  · have hx' : x = -z.re := abs_of_neg (lt_of_not_ge h)
    refine ⟨-1,u,Or.inr rfl,hu,hu',?_⟩
    apply Complex.ext
    · simp only [cayley,neg_one_mul,neg_div,hRe,hx',neg_neg]
    · exact hIm.symm

/-- A bound on both real Cayley arcs extends to the full modulus expression.
This changes neither the coefficient budgets nor the scalar torus bound. -/
theorem phase_reduction
    (C : Fin 4 → ℂ) (S B t : ℝ)
    (hc : coeffBound C S) (hT : torusBound C S)
    (hArc : ∀ D : Fin 4 → ℂ, coeffBound D S → torusBound D S →
      ∀ s u : ℝ, (s=1 ∨ s = -1) → 0 ≤ u → u ≤ 1 →
      (D 0 + D 1*(t : ℂ) + D 2*(t : ℂ)^2 +
        D 3*((1-t^2 : ℝ) : ℂ)*cayley s u).re ≤ B)
    (g : ℂ) (hg : ‖g‖=1) :
    ‖C 0 + C 1*(t : ℂ)*g + C 2*((t : ℂ)*g)^2‖ + ‖C 3‖*(1-t^2) ≤ B := by
  let A := C 0 + C 1*(t : ℂ)*g + C 2*((t : ℂ)*g)^2
  obtain ⟨r,hr,hA⟩ := exists_align_re A
  let D : Fin 4 → ℂ := fun i => r*C i*g^(if i=0 then 0 else if i=1 then 1 else 2)
  have hCD : coeffBound D S := norm_coeff_rotate C S hc r g hr hg
  have hTD : torusBound D S := torus_rotate C S hT r g hr hg
  have hD :
      D 0+D 1*(t : ℂ)+D 2*(t : ℂ)^2 = r*A := by
    simp [D,A]
    ring
  have hD₃ : ‖D 3‖ = ‖C 3‖ := by
    simp [D,norm_mul,norm_pow,hr,hg]
  obtain ⟨E,hE,hEre⟩ := exists_align_re (D 3)
  have hmain : (D 0+D 1*(t : ℂ)+D 2*(t : ℂ)^2+
      D 3*((1-t^2 : ℝ) : ℂ)*E).re ≤ B := by
    by_cases hsign : 0 ≤ E.im
    · obtain ⟨s,u,hs,h0,h1,rfl⟩ := cayley_upper hE hsign
      exact hArc D hCD hTD s u hs h0 h1
    · have he : ‖conj E‖=1 := by simpa
      have him : 0 ≤ (conj E).im := by simpa using (lt_of_not_ge hsign).le
      obtain ⟨s,u,hs,h0,h1,hz⟩ := cayley_upper he him
      have h := hArc (fun i => conj (D i)) (norm_coeff_conj D S hCD)
        (torus_conj D S hTD) s u hs h0 h1
      rw [← hz] at h
      change (conj (D 0) + conj (D 1)*(t : ℂ)+conj (D 2)*(t : ℂ)^2+
        conj (D 3)*((1-t^2 : ℝ) : ℂ)*conj E).re ≤ B at h
      have heq :
          conj (D 0 + D 1*(t : ℂ)+D 2*(t : ℂ)^2+
            D 3*((1-t^2 : ℝ) : ℂ)*E) =
          conj (D 0) + conj (D 1)*(t : ℂ)+conj (D 2)*(t : ℂ)^2+
            conj (D 3)*((1-t^2 : ℝ) : ℂ)*conj E := by
        simp only [map_add,map_mul,map_pow,Complex.conj_ofReal]
      rwa [← heq,Complex.conj_re] at h
  rw [hD,Complex.add_re,hA] at hmain
  have hscale : (D 3*((1-t^2 : ℝ) : ℂ)*E).re = (1-t^2)*‖D 3‖ := by
    rw [show D 3*((1-t^2 : ℝ) : ℂ)*E =
        ((1-t^2 : ℝ) : ℂ)*(E*D 3) by ring,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,hEre]
  rw [hscale,hD₃] at hmain
  exact (add_le_add_left (le_of_eq (mul_comm _ _)) _).trans hmain

end Tridisk.SymmetricLarge

import Tridisk.FiniteMoments.GridSamplingCosine

/-! # Ordinary polynomial numerators of real angular functions -/

namespace Tridisk.FiniteMoments.Grid

open Polynomial

theorem angleExp_ne_zero (t : ℝ) : angleExp t ≠ 0 := Complex.exp_ne_zero _

theorem angleExp_add (s t : ℝ) : angleExp (s+t) = angleExp s * angleExp t := by
  simp only [angleExp, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem angleExp_nat_mul (n : ℕ) (t : ℝ) :
    angleExp ((n : ℝ)*t) = angleExp t ^ n := by
  simp only [angleExp, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

theorem angleExp_int_mul (n : ℤ) (t : ℝ) :
    angleExp ((n : ℝ)*t) = angleExp t ^ n := by
  simp only [angleExp, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc, Complex.exp_int_mul]

theorem angleExp_neg (t : ℝ) : angleExp (-t) = (angleExp t)⁻¹ := by
  simp [angleExp, Complex.exp_neg]

theorem angleExp_norm (t : ℝ) : ‖angleExp t‖ = 1 := by
  simp [angleExp, Complex.norm_exp, Complex.mul_re]

theorem cos_angleExp (t : ℝ) : (Real.cos t : ℂ) = (angleExp t + (angleExp t)⁻¹)/2 := by
  rw [Complex.ofReal_cos, Complex.cos, ← angleExp_neg]
  simp [angleExp, add_comm]

/-- An ordinary polynomial numerator after multiplying a real angular
function by the degree-\(n\) phase factor. -/
def HasLaurentNumerator (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℂ, p.natDegree ≤ 2*n ∧
    ∀ t, p.eval (angleExp t) = angleExp t ^ n * (f t : ℂ)

theorem cosine_hasLaurentNumerator (n : ℕ) (δ amp : ℝ) :
    HasLaurentNumerator n (fun t => amp * Real.cos ((n : ℝ)*(t+δ))) := by
  let a := angleExp δ ^ n
  refine ⟨C ((amp : ℂ)/2*a) * X^(2*n) + C ((amp : ℂ)/2*a⁻¹), ?_, ?_⟩
  · apply natDegree_add_le_of_degree_le
    · apply (natDegree_mul_le ..).trans
      simp only [natDegree_C, natDegree_X_pow, zero_add, le_rfl]
    · simp only [natDegree_C, Nat.zero_le]
  · intro t
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, Complex.ofReal_mul, cos_angleExp,
      angleExp_nat_mul, angleExp_add, mul_pow]
    rw [← mul_comm n 2, pow_mul]
    let z := angleExp t ^ n
    change (amp : ℂ)/2*a*z^2 + (amp : ℂ)/2*a⁻¹ =
      z * ((amp : ℂ) * ((z*a + (z*a)⁻¹)/2))
    have hz : z ≠ 0 := pow_ne_zero n (angleExp_ne_zero t)
    have ha : a ≠ 0 := pow_ne_zero n (angleExp_ne_zero δ)
    field_simp [hz, ha]
    <;> ring

theorem HasLaurentNumerator.sub {n : ℕ} {f g : ℝ → ℝ}
    (hf : HasLaurentNumerator n f) (hg : HasLaurentNumerator n g) :
    HasLaurentNumerator n (fun t => f t - g t) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  refine ⟨p-q, (natDegree_sub_le p q).trans (max_le hp hq), ?_⟩
  intro t
  rw [eval_sub, hf, hg, Complex.ofReal_sub, mul_sub]

theorem cosine_lower_of_LaurentNumerator (n : ℕ) (hn : 0 < n) (f : ℝ → ℝ)
    (h : HasLaurentNumerator n f) (hcont : Continuous f)
    (hf : ∀ t, |f t| ≤ 1) (h0 : f 0 = 1)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ Real.pi/(n : ℝ)) :
    Real.cos ((n : ℝ)*t) ≤ f t := by
  refine cosine_lower_of_signBound n hn f hf h0 ?_ t ht₀ ht₁
  intro δ amp a d s hmono hlen hsign
  by_cases hd : d = 0
  · simp [hd]
  let g (x : ℝ) := f x - amp * Real.cos ((n : ℝ)*(x+δ))
  obtain ⟨p, hdeg, hp⟩ := h.sub (cosine_hasLaurentNumerator n δ amp)
  have hp₀ : p ≠ 0 := by
    intro hzero
    let i : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have he := hp (s i.castSucc)
    rw [hzero, eval_zero] at he
    have hh : (g (s i.castSucc) : ℂ) = 0 :=
      (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (angleExp_ne_zero _))
    have hh' : g (s i.castSucc) = 0 := by exact_mod_cast hh
    have hbad := hsign i
    change g (s i.castSucc) * g (s i.succ) < 0 at hbad
    simp [hh'] at hbad
  have hg : Continuous g := hcont.sub (by fun_prop)
  have hout := angular_signChanges_le d p hp₀ g hg (fun x hx => by rw [hp]; simp [g, hx])
    a s hmono hlen hsign
  exact hout.trans hdeg

end Tridisk.FiniteMoments.Grid

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-! The two pure configurations in a trace-one two-dimensional mass section. -/

namespace Tridisk

open ComplexConjugate BigOperators

private def massDirection (v w : Fin 3 → ℂ) (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (Complex.normSq (v j) - Complex.normSq (w j)) * x 0 +
    2 * ((v j * conj (w j)).re * x 1 - (v j * conj (w j)).im * x 2)

private theorem exists_massDirection (v w : Fin 3 → ℂ)
    (hv : ∑ j, Complex.normSq (v j) = 1)
    (hw : ∑ j, Complex.normSq (w j) = 1)
    (hwv : ∑ j, v j * conj (w j) = 0) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ ∀ j, massDirection v w j x = 0 := by
  let A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x j => massDirection v w (Fin.castSucc j) x
      map_add' := by
        intro x y
        funext j
        simp only [massDirection, Pi.add_apply]
        ring
      map_smul' := by
        intro a x
        funext j
        simp only [massDirection, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hA : ¬ Function.Injective A := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp [Module.finrank_pi_fintype] at h
  have hn : ∃ x, A x = 0 ∧ x ≠ 0 := by
    by_contra! h
    apply hA
    intro u t he
    have hsub : A (u - t) = 0 := by rw [map_sub, he, sub_self]
    exact sub_eq_zero.mp (h (u - t) hsub)
  obtain ⟨x, hxA, hx0⟩ := hn
  have hx1 : massDirection v w 0 x = 0 := congrFun hxA 0
  have hx2 : massDirection v w 1 x = 0 := congrFun hxA 1
  have hre := congrArg Complex.re hwv
  have him := congrArg Complex.im hwv
  simp only [Fin.sum_univ_three, Complex.add_re, Complex.add_im, Complex.zero_re,
    Complex.zero_im] at hv hw hre him
  have hsum : massDirection v w 0 x + massDirection v w 1 x +
      massDirection v w 2 x = 0 := by
    unfold massDirection
    linear_combination (hv - hw) * x 0 + (2 * x 1) * hre - (2 * x 2) * him
  refine ⟨x, hx0, ?_⟩
  intro j
  fin_cases j
  · exact hx1
  · exact hx2
  · change massDirection v w 2 x = 0
    linarith

private theorem normSq_mass (v w u y : ℂ) :
    Complex.normSq (v*u+w*y) = Complex.normSq v * Complex.normSq u +
      Complex.normSq w * Complex.normSq y + 2 * (v * conj w * (u * conj y)).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem exists_factor_pair (x : ℝ) (q : ℂ)
    (h : x*(1-x) = Complex.normSq q) :
    ∃ u y : ℂ, Complex.normSq u = x ∧ Complex.normSq y = 1-x ∧ u * conj y = q := by
  have hx : 0 ≤ x := by
    by_contra! hn
    have hp : 0 < 1-x := by linarith
    exact (not_lt_of_ge (h ▸ Complex.normSq_nonneg q)) (mul_neg_of_neg_of_pos hn hp)
  by_cases hz : x = 0
  · subst x
    have hq : q = 0 := by
      apply Complex.normSq_eq_zero.mp
      simpa using h.symm
    use 0, 1
    simp [hq]
  · have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
    let s := Real.sqrt x
    have hs : 0 < s := Real.sqrt_pos.2 hx'
    have hn : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
    have hsq : Complex.normSq (s : ℂ) = x := by
      rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt hx]
    refine ⟨s, conj q / (s : ℂ), hsq, ?_, ?_⟩
    · rw [Complex.normSq_div, Complex.normSq_conj, hsq, ← h, mul_div_cancel_left₀ _ (ne_of_gt hx')]
    · rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      field_simp [hn]

private theorem two_mass_roots {r p : ℝ} {q : ℂ} (hr : 0 < r) (hr1 : r < 1)
    (hL : 0 < p^2+Complex.normSq q) :
    ∃ t₁ t₂ : ℝ, t₁ < 0 ∧ 0 < t₂ ∧
      (∀ t ∈ ({t₁,t₂} : Set ℝ),
        (r+t*p)*(1-(r+t*p)) = Complex.normSq ((t : ℂ)*q)) := by
  let L := p^2 + Complex.normSq q
  let b := (1-2*r)*p
  let m := r*(1-r)
  let k := Real.sqrt (b^2+4*L*m)
  have hL' : 0 < L := hL
  have hm : 0 < m := mul_pos hr (by linarith)
  have hdelta : 0 ≤ b^2+4*L*m := by nlinarith
  have hs : k^2 = b^2+4*L*m := Real.sq_sqrt hdelta
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hl : -k < b := by
    by_contra! hn
    have h1 : 0 ≤ -k-b := by linarith
    have h2 : 0 ≤ k-b := by linarith
    nlinarith [mul_nonneg h1 h2]
  have hu : b < k := by
    by_contra! hn
    have h1 : 0 ≤ b-k := by linarith
    have h2 : 0 ≤ b+k := by linarith
    nlinarith [mul_nonneg h1 h2]
  let tm := (b-k)/(2*L)
  let tp := (b+k)/(2*L)
  have htm : tm < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have htp : 0 < tp := div_pos (by linarith) (by positivity)
  refine ⟨tm,tp,htm,htp,?_⟩
  have Lne : L ≠ 0 := ne_of_gt hL'
  have hm1 : L*tm^2 = b*tm+m := by
    dsimp [tm]
    field_simp [Lne]
    nlinarith
  have hm2 : L*tp^2 = b*tp+m := by
    dsimp [tp]
    field_simp [Lne]
    nlinarith
  intro t ht
  have hpoly : L*t^2 = b*t+m := by
    rcases Set.mem_insert_iff.mp ht with h | h
    · rw [h]
      exact hm1
    · rw [Set.mem_singleton_iff.mp h]
      exact hm2
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  dsimp only [L,b,m] at hpoly
  nlinarith

/-- The two pure configurations preserving the masses of a diagonal density. -/
theorem exists_two_pure_masses (v w : Fin 3 → ℂ) (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hv : ∑ j, Complex.normSq (v j) = 1)
    (hw : ∑ j, Complex.normSq (w j) = 1)
    (hwv : ∑ j, v j * conj (w j) = 0) :
    ∃ u₁ y₁ u₂ y₂ : ℂ,
      Complex.normSq u₁ + Complex.normSq y₁ = 1 ∧
      Complex.normSq u₂ + Complex.normSq y₂ = 1 ∧
      (∀ j, Complex.normSq (v j*u₁+w j*y₁) =
        r*Complex.normSq (v j)+(1-r)*Complex.normSq (w j)) ∧
      (∀ j, Complex.normSq (v j*u₂+w j*y₂) =
        r*Complex.normSq (v j)+(1-r)*Complex.normSq (w j)) ∧
      (u₁ * conj y₁).im * (u₂ * conj y₂).im ≤ 0 := by
  obtain ⟨x,hx,hzero⟩ := exists_massDirection v w hv hw hwv
  let p := x 0
  let q : ℂ := ⟨x 1, x 2⟩
  have hL : 0 < p^2+Complex.normSq q := by
    by_contra! h
    apply hx
    change x 0 ^2 + Complex.normSq q ≤ 0 at h
    rw [Complex.normSq_apply] at h
    change x 0 ^2 + (x 1 * x 1 + x 2 * x 2) ≤ 0 at h
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    funext j
    fin_cases j <;> assumption
  obtain ⟨t₁,t₂,ht₁,ht₂,ht⟩ := two_mass_roots hr hr1 hL
  obtain ⟨u₁,y₁,hu₁,hy₁,hq₁⟩ := exists_factor_pair _ _ (ht t₁ (by simp))
  obtain ⟨u₂,y₂,hu₂,hy₂,hq₂⟩ := exists_factor_pair _ _ (ht t₂ (by simp))
  have hmass (u y : ℂ) (t : ℝ) (hu : Complex.normSq u = r+t*p)
      (hy : Complex.normSq y = 1-(r+t*p)) (hq : u * conj y = (t : ℂ)*q) (j : Fin 3) :
      Complex.normSq (v j*u+w j*y) = r*Complex.normSq (v j)+(1-r)*Complex.normSq (w j) := by
    rw [normSq_mass, hu, hy, hq]
    have hh := hzero j
    unfold massDirection at hh
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at hh ⊢
    dsimp [p,q]
    linear_combination t * hh
  refine ⟨u₁,y₁,u₂,y₂,?_,?_,hmass _ _ _ hu₁ hy₁ hq₁,hmass _ _ _ hu₂ hy₂ hq₂,?_⟩
  · rw [hu₁,hy₁]
    ring
  · rw [hu₂,hy₂]
    ring
  · rw [hq₁,hq₂]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have he : (t₁*q.im)*(t₂*q.im) = (t₁*t₂)*q.im^2 := by ring
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht₁.le ht₂.le) (sq_nonneg _)

end Tridisk

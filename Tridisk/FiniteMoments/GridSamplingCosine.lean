import Tridisk.FiniteMoments.GridSamplingRootCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-! # Cosine comparison from a trigonometric root count -/

namespace Tridisk.FiniteMoments.Grid

open Set Filter
open scoped Topology

/-- A real function bounded by one and equal to one at the origin follows the
cosine lower envelope if subtracting a cosine of frequency n cannot create
more than 2n alternating sign changes in a full period. -/
theorem cosine_lower_of_signBound (n : ℕ) (hn : 0 < n) (f : ℝ → ℝ)
    (hf : ∀ t, |f t| ≤ 1) (h0 : f 0 = 1)
    (hcount : ∀ (δ amp a : ℝ) (d : ℕ) (s : Fin (d+1) → ℝ), StrictMono s →
      (∀ j, s j ∈ Icc a (a + 2*Real.pi)) →
      (∀ i : Fin d, (f (s i.castSucc) - amp * Real.cos ((n : ℝ)*(s i.castSucc + δ))) *
        (f (s i.succ) - amp * Real.cos ((n : ℝ)*(s i.succ + δ))) < 0) → d ≤ 2*n)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ Real.pi/(n : ℝ)) :
    Real.cos ((n : ℝ)*t) ≤ f t := by
  by_contra! hv
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have ht : 0 < t := by
    by_contra! hh
    have : t = 0 := le_antisymm hh ht₀
    simp [this, h0] at hv
  have hti : t < Real.pi/(n : ℝ) := by
    refine ht₁.lt_of_ne fun he => ?_
    have harg : (n : ℝ) * (Real.pi/(n : ℝ)) = Real.pi := by field_simp [hnR.ne']
    rw [he, harg, Real.cos_pi] at hv
    exact not_lt_of_ge (abs_le.mp (hf (Real.pi / (n : ℝ)))).1 hv
  let scale (δ : ℝ) := 1 + (1 - Real.cos ((n : ℝ)*δ))/2
  have hcontinuous : Continuous (fun δ : ℝ => scale δ * Real.cos ((n : ℝ)*(t+δ))) := by
    dsimp [scale]
    fun_prop
  have hnear : {δ : ℝ | f t < scale δ * Real.cos ((n : ℝ)*(t+δ))} ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt continuous_const hcontinuous).mem_nhds (by simpa [scale] using hv)
  have hnear' := eventually_nhdsWithin_of_eventually_nhds hnear (s := Ioi (0:ℝ))
  have hb : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), δ < Real.pi/(n : ℝ)-t :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr hti))
  have hb' : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδb, hδt⟩ := (hb'.and (hb.and hnear')).exists
  let amp := scale δ
  have hδπ : (n : ℝ)*δ < Real.pi := by
    have h := (lt_div_iff₀ hnR).mp (show δ < Real.pi/(n : ℝ) by linarith)
    simpa [mul_comm] using h
  have hc : Real.cos ((n : ℝ)*δ) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, hπ.le⟩ ⟨by positivity, hδπ.le⟩ (by positivity)
  have hamp : 1 < amp := by dsimp [amp, scale]; linarith
  have hampc : amp * Real.cos ((n : ℝ)*δ) < 1 := by
    dsimp [amp, scale]
    nlinarith [sq_nonneg (1 - Real.cos ((n : ℝ)*δ))]
  let g (x : ℝ) := f x - amp * Real.cos ((n : ℝ)*(x+δ))
  let s (j : ℕ) : ℝ :=
    if j = 0 then -δ else if j = 1 then 0 else if j = 2 then t
    else ((j-2 : ℕ) : ℝ)*(Real.pi/(n : ℝ))-δ
  have hs0 : s 0 = -δ := by simp [s]
  have hs1 : s 1 = 0 := by simp [s]
  have hs2 : s 2 = t := by simp [s]
  have hs3 : s 3 = Real.pi/(n : ℝ)-δ := by simp [s]
  have hslarge (j : ℕ) (hj : 3 ≤ j) :
      s j = ((j-2 : ℕ) : ℝ)*(Real.pi/(n : ℝ))-δ := by
    simp [s, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
  have hs : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro j
    rcases j with _ | _ | _ | j
    · simpa [hs0, hs1] using hδ
    · simpa [hs1, hs2] using ht
    · simpa [hs2, hs3] using (show t < Real.pi/(n : ℝ)-δ by linarith)
    · rw [hslarge _ (by omega), hslarge _ (by omega)]
      exact sub_lt_sub_right (mul_lt_mul_of_pos_right (by exact_mod_cast
        (show j.succ.succ.succ-2 < j.succ.succ.succ.succ-2 by omega))
        (div_pos hπ hnR)) δ
  have hlast : s (2*n+2) = -δ + 2*Real.pi := by
    rw [hslarge _ (by omega), Nat.add_sub_cancel, Nat.cast_mul]
    push_cast
    field_simp [hnR.ne']
    <;> ring
  have hsign (j : ℕ) : (-1 : ℝ)^j * g (s j) < 0 := by
    rcases j with _ | _ | _ | j
    · have h := (abs_le.mp (hf (-δ))).2
      simp [g, hs0]
      linarith
    · simp [g, hs1, h0]
      linarith
    · norm_num [g, hs2]
      dsimp [amp]
      exact hδt
    · let k := j.succ.succ.succ
      change (-1 : ℝ)^k * g (s k) < 0
      have hsid : (n : ℝ)*(s k + δ) = ((k-2 : ℕ) : ℝ) * Real.pi := by
        rw [hslarge _ (by dsimp [k]; omega), sub_add_cancel]
        field_simp [hnR.ne']
      have hcos : Real.cos ((n : ℝ)*(s k + δ)) = (-1 : ℝ)^k := by
        rw [hsid, ← sub_zero (((k-2 : ℕ) : ℝ) * Real.pi), Real.cos_nat_mul_pi_sub,
          Real.cos_zero, mul_one]
        have hidx : k = (k-2)+2 := by dsimp [k]; omega
        conv_rhs => rw [hidx, pow_add]
        norm_num
      have hpow : ((-1 : ℝ)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hprod : (-1 : ℝ)^k * f (s k) ≤ 1 := by
        refine le_trans (le_abs_self _) ?_
        simpa [abs_mul, abs_pow] using hf (s k)
      change (-1 : ℝ)^k * (f (s k) - amp * Real.cos ((n : ℝ)*(s k + δ))) < 0
      rw [hcos]
      calc
        _ = (-1 : ℝ)^k * f (s k) - amp * ((-1 : ℝ)^k)^2 := by ring
        _ < 0 := by rw [hpow, mul_one]; linarith
  have hadj (j : ℕ) : g (s j) * g (s (j+1)) < 0 := by
    have h := mul_pos_of_neg_of_neg (hsign j) (hsign (j+1))
    have hpow : ((-1 : ℝ)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pow_succ] at h
    have he : ((-1 : ℝ)^j * g (s j)) * (((-1 : ℝ)^j * (-1)) * g (s (j+1))) =
        -(g (s j) * g (s (j+1))) := by
      calc
        _ = -(((-1 : ℝ)^j)^2 * (g (s j) * g (s (j+1)))) := by ring
        _ = _ := by rw [hpow, one_mul]
    rw [he] at h
    linarith
  have h := hcount δ amp (-δ) (2*n+2) (fun i => s i.val)
    (fun i j hij => hs hij)
    (fun i => ⟨hs0 ▸ hs.monotone (Nat.zero_le _), hlast ▸ hs.monotone (by have := i.isLt; omega)⟩)
    (fun i => hadj i.val)
  omega

end Tridisk.FiniteMoments.Grid

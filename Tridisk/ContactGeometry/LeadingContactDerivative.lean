import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first possibly nonzero derivative at a local maximum has the
appropriate sign on the positive side. This is used at orders two,
three, and four along the contact paths. -/

namespace Tridisk.ContactGeometry

open Filter Set
open scoped Topology

theorem topDerivative_nonpos_at_maximum (g : ℕ → ℝ → ℝ) (n : ℕ)
    (hn : 0 < n) (hd : ∀ m t, HasDerivAt (g m) (g (m+1) t) t)
    (hmax : ∀ t, g 0 t ≤ g 0 0) (hzero : ∀ m, 0 < m → m < n → g m 0 = 0) :
    g n 0 ≤ 0 := by
  have hit (m : ℕ) : iteratedDeriv m (g 0) = g m := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [iteratedDeriv_succ,hm]
      funext t
      exact (hd m t).deriv
  have hc : ContDiffOn ℝ (↑n) (g 0) univ := by
    rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv uniqueDiffOn_univ]
    simp only [iteratedDerivWithin_univ,hit]
    exact ⟨fun m _ t _ => (hd m t).continuousAt.continuousWithinAt,
      fun m _ t _ => (hd m t).differentiableAt.differentiableWithinAt⟩
  have hTaylor (t : ℝ) : taylorWithinEval (g 0) n univ 0 t =
      g 0 0 + (g n 0 / (n.factorial : ℝ))*t^n := by
    rw [taylor_within_apply, Finset.sum_range_succ]
    simp only [iteratedDerivWithin_univ,hit,sub_zero,smul_eq_mul]
    have hs : (∑ m ∈ Finset.range n, ((m.factorial : ℝ)⁻¹*t^m)*g m 0) = g 0 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m hm hne
        have hm0 := hzero m (Nat.pos_of_ne_zero hne) (Finset.mem_range.mp hm)
        simp [hm0]
      · intro hn0
        exact False.elim (hn0 (Finset.mem_range.mpr hn))
    rw [hs]
    ring
  have hT := Real.taylor_tendsto (n := n) (s := univ) (x₀ := 0)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ _) hc
  simp only [nhdsWithin_univ,hTaylor,sub_zero] at hT
  have hT' : Tendsto (fun t : ℝ =>
      (g 0 t - (g 0 0 + (g n 0 / (n.factorial : ℝ))*t^n))/t^n)
      (𝓝[>] (0:ℝ)) (𝓝 0) := hT.mono_left nhdsWithin_le_nhds
  have hConst : Tendsto (fun _ : ℝ => g n 0 / (n.factorial : ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 (g n 0 / (n.factorial : ℝ))) := tendsto_const_nhds
  have hL := hT'.add hConst
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlimit : Tendsto (fun t : ℝ => (g 0 t-g 0 0)/t^n) (𝓝[>] (0:ℝ))
      (𝓝 (g n 0 / (n.factorial : ℝ))) := by
    rw [zero_add] at hL
    apply hL.congr'
    filter_upwards [hright] with t ht
    have hFact : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [pow_ne_zero _ ht.ne',hFact]
    ring
  have hh := le_of_tendsto hlimit (hright.mono fun t ht =>
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax t)) (pow_nonneg ht.le _))
  have hh' := (div_le_iff₀ (show (0:ℝ) < n.factorial by positivity)).mp hh
  simpa using hh'

end Tridisk.ContactGeometry


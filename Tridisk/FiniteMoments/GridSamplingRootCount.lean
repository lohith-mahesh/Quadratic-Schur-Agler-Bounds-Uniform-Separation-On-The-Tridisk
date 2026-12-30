import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Fin.Basic

/-! # Counting sign changes on an angular arc -/

namespace Tridisk.FiniteMoments.Grid

open Set Polynomial

noncomputable def angleExp (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem angleExp_injOn (a : ℝ) : InjOn angleExp (Ioo a (a + 2*Real.pi)) := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hxy
  have hreal := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.add_im] at hreal
  have hlim : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := by
    have hp := Real.pi_pos
    constructor <;> by_contra h <;> push_neg at h
    · have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*Real.pi by positivity)
      linarith [hx.1, hy.2]
    · have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*Real.pi by positivity)
      linarith [hy.1, hx.2]
  have hk₀ : k = 0 := by
    have hk₁ : (-1 : ℤ) < k := by exact_mod_cast hlim.1
    have hk₂ : k < 1 := by exact_mod_cast hlim.2
    omega
  simp [hk₀] at hreal
  exact hreal

private theorem open_zero_between {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a < b) (h : f a * f b < 0) :
    ∃ x ∈ Ioo a b, f x = 0 := by
  have hne : f a ≠ 0 ∧ f b ≠ 0 := by
    constructor <;> intro hz <;> simp [hz] at h
  have hcc : ∃ x ∈ Icc a b, f x = 0 := by
    rcases mul_neg_iff.mp h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact intermediate_value_Icc' hab.le hf.continuousOn ⟨h₁.le, h₀.le⟩
    · exact intermediate_value_Icc hab.le hf.continuousOn ⟨h₀.le, h₁.le⟩
  obtain ⟨x, hx, hr⟩ := hcc
  exact ⟨x, ⟨hx.1.lt_of_ne (by intro h; exact hne.1 (h ▸ hr)),
    hx.2.lt_of_ne (by intro h; exact hne.2 (h ▸ hr))⟩, hr⟩

/-- The strict sign changes of a nonzero trigonometric polynomial on one
period cannot outnumber the degree of its ordinary polynomial numerator. -/
theorem angular_signChanges_le (d : ℕ) (p : Polynomial ℂ) (hp : p ≠ 0)
    (f : ℝ → ℝ) (hf : Continuous f) (hzero : ∀ x, f x = 0 → p.eval (angleExp x) = 0)
    (a : ℝ) (s : Fin (d+1) → ℝ) (hs : StrictMono s)
    (hlen : ∀ j, s j ∈ Icc a (a + 2*Real.pi))
    (signs : ∀ i : Fin d, f (s i.castSucc) * f (s i.succ) < 0) :
    d ≤ p.natDegree := by
  classical
  have hz (i : Fin d) : ∃ x ∈ Ioo (s i.castSucc) (s i.succ), f x = 0 :=
    open_zero_between hf (hs (Fin.castSucc_lt_succ i)) (signs i)
  choose x hx hfx using hz
  have hx' (i : Fin d) : x i ∈ Ioo a (a + 2*Real.pi) :=
    ⟨(hlen i.castSucc).1.trans_lt (hx i).1, (hx i).2.trans_le (hlen i.succ).2⟩
  have hmono : StrictMono x := by
    intro i j hij
    have hsij : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt hij
    exact (hx i).2.trans_le (hs.monotone hsij) |>.trans (hx j).1
  have hcard : d ≤ p.roots.toFinset.card := by
    have hh := Finset.card_le_card_of_injOn (fun i : Fin d => angleExp (x i))
      (s := Finset.univ) (t := p.roots.toFinset)
      (fun i _ => Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hzero (x i) (hfx i))))
      (fun i _ j _ hij => hmono.injective (angleExp_injOn a (hx' i) (hx' j) hij))
    simpa using hh
  exact hcard.trans ((Multiset.toFinset_card_le _).trans (card_roots' p))

end Tridisk.FiniteMoments.Grid

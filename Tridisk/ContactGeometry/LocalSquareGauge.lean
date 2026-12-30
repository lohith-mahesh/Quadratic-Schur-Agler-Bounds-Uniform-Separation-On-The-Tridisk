import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! A positive real square coefficient can be made real by a phase close
to one. The estimate avoids a global choice of square-root branch. -/

namespace Tridisk.ContactGeometry

theorem exists_squareGauge_near_one (c : ℂ) (hc : c ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u^2*c = (‖c‖ : ℂ) ∧
      ‖u-1‖ ≤ 2*‖c-(s : ℂ)‖/‖c‖ := by
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((‖c‖ : ℂ)/c) (n := 2) (by decide)
  let u := if 0 ≤ z.re then z else -z
  have huR : 0 ≤ u.re := by
    unfold u
    split <;> simp_all <;> linarith
  have hu2 : u^2 = (‖c‖ : ℂ)/c := by
    unfold u
    split <;> simp [hz]
  have hu : ‖u‖ = 1 := by
    have hh := congrArg norm hu2
    rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc'.le,div_self hc'.ne'] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hh)
  refine ⟨u,hu,by rw [hu2,div_mul_cancel₀ _ hc],?_⟩
  have hplus : 1 ≤ ‖u+1‖ :=
    (show (1 : ℝ) ≤ (u+1).re by simp; linarith).trans (Complex.re_le_norm _)
  have hclose : ‖u-1‖ ≤ ‖u^2-1‖ := by
    calc
      _ ≤ ‖u-1‖*‖u+1‖ := by simpa using mul_le_mul_of_nonneg_left hplus (norm_nonneg (u-1))
      _ = _ := by rw [← norm_mul]; congr 1; ring
  have hdiff : ‖(‖c‖ : ℂ)-c‖ ≤ 2*‖c-(s : ℂ)‖ := by
    have h := norm_add_le ((‖c‖-s : ℝ) : ℂ) ((s : ℂ)-c)
    rw [Complex.ofReal_sub, sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, norm_sub_rev (s : ℂ) c] at h
    have h' := abs_norm_sub_norm_le c (s : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at h'
    linarith only [h,h']
  refine hclose.trans ?_
  rw [hu2,show (‖c‖ : ℂ)/c-1 = ((‖c‖ : ℂ)-c)/c by field_simp [hc],norm_div]
  exact div_le_div_of_nonneg_right hdiff hc'.le

end Tridisk.ContactGeometry

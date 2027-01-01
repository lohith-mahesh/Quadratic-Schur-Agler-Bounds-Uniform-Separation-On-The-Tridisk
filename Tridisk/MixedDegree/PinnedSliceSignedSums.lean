import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-! Three antipodal pairs suffice to support a three-generator planar
zonotope. A real dependence rules out one antipodal pair of sign choices. -/

namespace Tridisk.MixedDegree

open scoped BigOperators

private theorem abs_flip_of_nonpos_nonneg (x y z : ℝ) (hx : x ≤ 0)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : |x+y+z-2*x| = |x|+|y|+|z| := by
  rw [abs_of_nonneg (by linarith), abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonneg hz]
  ring

private theorem abs_flip_of_nonneg_nonpos (x y z : ℝ) (hx : 0 ≤ x)
    (hy : y ≤ 0) (hz : z ≤ 0) : |x+y+z-2*x| = |x|+|y|+|z| := by
  rw [abs_of_nonpos (by linarith), abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hz]
  ring

private theorem sum_abs_three_eq_abs_one_flip (x : Fin 3 → ℝ)
    (hp : ¬ ∀ i, 0 < x i) (hn : ¬ ∀ i, x i < 0) :
    ∃ i, |(∑ j, x j) - 2*x i| = ∑ j, |x j| := by
  have hf (p : Fin 3 → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i, p i := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  simp only [Fin.sum_univ_three]
  rcases lt_trichotomy (x 0) 0 with h0|h0|h0 <;>
    rcases lt_trichotomy (x 1) 0 with h1|h1|h1 <;>
    rcases lt_trichotomy (x 2) 0 with h2|h2|h2
  all_goals
    first
    | apply (hp ?_).elim; exact hf _ h0 h1 h2
    | apply (hn ?_).elim; exact hf _ h0 h1 h2
    | refine ⟨0, ?_⟩; apply abs_flip_of_nonpos_nonneg <;> linarith
    | refine ⟨0, ?_⟩; apply abs_flip_of_nonneg_nonpos <;> linarith
    | refine ⟨1, ?_⟩
      rw [add_comm (x 0) (x 1), add_comm |x 0| |x 1|]
      first
      | apply abs_flip_of_nonpos_nonneg <;> linarith
      | apply abs_flip_of_nonneg_nonpos <;> linarith
    | refine ⟨2, ?_⟩
      rw [add_comm (x 0+x 1) (x 2), ← add_assoc, add_comm (|x 0|+|x 1|) |x 2|, ← add_assoc]
      first
      | apply abs_flip_of_nonpos_nonneg <;> linarith
      | apply abs_flip_of_nonneg_nonpos <;> linarith

/-- For three complex generators there are three fixed signed sums such
that every real direction attains its maximal absolute projection on
one of those sums. -/
theorem exists_three_signedSums_of_complex_generators (v : Fin 3 → ℂ) :
    ∃ P : Fin 3 → ℂ,
      (∀ i, ∃ s : Fin 3 → ℝ, (∀ j, s j = 1 ∨ s j = -1) ∧ P i = ∑ j, s j • v j) ∧
      ∀ l : ℂ →ₗ[ℝ] ℝ, ∃ i, |l (P i)| = ∑ j, |l (v j)| := by
  classical
  have hlin : ¬ LinearIndependent ℝ v := by
    intro h
    have hc := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Complex.finrank_real_complex] at hc
    omega
  rw [linearIndependent_iff'] at hlin
  push_neg at hlin
  obtain ⟨S,c,hc,j,hj,hcj⟩ := hlin
  let f (i : Fin 3) := if i ∈ S then c i else 0
  have hf : ∑ i, f i • v i = 0 := by
    simp_rw [f, ite_smul, zero_smul, Finset.sum_ite_mem]
    simpa using hc
  have hfn : f j ≠ 0 := by simpa [f,hj] using hcj
  let s (i : Fin 3) : ℝ := if f i < 0 then -1 else 1
  let w (i : Fin 3) : ℂ := s i • v i
  let P (i : Fin 3) := (∑ k, w k) - (2 : ℝ) • w i
  have hs (i : Fin 3) : s i=1 ∨ s i= -1 := by
    by_cases hi : f i < 0 <;> simp [s,hi]
  have hsw (i : Fin 3) : |f i| • w i = f i • v i := by
    dsimp [w,s]
    by_cases hi : f i < 0
    · simp [hi, abs_of_neg hi]
    · simp [hi, abs_of_nonneg (le_of_not_gt hi)]
  refine ⟨P,?_,?_⟩
  · intro i
    refine ⟨fun k => if k=i then -s k else s k, fun k => ?_, ?_⟩
    · by_cases hi : k=i
      · subst k
        rcases hs i with hh|hh <;> simp [hh]
      · rcases hs k with hh|hh <;> simp [hi,hh]
    · calc
        P i = ∑ k, (s k • v k - (if k=i then (2 : ℝ) • w k else 0)) := by
          rw [Finset.sum_sub_distrib,Finset.sum_ite_eq']
          simp [P,w]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hi : k=i
          · subst k
            simp [w, two_smul]
          · simp [hi]
  · intro l
    let x (i : Fin 3) := l (w i)
    have hweighted : ∑ i, |f i| * x i = 0 := by
      have hf' : ∑ i, |f i| • w i = 0 := by simpa only [hsw] using hf
      have hfl := congrArg l hf'
      simpa only [map_sum,map_zero,map_smul,smul_eq_mul,x] using hfl
    have hnot (y : Fin 3 → ℝ) (hy : ∑ i, |f i| * y i = 0) : ¬ ∀ i, 0 < y i := by
      intro hpos
      have hl : |f j| * y j ≤ ∑ i, |f i| * y i :=
        Finset.single_le_sum (fun i _ => mul_nonneg (abs_nonneg _) (hpos i).le) (Finset.mem_univ j)
      exact (not_lt_of_ge (hy ▸ hl)) (mul_pos (abs_pos.mpr hfn) (hpos j))
    have hpos := hnot x hweighted
    have hneg : ¬ ∀ i, x i < 0 := by
      intro hh
      apply hnot (fun i => -x i) _ (fun i => neg_pos.mpr (hh i))
      simp only [mul_neg, Finset.sum_neg_distrib, hweighted, neg_zero]
    obtain ⟨i,hi⟩ := sum_abs_three_eq_abs_one_flip x hpos hneg
    refine ⟨i,?_⟩
    have hnorm (j : Fin 3) : |l (w j)| = |l (v j)| := by
      dsimp [w]
      rcases hs j with hh|hh <;> simp [hh]
    simpa only [P,map_sub,map_sum,map_smul,smul_eq_mul,x,hnorm] using hi

end Tridisk.MixedDegree

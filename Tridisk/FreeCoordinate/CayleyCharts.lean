import Mathlib.Data.Complex.Norm
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

/-! Four rational charts of the complex unit circle, and their cleared
polynomial numerators. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped BigOperators ComplexConjugate

def turn (k : Fin 4) : GaussianInt := ![1, ⟨0, 1⟩, -1, ⟨0, -1⟩] k

noncomputable def lower (t : ℝ) : ℂ := 1 - (t : ℂ) * I
noncomputable def upper (t : ℝ) : ℂ := 1 + (t : ℂ) * I

noncomputable def chart (k : Fin 4) (t : ℝ) : ℂ := (turn k : ℂ) * upper t / lower t

theorem lower_ne_zero (t : ℝ) : lower t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [lower] at this

theorem exists_first_chart (z : ℂ) (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) (him : 0 ≤ z.im) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, chart 0 t = z := by
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.norm_mul_self_eq_normSq z
    rw [hz, one_mul, Complex.normSq_apply] at h
    nlinarith only [h]
  have him₁ : z.im ≤ 1 := by nlinarith only [hn, sq_nonneg z.re, him]
  have hpos : 0 < 1 + z.re := by linarith only [hre]
  refine ⟨z.im / (1 + z.re), ⟨div_nonneg him hpos.le, (div_le_one hpos).2 ?_⟩, ?_⟩
  · linarith only [him₁, hre]
  unfold chart
  rw [div_eq_iff (lower_ne_zero _)]
  have hturn : (turn 0 : ℂ) = 1 := by simp [turn, GaussianInt.toComplex_one]
  rw [hturn, one_mul]
  set t : ℝ := z.im / (1 + z.re)
  have hu : upper t = ⟨1, t⟩ := by apply Complex.ext <;> simp [upper]
  have hl : lower t = ⟨1, -t⟩ := by apply Complex.ext <;> simp [lower]
  have hr : 1 = z.re + z.im * t := by
    unfold t
    field_simp [hpos.ne']
    nlinarith only [hn]
  have hi : t = z.im - z.re * t := by
    unfold t
    field_simp [hpos.ne']
    ring
  rw [hu, hl]
  exact Complex.ext (by simpa [Complex.mul_re] using hr) (by simpa [Complex.mul_im, sub_eq_add_neg, add_comm] using hi)

theorem exists_chart (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ (k : Fin 4) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 ∧ chart k t = z := by
  by_cases hre : 0 ≤ z.re
  · by_cases him : 0 ≤ z.im
    · obtain ⟨t, ht, he⟩ := exists_first_chart z hz hre him
      exact ⟨0, t, ht, he⟩
    · obtain ⟨t, ht, he⟩ := exists_first_chart (I * z)
        (by simp [Complex.norm_mul, hz]) (by simp; linarith) (by simpa)
      refine ⟨3, t, ht, ?_⟩
      calc
        chart 3 t = (-I) * chart 0 t := by
          simp [chart, turn, GaussianInt.toComplex_def']; ring
        _ = z := by rw [he, ← mul_assoc]; simp
  · by_cases him : 0 ≤ z.im
    · obtain ⟨t, ht, he⟩ := exists_first_chart ((-I) * z)
        (by simp [Complex.norm_mul, hz]) (by simpa) (by simp; linarith)
      refine ⟨1, t, ht, ?_⟩
      calc
        chart 1 t = I * chart 0 t := by
          simp [chart, turn, GaussianInt.toComplex_def']; ring
        _ = z := by rw [he, ← mul_assoc]; simp
    · obtain ⟨t, ht, he⟩ := exists_first_chart (-z)
        (by simpa) (by simp; linarith) (by simp; linarith)
      refine ⟨2, t, ht, ?_⟩
      calc
        chart 2 t = - chart 0 t := by
          simp [chart, turn, GaussianInt.toComplex_def', neg_div]
        _ = z := by rw [he, neg_neg]

/-- Write the cleared contribution of degree 0, 1, or 2. -/
noncomputable def clearedTerm (k : Fin 4) (a : Fin 3) (t : ℝ) : ℂ :=
    (turn k : ℂ) ^ (a : ℕ) * upper t ^ (a : ℕ) * lower t ^ (2 - (a : ℕ))

theorem clearedTerm_eq (k : Fin 4) (a : Fin 3) (t : ℝ) :
    clearedTerm k a t = chart k t ^ (a : ℕ) * lower t ^ 2 := by
  have h := lower_ne_zero t
  fin_cases a <;> simp [clearedTerm, chart] <;> field_simp [h] <;> ring

def atom (s : Fin 5) : Fin 5 → GaussianInt :=
  let re : Fin 5 → Fin 5 → ℤ := ![
    ![1, 0, -6, 0, 1], ![1, 0, 0, 0, -1], ![1, 0, 2, 0, 1],
    ![1, 0, 0, 0, -1], ![1, 0, -6, 0, 1]]
  let im : Fin 5 → Fin 5 → ℤ := ![
    ![0, -4, 0, 4, 0], ![0, -2, 0, -2, 0], ![0, 0, 0, 0, 0],
    ![0, 2, 0, 2, 0], ![0, 4, 0, -4, 0]]
  fun i => ⟨re s i, im s i⟩

def offset (a b : Fin 3) : Fin 5 :=
  ⟨a.val + 2 - b.val, by omega⟩

def pairedLine (k : Fin 4) (a b : Fin 3) (i : Fin 5) : GaussianInt :=
  (turn k ^ (a : ℕ) * star (turn k ^ (b : ℕ))) * atom (offset a b) i

noncomputable def lineEval (a : Fin 5 → GaussianInt) (t : ℝ) : ℂ :=
  ∑ i, (a i : ℂ) * (t : ℂ) ^ (i : ℕ)

theorem lineEval_atom (s : Fin 5) (t : ℝ) :
    lineEval (atom s) t = upper t ^ (s : ℕ) * lower t ^ (4 - (s : ℕ)) := by
  fin_cases s <;> apply Complex.ext <;>
    simp [lineEval, atom, upper, lower, GaussianInt.toComplex_def₂,
      Fin.sum_univ_succ, pow_succ, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] <;> ring

theorem lineEval_paired (k : Fin 4) (a b : Fin 3) (t : ℝ) :
    lineEval (pairedLine k a b) t = clearedTerm k a t * conj (clearedTerm k b t) := by
  simp only [lineEval, pairedLine, GaussianInt.toComplex_mul, map_pow, GaussianInt.toComplex_star,
    mul_assoc, ← Finset.mul_sum]
  change ((turn k : ℂ) ^ (a : ℕ)) *
    (conj (turn k : ℂ) ^ (b : ℕ) * lineEval (atom (offset a b)) t) = _
  have ht : conj (upper t) = lower t ∧ conj (lower t) = upper t := by
    simp [upper, lower, sub_eq_add_neg]
  rw [lineEval_atom]
  simp only [clearedTerm, map_mul, map_pow, ht.1, ht.2]
  fin_cases a <;> fin_cases b <;> norm_num [offset] <;> ring

theorem normSq_lower_sq (t : ℝ) : Complex.normSq (lower t ^ 2) = (1 + t ^ 2) ^ 2 := by
  rw [map_pow]
  unfold lower
  simp [Complex.normSq_apply]
  ring

end Tridisk.FreeCoordinate

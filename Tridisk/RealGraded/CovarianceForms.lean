import Tridisk.RealGraded.TriangleMoments

/-! Bilinear and Hermitian moments give distinct quadratic forms. -/

namespace Tridisk.RealGraded

open Complex
open scoped ComplexConjugate

def realForm {ι : Type} [Fintype ι] (C : ι → ι → ℝ) (h : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * h i * h j

def triangleCorrelation (M : ℝ) (e : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then M else M - e i - e j

theorem realForm_triangleCorrelation_zeroSum (M : ℝ) (e h : Fin 3 → ℝ)
    (hzero : ∑ i, h i = 0) :
    realForm (triangleCorrelation M e) h = 2 * ∑ i, e i * (h i) ^ 2 := by
  simp only [realForm, Fin.sum_univ_three, triangleCorrelation] at *
  simp (config := {decide := true}) only [if_true, if_false]
  have h2 : h 2 = -h 0 - h 1 := by linarith only [hzero]
  rw [h2]
  ring

theorem realForm_triangleEntries_zeroSum (e h : Fin 3 → ℝ) (hzero : ∑ i, h i = 0) :
    realForm (triangleEntries e) h = 2 * ∑ i, e i * (h i) ^ 2 :=
  realForm_triangleCorrelation_zeroSum 1 e h hzero

theorem realForm_smul {ι : Type} [Fintype ι] (k : ℝ) (C : ι → ι → ℝ) (h : ι → ℝ) :
    realForm (fun i j => k * C i j) h = k * realForm C h := by
  simp only [realForm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem realForm_add {ι : Type} [Fintype ι] (C D : ι → ι → ℝ) (h : ι → ℝ) :
    realForm (fun i j => C i j + D i j) h = realForm C h + realForm D h := by
  simp only [realForm, add_mul, Finset.sum_add_distrib]

theorem realForm_constant {ι : Type} [Fintype ι] (m : ℝ) (h : ι → ℝ) :
    realForm (fun _ _ => m) h = m * (∑ i, h i) ^ 2 := by
  simp only [realForm, ← Finset.mul_sum, pow_two]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private theorem moment_expand {Ω : Type} [Fintype Ω] (k : Ω → ℂ)
    (a b : Ω → Fin 3 → ℂ) (h : Fin 3 → ℂ) :
    ∑ i, ∑ j, (∑ t, k t * (a t i * b t j)) * h i * h j =
      ∑ t, k t * ((∑ i, a t i * h i) * (∑ j, b t j * h j)) := by
  simp only [Finset.sum_mul]
  calc
    _ = ∑ i, ∑ t, ∑ j, (k t * (a t i * b t j)) * h i * h j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ t, ∑ i, ∑ j, (k t * (a t i * b t j)) * h i * h j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem realForm_bilinear {Ω : Type} [Fintype Ω] {C : Fin 3 → Fin 3 → ℝ}
    (μ : TriangleMeasure Ω C) (h : Fin 3 → ℝ) :
    realForm C h =
      μ.mass * ∑ a, μ.weight a * ((∑ i, (h i : ℂ) * μ.z a i) ^ 2).re := by
  have hid :
      (realForm C h : ℂ) = (μ.mass : ℂ) *
        ∑ a, (μ.weight a : ℂ) * (∑ i, (h i : ℂ) * μ.z a i)^2 := by
    unfold realForm
    push_cast
    have hentry (i j : Fin 3) : (C i j : ℂ) =
        ∑ t, ((μ.mass : ℂ) * (μ.weight t : ℂ)) * (μ.z t i * μ.z t j) := by
      rw [← μ.bilinear, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    simp only [hentry]
    rw [moment_expand (fun a => (μ.mass : ℂ) * (μ.weight a : ℂ))
      μ.z μ.z (fun i => h i)]
    simp only [Finset.mul_sum, pow_two, mul_assoc, mul_comm (μ.z _ _) ((h _ : ℝ) : ℂ)]
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum] using congrArg Complex.re hid

theorem realForm_hermitian {Ω : Type} [Fintype Ω] {C : Fin 3 → Fin 3 → ℝ}
    (μ : TriangleMeasure Ω C) (h : Fin 3 → ℝ) :
    realForm μ.covariance h =
      ∑ a, μ.weight a * ‖∑ i, (h i : ℂ) * μ.z a i‖ ^ 2 := by
  have hid :
      (realForm μ.covariance h : ℂ) = ∑ a, (μ.weight a : ℂ) *
        ((∑ i, μ.z a i * (h i : ℂ)) * (∑ j, conj (μ.z a j) * (h j : ℂ))) := by
    unfold realForm
    push_cast
    simp only [← μ.hermitian]
    exact moment_expand (fun a => μ.weight a) μ.z (fun a i => conj (μ.z a i)) (fun i => h i)
  have hc (a : Ω) : ∑ j, conj (μ.z a j) * (h j : ℂ) = conj (∑ j, μ.z a j * (h j : ℂ)) := by
    simp
  simp only [hc, mul_comm (∑ i, μ.z _ i * (h i : ℂ)), ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_sum] at hid
  simpa only [mul_comm (μ.z _ _) ((h _ : ℝ) : ℂ)] using Complex.ofReal_injective hid

theorem TriangleMeasure.form_le_mass_covariance {Ω : Type} [Fintype Ω]
    {C : Fin 3 → Fin 3 → ℝ} (μ : TriangleMeasure Ω C) (h : Fin 3 → ℝ) :
    realForm C h ≤ μ.mass * realForm μ.covariance h := by
  rw [realForm_bilinear μ, realForm_hermitian μ]
  apply mul_le_mul_of_nonneg_left _ (by linarith [μ.mass_lower])
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (μ.weight_nonneg a)
  rw [← Complex.norm_pow]
  exact Complex.re_le_norm _

end Tridisk.RealGraded

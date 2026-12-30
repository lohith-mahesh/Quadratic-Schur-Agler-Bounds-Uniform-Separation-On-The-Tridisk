import Tridisk.ContactGeometry.CenteredQuadratic
import Tridisk.ContactGeometry.CircleSlice
import Tridisk.Homogeneous.DegenerateGramCases
import Tridisk.Homogeneous.TorusPolynomialIdentity

/-! The degree-zero and degree-two cases of a whole norming circle.
The degree-one case uses the separate saturated variance estimate. -/

namespace Tridisk.ContactGeometry

open MvPolynomial
open scoped ENNReal

private noncomputable def transverseConstantSlice (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ) :
    Polynomial 2 :=
  1 + (∑ i : Fin 2, C (b i.succ) * (X i - 1)) +
    ∑ i : Fin 2, ∑ j : Fin 2, C (A i.succ j.succ) * (X i - 1) * (X j - 1)

theorem normingAxis_degreeZero_schurAgler_le (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ)
    (hA : ∀ i j, A i j = A j i) (hb : b 0 = 0) (h00 : A 0 0 = 0)
    (h0j : ∀ i : Fin 2, A 0 i.succ = 0)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val (centeredQuadratic b A)‖ ≤ 1) :
    schurAglerNorm (centeredQuadratic b A) ≤ 1 := by
  let q := transverseConstantSlice b A
  have heq : centeredQuadratic b A = rename Fin.succ q := by
    have h01 : A 0 1 = 0 := h0j 0
    have h02 : A 0 2 = 0 := h0j 1
    unfold centeredQuadratic q transverseConstantSlice
    simp [Fin.sum_univ_succ, hb, h00, h01, h02, hA 1 0, hA 2 0]
  have hq : polydiskNorm q ≤ 1 := by
    apply iSup_le
    intro z
    let v : ClosedPolydisk 3 := ⟨Fin.cases 1 z.val,
      fun j => Fin.cases (by simp) (fun k => z.property k) j⟩
    have hz : eval z.val q = eval v.val (centeredQuadratic b A) := by
      rw [heq, eval_rename]
      rfl
    rw [hz, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (h v)
  rw [heq]
  exact (schurAglerNorm_rename_le _ _).trans ((schurAglerNorm_eq_polydiskNorm_bidisk q).le.trans hq)

theorem degreeTwoAxis_coefficient_saturation (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ)
    (h00 : A 0 0 = 1)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val (centeredQuadratic b A)‖ ≤ 1) :
    centeredQuadratic b A = X 0 ^ 2 := by
  apply polynomial_eq_of_torus_eval_eq
  intro z
  let w : Fin 3 → ℂ := Fin.cases 1 (fun i => z.val i.succ)
  let S : ℂ := eval w (centeredQuadratic b A)
  let D : ℂ := b 0+∑ j, (A 0 j + A j 0)*(w j-1)
  let U : ℂ := S-D+1
  let V : ℂ := D-2
  have hs (ζ : ℂ) : eval (Function.update w 0 ζ) (centeredQuadratic b A) =
      U+V*ζ+ζ^2 := by
    rw [eval_centeredQuadratic_update b A w 0 (by simp [w]), h00]
    simp only [U,V,D,S]
    ring
  have hn (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ‖U+V*ζ+(1:ℂ)*ζ^2‖ ≤ 1 := by
    simp only [one_mul, ← hs]
    refine h ⟨Function.update w 0 ζ, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Function.update] using hζ.le
    · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
      exact (z.property j.succ).le
  obtain ⟨hU,hV⟩ := diskSlice_saturated_leadingCoefficient U V 1 norm_one hn
  have hw : Function.update w 0 (z.val 0) = z.val := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
      simp [w]
  simpa [hw,hU,hV] using hs (z.val 0)

theorem normingAxis_degreeTwo_schurAgler_le (b : Fin 3 → ℂ) (A : Fin 3 → Fin 3 → ℂ)
    (h00 : A 0 0 = 1)
    (h : ∀ z : ClosedPolydisk 3, ‖eval z.val (centeredQuadratic b A)‖ ≤ 1) :
    schurAglerNorm (centeredQuadratic b A) ≤ 1 := by
  rw [degreeTwoAxis_coefficient_saturation b A h00 h]
  apply sSup_le
  rintro _ ⟨E,g,he,hc,T,rfl⟩
  letI := g
  letI := he
  letI := hc
  rw [← evaluationHom_eq_evaluate,map_pow,evaluationHom_X,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [pow_two]
  exact (norm_mul_le _ _).trans
    (by have := T.contractive 0; nlinarith [norm_nonneg (T.operator 0)])

end Tridisk.ContactGeometry


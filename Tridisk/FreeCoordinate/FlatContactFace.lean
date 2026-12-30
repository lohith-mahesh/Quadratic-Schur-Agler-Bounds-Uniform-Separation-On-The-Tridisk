import Tridisk.FreeCoordinate.UnitContactAverage
import Mathlib.Analysis.Convex.KreinMilman

/-! A flat contact and its null-direction tangent determine a compact face.
Taking an exposed maximum in this face avoids a finite extreme-point
decomposition in the free-coordinate obstruction. -/

namespace Tridisk.FreeCoordinate

open Complex
open scoped BigOperators ComplexConjugate

variable {ι : Type*} [Fintype ι]

theorem null_contact_tangent_constituents (μ : ι → ℝ) (v : ℂ) (x y : ι → ℂ)
    (hμ : ∑ i, μ i = 1) (hμ₀ : ∀ i, 0 ≤ μ i)
    (hn : ∀ i, modulusSecond v (x i) (y i) ≤ 0)
    (hz : modulusSecond v (weighted μ x) (weighted μ y) = 0) :
    ∀ i, 0 < μ i → x i = weighted μ x := by
  have hV : 0 ≤ ∑ i, μ i * Complex.normSq (x i - weighted μ x) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hμ₀ i) (Complex.normSq_nonneg _)
  have hB : (∑ i, μ i * modulusSecond v (x i) (y i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hμ₀ i) (hn i)
  rw [weighted_modulusSecond μ v x y hμ] at hz
  have hzero : ∑ i, μ i * Complex.normSq (x i - weighted μ x) = 0 := by linarith only [hV, hB, hz]
  intro i hi
  have hprod := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hμ₀ j) (Complex.normSq_nonneg _))).mp hzero i (Finset.mem_univ i)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hi.ne'))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def flatFace (S : Set E) (V T A : E →L[ℝ] ℂ) (p : E) : Set E :=
  {x ∈ S | V x = V p ∧ T x = T p ∧ modulusSecond (V p) (T x) (A x) = 0}

theorem flatFace_isExtreme (S : Set E) (V T A : E →L[ℝ] ℂ) (p : E)
    (hunit : ‖V p‖ = 1) (hball : ∀ x ∈ S, ‖V x‖ ≤ 1)
    (hsecond : ∀ x ∈ S, V x = V p → modulusSecond (V p) (T x) (A x) ≤ 0) :
    IsExtreme ℝ S (flatFace S V T A p) := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  intro q hq r hr x hx hxseg
  obtain ⟨a, b, ha, hb, hab, he⟩ := hxseg
  let μ : Fin 2 → ℝ := ![a, b]
  let w : Fin 2 → E := ![q, r]
  have hμ : ∑ i, μ i = 1 := by simpa [μ, Fin.sum_univ_two] using hab
  have hμpos (i : Fin 2) : 0 < μ i := by fin_cases i <;> assumption
  have hw (i : Fin 2) : w i ∈ S := by fin_cases i <;> assumption
  have hm (L : E →L[ℝ] ℂ) : weighted μ (fun i => L (w i)) = L x := by
    rw [← he]
    simp [weighted, μ, w, Fin.sum_univ_two, Complex.real_smul]
  have hcontact (i : Fin 2) : V (w i) = V p := by
    have h := unit_contact_of_weighted μ (fun i => V (w i)) hμ
      (fun i => (hμpos i).le) (fun i => hball _ (hw i))
      (by rw [hm V, hx.2.1]; exact hunit) i (hμpos i)
    rwa [hm V, hx.2.1] at h
  have hsecond' (i : Fin 2) : modulusSecond (V p) (T (w i)) (A (w i)) ≤ 0 :=
    hsecond _ (hw i) (hcontact i)
  have hz : modulusSecond (V p) (weighted μ (fun i => T (w i)))
      (weighted μ (fun i => A (w i))) = 0 := by
    rw [hm T, hm A]
    exact hx.2.2.2
  have hends (i : Fin 2) : w i ∈ flatFace S V T A p := by
    refine ⟨hw i, hcontact i, ?_, ?_⟩
    · have h := null_contact_tangent_constituents μ (V p) (fun i => T (w i))
        (fun i => A (w i)) hμ (fun i => (hμpos i).le) hsecond' hz i (hμpos i)
      rwa [hm T, hx.2.2.1] at h
    · exact null_contact_constituents μ (V p) (fun i => T (w i))
        (fun i => A (w i)) hμ (fun i => (hμpos i).le) hsecond' hz i (hμpos i)
  exact ⟨hends 0, hends 1⟩

/-- On the fixed-value and fixed-tangent affine slice, the second variation
constraint is affine as well. -/
theorem flatFace_convex (S : Set E) (V T A : E →L[ℝ] ℂ) (p : E)
    (hS : Convex ℝ S) : Convex ℝ (flatFace S V T A p) := by
  intro x hx y hy a b ha hb hab
  have hv : V (a • x + b • y) = V p := by
    rw [map_add, map_smul, map_smul, hx.2.1, hy.2.1, ← add_smul, hab, one_smul]
  have ht : T (a • x + b • y) = T p := by
    rw [map_add, map_smul, map_smul, hx.2.2.1, hy.2.2.1, ← add_smul, hab, one_smul]
  have h₁ := hx.2.2.2
  have h₂ := hy.2.2.2
  rw [hx.2.2.1] at h₁
  rw [hy.2.2.1] at h₂
  refine ⟨hS hx.1 hy.1 ha hb hab, hv, ht, ?_⟩
  rw [ht]
  have he : modulusSecond (V p) (T p) (A (a • x + b • y)) =
      a * modulusSecond (V p) (T p) (A x) +
        b * modulusSecond (V p) (T p) (A y) := by
    simp only [modulusSecond, map_add, map_smul, Complex.real_smul,
      mul_add, Complex.add_re, ← mul_assoc, Complex.re_ofReal_mul]
    have hscalar (k : ℝ) (u : E) : (conj (V p) * (k : ℂ) * A u).re =
        k * (conj (V p) * A u).re := by
      rw [show conj (V p) * (k : ℂ) * A u = (k : ℂ) * (conj (V p) * A u) by ring,
        Complex.re_ofReal_mul]
    rw [hscalar a x, hscalar b y]
    have h := congrArg (fun t : ℝ ↦ t * (2 * Complex.normSq (T p))) hab
    linear_combination -h
  rw [he, h₁, h₂, mul_zero, mul_zero, add_zero]

theorem flatFace_isCompact (S : Set E) (V T A : E →L[ℝ] ℂ) (p : E)
    (hS : IsCompact S) : IsCompact (flatFace S V T A p) := by
  have hconst : Continuous (fun x => modulusSecond (V p) (T x) (A x)) := by
    unfold modulusSecond
    simp only [Complex.normSq_apply, Complex.mul_re]
    fun_prop
  apply hS.of_isClosed_subset _ (fun _ hx => hx.1)
  exact hS.isClosed.inter ((isClosed_eq V.continuous continuous_const).inter
    ((isClosed_eq T.continuous continuous_const).inter (isClosed_eq hconst continuous_const)))

/-- A continuous real linear functional attains its maximum on the flat face
at an extreme point of the underlying compact set. -/
theorem exists_extreme_flat_argmax (S : Set E) (V T A : E →L[ℝ] ℂ) (p : E) (L : E →L[ℝ] ℝ)
    (hS : IsCompact S) (hp : p ∈ flatFace S V T A p)
    (hunit : ‖V p‖ = 1) (hball : ∀ x ∈ S, ‖V x‖ ≤ 1)
    (hsecond : ∀ x ∈ S, V x = V p → modulusSecond (V p) (T x) (A x) ≤ 0) :
    ∃ q ∈ S.extremePoints ℝ, q ∈ flatFace S V T A p ∧ ∀ y ∈ flatFace S V T A p, L y ≤ L q := by
  let F := flatFace S V T A p
  let M := {x ∈ F | ∀ y ∈ F, L y ≤ L x}
  have hF : IsCompact F := flatFace_isCompact S V T A p hS
  have hSE : IsExtreme ℝ S F := flatFace_isExtreme S V T A p hunit hball hsecond
  have hE : IsExposed ℝ F M := fun _ => ⟨L, rfl⟩
  have hM : IsCompact M := hF.of_isClosed_subset (hE.isClosed hF.isClosed) hE.isExtreme.1
  obtain ⟨x, hx, hmax⟩ := hF.exists_isMaxOn ⟨p, hp⟩ L.continuous.continuousOn
  obtain ⟨q, hq⟩ := hM.extremePoints_nonempty ⟨x, hx, hmax⟩
  obtain ⟨hqF, hqmax⟩ := extremePoints_subset hq
  exact ⟨q, (hSE.trans hE.isExtreme).extremePoints_subset_extremePoints hq, hqF, hqmax⟩

theorem exists_extreme_flat_max (S : Set E) (V T A : E →L[ℝ] ℂ) (p : E) (L : E →L[ℝ] ℝ)
    (hS : IsCompact S) (hp : p ∈ flatFace S V T A p)
    (hunit : ‖V p‖ = 1) (hball : ∀ x ∈ S, ‖V x‖ ≤ 1)
    (hsecond : ∀ x ∈ S, V x = V p → modulusSecond (V p) (T x) (A x) ≤ 0) :
    ∃ q ∈ S.extremePoints ℝ, q ∈ flatFace S V T A p ∧ L p ≤ L q := by
  obtain ⟨q, hq, hqF, hmax⟩ := exists_extreme_flat_argmax S V T A p L hS hp hunit hball hsecond
  exact ⟨q, hq, hqF, hmax p hp⟩

end Tridisk.FreeCoordinate

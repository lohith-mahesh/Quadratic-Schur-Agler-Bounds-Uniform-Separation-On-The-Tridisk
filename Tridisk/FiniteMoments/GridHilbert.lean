import Tridisk.FiniteMoments.GridMetric
import Tridisk.Foundations.Norms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Realization of an arbitrary finite Gram metric and its contractive maps -/

namespace Tridisk.FiniteMoments.Grid

open Matrix
open scoped Matrix ComplexOrder

variable {ι : Type} [Fintype ι] {G : Matrix ι ι ℂ}

noncomputable def metricKernel (G : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  LinearMap.ker G.mulVecLin

theorem energy_nonneg (hG : G.PosSemidef) (x : ι → ℂ) : 0 ≤ energy G x :=
  hG.re_dotProduct_nonneg x

theorem energy_eq_zero_iff (hG : G.PosSemidef) (x : ι → ℂ) :
    energy G x = 0 ↔ x ∈ metricKernel G := by
  change (star x ⬝ᵥ G *ᵥ x).re = 0 ↔ G *ᵥ x = 0
  rw [← hG.dotProduct_mulVec_zero_iff x]
  constructor
  · intro h
    exact Complex.ext (by simpa using h)
      (by simpa using (Complex.nonneg_iff.mp (hG.2 x)).2.symm)
  · intro h
    simp [h]

private theorem form_swap (hG : G.PosSemidef) (x y : ι → ℂ) :
    star (form G y x) = form G x y := by
  simp only [form, ← star_dotProduct_star, Matrix.star_mulVec, hG.isHermitian.eq,
    ← Matrix.dotProduct_mulVec, star_star]

private theorem form_right_congr {x y z : ι → ℂ} (h : x - y ∈ metricKernel G) :
    form G z x = form G z y := by
  change G *ᵥ (x - y) = 0 at h
  have hxy := sub_eq_zero.mp (by simpa only [Matrix.mulVec_sub] using h)
  simp only [form, hxy]

/-- The quotient by the null space of the matrix metric. -/
def MetricHilbert (_hG : G.PosSemidef) := (ι → ℂ) ⧸ metricKernel G

noncomputable instance (hG : G.PosSemidef) : AddCommGroup (MetricHilbert hG) :=
  inferInstanceAs (AddCommGroup ((ι → ℂ) ⧸ metricKernel G))

noncomputable instance (hG : G.PosSemidef) : Module ℂ (MetricHilbert hG) :=
  inferInstanceAs (Module ℂ ((ι → ℂ) ⧸ metricKernel G))

noncomputable instance (hG : G.PosSemidef) : Module.Finite ℂ (MetricHilbert hG) :=
  inferInstanceAs (Module.Finite ℂ ((ι → ℂ) ⧸ metricKernel G))

noncomputable def metricMk (hG : G.PosSemidef) :
    (ι → ℂ) →ₗ[ℂ] MetricHilbert hG := (metricKernel G).mkQ

theorem metricMk_surjective (hG : G.PosSemidef) : Function.Surjective (metricMk hG) :=
  (metricKernel G).mkQ_surjective

private noncomputable def metricInner (hG : G.PosSemidef) (x y : MetricHilbert hG) : ℂ :=
  Quotient.liftOn₂ x y (form G) fun x y x' y' hx hy => by
    have hright := form_right_congr (z := x') ((metricKernel G).quotientRel_def.mp hy)
    have hleft := form_right_congr (z := y) ((metricKernel G).quotientRel_def.mp hx)
    rw [← form_swap hG x y, hleft, form_swap hG x' y, hright]

private noncomputable def metricCore (hG : G.PosSemidef) :
    InnerProductSpace.Core ℂ (MetricHilbert hG) where
  inner := metricInner hG
  conj_inner_symm x y := by
    obtain ⟨a, rfl⟩ := metricMk_surjective hG x
    obtain ⟨b, rfl⟩ := metricMk_surjective hG y
    exact form_swap hG a b
  re_inner_nonneg x := by
    obtain ⟨a, rfl⟩ := metricMk_surjective hG x
    exact energy_nonneg hG a
  add_left x y z := by
    obtain ⟨a, rfl⟩ := metricMk_surjective hG x
    obtain ⟨b, rfl⟩ := metricMk_surjective hG y
    obtain ⟨c, rfl⟩ := metricMk_surjective hG z
    rw [← map_add]
    change form G (a+b) c = form G a c + form G b c
    rw [form, form, form, star_add, add_dotProduct]
  smul_left x y r := by
    obtain ⟨a, rfl⟩ := metricMk_surjective hG x
    obtain ⟨b, rfl⟩ := metricMk_surjective hG y
    rw [← map_smul]
    change form G (r • a) b = star r * form G a b
    rw [form, form, star_smul, smul_dotProduct, smul_eq_mul]
  definite x hx := by
    obtain ⟨a, rfl⟩ := metricMk_surjective hG x
    have ha : energy G a = 0 := congrArg Complex.re hx
    exact (Submodule.Quotient.mk_eq_zero (metricKernel G)).mpr ((energy_eq_zero_iff hG a).mp ha)

noncomputable instance (hG : G.PosSemidef) : NormedAddCommGroup (MetricHilbert hG) :=
  (metricCore hG).toNormedAddCommGroup

noncomputable instance (hG : G.PosSemidef) : InnerProductSpace ℂ (MetricHilbert hG) :=
  InnerProductSpace.ofCore (metricCore hG)

instance (hG : G.PosSemidef) : CompleteSpace (MetricHilbert hG) :=
  FiniteDimensional.complete ℂ _

theorem metricMk_norm_sq (hG : G.PosSemidef) (x : ι → ℂ) :
    ‖metricMk hG x‖ ^ 2 = energy G x := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

private theorem map_kernel (hG : G.PosSemidef) (S : Module.End ℂ (ι → ℂ))
    (hS : ∀ x, energy G (S x) ≤ energy G x) :
    metricKernel G ≤ (metricKernel G).comap S := by
  intro x hx
  change S x ∈ metricKernel G
  rw [← energy_eq_zero_iff hG] at hx ⊢
  exact le_antisymm ((hS x).trans_eq hx) (energy_nonneg hG _)

private noncomputable def metricLinear (hG : G.PosSemidef) (S : Module.End ℂ (ι → ℂ))
    (hS : ∀ x, energy G (S x) ≤ energy G x) : Module.End ℂ (MetricHilbert hG) :=
  (metricKernel G).mapQ _ S (map_kernel hG S hS)

/-- Descend a metric contraction and realize it as a continuous contraction. -/
noncomputable def metricOperator (hG : G.PosSemidef) (S : Module.End ℂ (ι → ℂ))
    (hS : ∀ x, energy G (S x) ≤ energy G x) : Operator (MetricHilbert hG) :=
  LinearMap.mkContinuous (metricLinear hG S hS) 1 (by
    intro v
    obtain ⟨x, rfl⟩ := metricMk_surjective hG v
    change ‖metricMk hG (S x)‖ ≤ 1 * ‖metricMk hG x‖
    rw [one_mul]
    apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
    simpa only [← pow_two, metricMk_norm_sq] using hS x)

@[simp] theorem metricOperator_mk (hG : G.PosSemidef) (S : Module.End ℂ (ι → ℂ))
    (hS : ∀ x, energy G (S x) ≤ energy G x) (x : ι → ℂ) :
    metricOperator hG S hS (metricMk hG x) = metricMk hG (S x) := rfl

theorem metricOperator_norm_le (hG : G.PosSemidef) (S : Module.End ℂ (ι → ℂ))
    (hS : ∀ x, energy G (S x) ≤ energy G x) :
    ‖metricOperator hG S hS‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end Tridisk.FiniteMoments.Grid

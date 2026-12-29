import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Finite real coordinates inside a complex Hilbert space with a real form. -/

namespace Tridisk.RealGraded

open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

attribute [local instance] InnerProductSpace.complexToReal

/-- A real form is isotropic for the imaginary part of the Hermitian product
and, after adjoining its imaginary copy, spans the complex space. -/
structure HilbertRealForm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  realSpace : Submodule ℝ E
  inner_im_zero : ∀ x ∈ realSpace, ∀ y ∈ realSpace, (@inner ℂ E _ x y).im = 0
  split : ∀ x : E, ∃ y ∈ realSpace, ∃ z ∈ realSpace, x = y + Complex.I • z

/-- A finite family of real vectors has real coordinates in an orthonormal
complex frame. The frame need not span the whole Hilbert space. -/
theorem HilbertRealForm.exists_realChart (F : HilbertRealForm E)
    {ι : Type*} [Fintype ι] (x : ι → E) (hx : ∀ i, x i ∈ F.realSpace) :
    ∃ n : ℕ, ∃ b : Fin n → E, ∃ c : ι → Fin n → ℝ,
      Orthonormal ℂ b ∧ ∀ i, ∑ j, (c i j : ℂ) • b j = x i := by
  classical
  let S := Submodule.span ℝ (Set.range x)
  have hSF : S ≤ F.realSpace := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  letI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let b := stdOrthonormalBasis ℝ S
  let xs (i : ι) : S := ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  let c (i : ι) (j : Fin (Module.finrank ℝ S)) := b.repr (xs i) j
  refine ⟨Module.finrank ℝ S, fun j => (b j : E), c, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have h := (orthonormal_iff_ite.mp b.orthonormal) i j
    change (@inner ℂ E _ (b i : E) (b j : E)).re = _ at h
    have hi := F.inner_im_zero (b i : E) (hSF (b i).property) (b j : E) (hSF (b j).property)
    apply Complex.ext
    · by_cases hh : i = j <;> simpa [hh] using h
    · by_cases hh : i = j <;> simpa [hh] using hi
  · intro i
    have h := congrArg (fun y : S => (y : E)) (b.sum_repr (xs i))
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h

end Tridisk.RealGraded

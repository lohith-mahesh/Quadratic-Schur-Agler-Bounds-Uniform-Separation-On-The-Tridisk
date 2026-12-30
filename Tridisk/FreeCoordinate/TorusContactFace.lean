import Tridisk.FreeCoordinate.TorusCoefficientJets

/-! Flat torus contacts survive passage to a scalar extreme maximizer on the
finite coefficient ball. This does not assume an explicit flat polynomial. -/

namespace Tridisk.FreeCoordinate

open Complex ContactGeometry
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The scalar compact face determined by one normalized torus value, the
complex tangent in direction `v`, and vanishing directional Hessian. -/
noncomputable def torusFlatFace (m : ι → Fin d →₀ ℕ) (z : Torus d) (v : Fin d → ℝ)
    (p : ι → ℂ) : Set (ι → ℂ) :=
  flatFace (torusCoefficientBall m) (coefficientMoment m z.val v 0)
    (coefficientMoment m z.val v 1) (coefficientMoment m z.val v 2) p

theorem torusFlatFace_hessian (m : ι → Fin d →₀ ℕ) (z : Torus d) (v : Fin d → ℝ)
    {p q : ι → ℂ} (hq : q ∈ torusFlatFace m z v p) :
    torusContactHessian (coefficientPolynomial m q) z.val v v = 0 := by
  rw [coefficientMoment_hessian, hq.2.1]
  exact hq.2.2.2

/-- Once the common torus value is fixed, all real angular first jets agree:
after rotation by the conjugate contact value, all of them vanish. -/
theorem torusFlatFace_stationarity (m : ι → Fin d →₀ ℕ) (z : Torus d) (v : Fin d → ℝ)
    {p q : ι → ℂ} (hp : ‖coefficientMoment m z.val v 0 p‖ = 1)
    (hq : q ∈ torusFlatFace m z v p) (u : Fin d → ℝ) :
    (conj (coefficientMoment m z.val v 0 p) * coefficientMoment m z.val u 1 q).re = 0 := by
  have hv : coefficientMoment m z.val u 0 q = coefficientMoment m z.val v 0 p := by
    rw [coefficientMoment_zero m z.val u, ← coefficientMoment_zero m z.val v, hq.2.1]
  have h := (coefficientMoment_contact m u z hq.1 (by rwa [hv])).1
  simpa only [hv] using h

private theorem torusFlatFace_second_of_same_value (m : ι → Fin d →₀ ℕ)
    (z : Torus d) (v : Fin d → ℝ) (p : ι → ℂ)
    (hp : ‖coefficientMoment m z.val v 0 p‖ = 1) :
    ∀ x ∈ torusCoefficientBall m,
      coefficientMoment m z.val v 0 x = coefficientMoment m z.val v 0 p →
      modulusSecond (coefficientMoment m z.val v 0 p)
        (coefficientMoment m z.val v 1 x) (coefficientMoment m z.val v 2 x) ≤ 0 := by
  intro x hx hv
  rw [← hv]
  exact (coefficientMoment_contact m v z hx (by rwa [hv])).2

theorem torusFlatFace_isCompact_convex_extreme (m : ι → Fin d →₀ ℕ)
    (hm : Function.Injective m) (z : Torus d) (v : Fin d → ℝ) (p : ι → ℂ)
    (hp : ‖coefficientMoment m z.val v 0 p‖ = 1) :
    IsCompact (torusFlatFace m z v p) ∧ Convex ℝ (torusFlatFace m z v p) ∧
      IsExtreme ℝ (torusCoefficientBall m) (torusFlatFace m z v p) := by
  exact ⟨flatFace_isCompact _ _ _ _ _ (torusCoefficientBall_compact m hm),
    flatFace_convex _ _ _ _ _ (torusCoefficientBall_convex m),
    flatFace_isExtreme _ _ _ _ _ hp (fun x hx ↦
      (coefficientMoment_zero m z.val v x).symm ▸ hx z)
      (torusFlatFace_second_of_same_value m z v p hp)⟩

/-- Every continuous real linear objective has a scalar extreme maximizer on
the flat face, whenever a normalized flat contact exists. -/
theorem exists_torusFlatFace_extreme_argmax (m : ι → Fin d →₀ ℕ)
    (hm : Function.Injective m) (z : Torus d) (v : Fin d → ℝ) (p : ι → ℂ)
    (hp : p ∈ torusCoefficientBall m)
    (hv : ‖coefficientMoment m z.val v 0 p‖ = 1)
    (hflat : torusContactHessian (coefficientPolynomial m p) z.val v v = 0)
    (L : (ι → ℂ) →L[ℝ] ℝ) :
    ∃ q ∈ (torusCoefficientBall m).extremePoints ℝ, q ∈ torusFlatFace m z v p ∧
      ∀ y ∈ torusFlatFace m z v p, L y ≤ L q := by
  have hpF : p ∈ torusFlatFace m z v p := ⟨hp, rfl, rfl,
    (coefficientMoment_hessian m z.val v p).symm.trans hflat⟩
  exact exists_extreme_flat_argmax _ _ _ _ _ L (torusCoefficientBall_compact m hm) hpF hv
    (fun x hx ↦ (coefficientMoment_zero m z.val v x).symm ▸ hx z)
    (torusFlatFace_second_of_same_value m z v p hv)

end Tridisk.FreeCoordinate

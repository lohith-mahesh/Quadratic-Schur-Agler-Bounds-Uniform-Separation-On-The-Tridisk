import Tridisk.UniformQuotient.BoundedHolomorphic

/-! # Contractive pullbacks on bounded holomorphic function spaces -/

open Set

noncomputable section

namespace Tridisk.UniformQuotient

open FiniteMoments

variable {d e : ℕ}

/-- A holomorphic map carrying one open polydisk into another. -/
structure PolydiskMap (d e : ℕ) where
  toFun : Coordinates d → Coordinates e
  analytic : AnalyticOnNhd ℂ toFun (OpenPolydisk d)
  mapsTo : MapsTo toFun (OpenPolydisk d) (OpenPolydisk e)

namespace PolydiskMap

variable (u : PolydiskMap d e)

/-- The restriction of a polydisk map to the open domains. -/
def mapOpen (z : OpenPolydisk d) : OpenPolydisk e := ⟨u.toFun z, u.mapsTo z.property⟩

theorem continuous_mapOpen : Continuous u.mapOpen :=
  u.analytic.continuousOn.restrict.subtype_mk (fun z ↦ u.mapsTo z.property)

def composite (f : BoundedHolomorphic e) : HolomorphicPolydisk d :=
  ⟨f.representative ∘ u.toFun, fun _ hz ↦ (f.representative.analytic _ (u.mapsTo hz)).comp (u.analytic _ hz)⟩

private def pullbackFunction (f : BoundedHolomorphic e) : BoundedHolomorphic d :=
  ⟨f.val.compContinuous ⟨u.mapOpen, u.continuous_mapOpen⟩,
    ⟨u.composite f, fun z ↦ (f.representative_eq (u.mapOpen z)).symm⟩⟩

private theorem pullbackFunction_norm_le (f : BoundedHolomorphic e) : ‖u.pullbackFunction f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_le (norm_nonneg f) |>.mpr (fun z ↦ f.val.norm_coe_le_norm (u.mapOpen z))

/-- Pullback by a polydisk map does not increase the scalar supremum norm. -/
def pullback : BoundedHolomorphic e →L[ℂ] BoundedHolomorphic d :=
  LinearMap.mkContinuous
    { toFun := u.pullbackFunction
      map_add' := fun _ _ ↦ Subtype.ext <| BoundedContinuousFunction.ext (fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext <| BoundedContinuousFunction.ext (fun _ ↦ rfl) }
    1 (fun f ↦ by simpa only [one_mul] using u.pullbackFunction_norm_le f)

@[simp] theorem pullback_apply (f : BoundedHolomorphic e) (z : OpenPolydisk d) :
    (u.pullback f).val z = f.val (u.mapOpen z) :=
  rfl

theorem pullback_norm_le (f : BoundedHolomorphic e) : ‖u.pullback f‖ ≤ ‖f‖ :=
  u.pullbackFunction_norm_le f

/-- Maps inverse on the polydisks induce inverse scalar-norm isometries. -/
theorem pullback_norm_eq (v : PolydiskMap e d) (h : ∀ z : OpenPolydisk e, u.mapOpen (v.mapOpen z) = z)
    (f : BoundedHolomorphic e) : ‖u.pullback f‖ = ‖f‖ := by
  refine le_antisymm (u.pullback_norm_le f) ?_
  have he : v.pullback (u.pullback f) = f := by
    apply Subtype.ext
    exact BoundedContinuousFunction.ext (fun z ↦ by simp [h])
  calc
    ‖f‖ = ‖v.pullback (u.pullback f)‖ := congrArg norm he.symm
    _ ≤ ‖u.pullback f‖ := v.pullback_norm_le _

end PolydiskMap
end Tridisk.UniformQuotient


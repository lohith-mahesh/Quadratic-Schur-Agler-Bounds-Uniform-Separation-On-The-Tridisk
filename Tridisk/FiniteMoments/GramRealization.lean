import Tridisk.FiniteMoments.GramDescent
import Tridisk.Foundations.Norms
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hilbert realization of a finite moment matrix

The descended sesquilinear form makes the Gram quotient a finite-dimensional
Hilbert space. Feasible shifts become a commuting tuple of contractions.
-/

namespace Tridisk.FiniteMoments

open Matrix
open scoped Matrix ComplexOrder

variable {d N : ℕ} {G : Gram d N}

private noncomputable def gramInner (G : Gram d N) (x y : Vectors d N) : ℂ :=
  star x ⬝ᵥ G *ᵥ y

private theorem gramInner_swap (hG : G.PosSemidef) (x y : Vectors d N) :
    star (gramInner G y x) = gramInner G x y := by
  simp only [gramInner, ← star_dotProduct_star, Matrix.star_mulVec, hG.isHermitian.eq,
    ← Matrix.dotProduct_mulVec, star_star]

private theorem gramInner_right_congr {x y z : Vectors d N}
    (h : x - y ∈ gramKernel G) : gramInner G z x = gramInner G z y := by
  change G *ᵥ (x - y) = 0 at h
  have hxy := sub_eq_zero.mp (by simpa only [Matrix.mulVec_sub] using h)
  simp only [gramInner, hxy]

private noncomputable def quotientInner (hG : G.PosSemidef) (x y : GramSpace G) : ℂ :=
  Quotient.liftOn₂ x y (gramInner G) fun x y x' y' hx hy => by
    have hright := gramInner_right_congr (G := G) (z := x')
      ((gramKernel G).quotientRel_def.mp hy)
    have hleft := gramInner_right_congr (G := G) (z := y)
      ((gramKernel G).quotientRel_def.mp hx)
    rw [← gramInner_swap hG x y, hleft, gramInner_swap hG x' y, hright]

private theorem quotientInner_mk (hG : G.PosSemidef) (x y : Vectors d N) :
    quotientInner hG (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      star x ⬝ᵥ G *ᵥ y := rfl

private theorem re_quotientInner (hG : G.PosSemidef) (x : GramSpace G) :
    (quotientInner hG x x).re = quotientEnergy hG x := by
  obtain ⟨a, rfl⟩ := (gramKernel G).mkQ_surjective x
  rfl

/-- The Gram quotient as a normed space, distinguished by its Gram metric. -/
def GramHilbert (_hG : G.PosSemidef) := GramSpace G

noncomputable instance (hG : G.PosSemidef) : AddCommGroup (GramHilbert hG) :=
  inferInstanceAs (AddCommGroup (GramSpace G))

noncomputable instance (hG : G.PosSemidef) : Module ℂ (GramHilbert hG) :=
  inferInstanceAs (Module ℂ (GramSpace G))

noncomputable instance (hG : G.PosSemidef) : Module.Finite ℂ (GramHilbert hG) :=
  inferInstanceAs (Module.Finite ℂ (GramSpace G))

private noncomputable def gramCore (hG : G.PosSemidef) :
    InnerProductSpace.Core ℂ (GramHilbert hG) where
  inner := quotientInner hG
  conj_inner_symm x y := by
    obtain ⟨a, rfl⟩ := (gramKernel G).mkQ_surjective x
    obtain ⟨b, rfl⟩ := (gramKernel G).mkQ_surjective y
    exact gramInner_swap hG a b
  re_inner_nonneg x := by
    change 0 ≤ (quotientInner hG x x).re
    rw [re_quotientInner]
    exact quotientEnergy_nonneg hG x
  add_left x y z := by
    obtain ⟨a, rfl⟩ := (gramKernel G).mkQ_surjective x
    obtain ⟨b, rfl⟩ := (gramKernel G).mkQ_surjective y
    obtain ⟨c, rfl⟩ := (gramKernel G).mkQ_surjective z
    change star (a + b) ⬝ᵥ G *ᵥ c = star a ⬝ᵥ G *ᵥ c + star b ⬝ᵥ G *ᵥ c
    rw [star_add, add_dotProduct]
  smul_left x y r := by
    obtain ⟨a, rfl⟩ := (gramKernel G).mkQ_surjective x
    obtain ⟨b, rfl⟩ := (gramKernel G).mkQ_surjective y
    change star (r • a) ⬝ᵥ G *ᵥ b = star r * (star a ⬝ᵥ G *ᵥ b)
    rw [star_smul, smul_dotProduct, smul_eq_mul]
  definite x hx := (quotientEnergy_eq_zero_iff hG x).mp (by
    rw [← re_quotientInner, hx]
    rfl)

noncomputable instance (hG : G.PosSemidef) : NormedAddCommGroup (GramHilbert hG) :=
  (gramCore hG).toNormedAddCommGroup

noncomputable instance (hG : G.PosSemidef) : InnerProductSpace ℂ (GramHilbert hG) :=
  InnerProductSpace.ofCore (gramCore hG)

instance (hG : G.PosSemidef) : CompleteSpace (GramHilbert hG) :=
  FiniteDimensional.complete ℂ _

theorem gramHilbert_norm_sq (hG : G.PosSemidef) (x : GramHilbert hG) :
    ‖x‖ ^ 2 = quotientEnergy hG x := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact re_quotientInner hG x

theorem gramHilbert_inner_mk (hG : G.PosSemidef) (x y : Vectors d N) :
    @inner ℂ (GramHilbert hG) _ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      star x ⬝ᵥ G *ᵥ y :=
  quotientInner_mk hG x y

noncomputable def hilbertShift (hG : IsFeasibleGram G) (i : Fin d) :
    Operator (GramHilbert hG.posSemidef) :=
  LinearMap.mkContinuous (quotientShift hG i) 1 <| by
    intro x
    let y : GramHilbert hG.posSemidef := quotientShift hG i x
    change ‖y‖ ≤ 1 * ‖x‖
    rw [one_mul]
    apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
    simpa only [← pow_two, gramHilbert_norm_sq] using quotientEnergy_shift_le hG i x

@[simp] theorem hilbertShift_apply (hG : IsFeasibleGram G) (i : Fin d)
    (x : GramHilbert hG.posSemidef) : hilbertShift hG i x = quotientShift hG i x := rfl

/-- The feasible Gram shifts constitute an admissible Schur–Agler test tuple. -/
noncomputable def gramTuple (hG : IsFeasibleGram G) :
    ContractionTuple d (GramHilbert hG.posSemidef) where
  operator := hilbertShift hG
  contractive i := LinearMap.mkContinuous_norm_le _ (by positivity) _
  commutes i j := by
    apply ContinuousLinearMap.ext
    exact LinearMap.congr_fun (quotientShift_commute hG i j)

/-- The class of the constant monomial. -/
noncomputable def gramUnit (hG : IsFeasibleGram G) : GramHilbert hG.posSemidef :=
  Submodule.Quotient.mk (constantVector d N)

theorem gramUnit_norm (hG : IsFeasibleGram G) : ‖gramUnit hG‖ = 1 := by
  have h : ‖gramUnit hG‖ ^ 2 = 1 :=
    (gramHilbert_norm_sq hG.posSemidef _).trans (quotientEnergy_constant hG)
  nlinarith [norm_nonneg (gramUnit hG)]

theorem hilbertWord_apply (hG : IsFeasibleGram G) (w : List (Fin d))
    (x : GramHilbert hG.posSemidef) :
    ((w.map (hilbertShift hG)).prod) x = quotientShiftProduct hG w x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, ih,
      hilbertShift_apply, quotientShiftProduct, LinearMap.comp_apply]

theorem hilbertWord_eq_zero (hG : IsFeasibleGram G) (w : List (Fin d))
    (h : N < w.length) : (w.map (hilbertShift hG)).prod = 0 := by
  ext x
  rw [hilbertWord_apply, quotientShiftProduct_eq_zero hG w h]
  rfl

theorem hilbertWord_unit_norm_sq (hG : IsFeasibleGram G) (w : List (Fin d)) :
    ‖((w.map (hilbertShift hG)).prod) (gramUnit hG)‖ ^ 2 =
      quotientEnergy hG.posSemidef (quotientShiftProduct hG w (gramUnit hG)) := by
  rw [gramHilbert_norm_sq, hilbertWord_apply]

end Tridisk.FiniteMoments

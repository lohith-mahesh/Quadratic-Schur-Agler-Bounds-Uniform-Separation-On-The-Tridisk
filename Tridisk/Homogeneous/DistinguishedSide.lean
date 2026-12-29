import Tridisk.Homogeneous.TorusTriangles
import Tridisk.Homogeneous.TriangleZeroSide
import Tridisk.Homogeneous.RealLeadingPhase
import Tridisk.Homogeneous.TriangleCoordinates
import Mathlib.Data.Fin.Tuple.Basic

/-! Indexed weighted torus paths and their phase-aligned zeros. -/

namespace Tridisk

open scoped Matrix
open ComplexConjugate

/-- The torus imaginary pairing is a continuous rotation-invariant test. -/
noncomputable def leadingPairTest (R : Matrix (Fin 3) (Fin 3) ℂ) (z : Fin 3 → ℂ) : ℝ :=
  ((R *ᵥ z) 0 * conj ((R *ᵥ z) 1)).im

theorem leadingPairTest_continuous (R : Matrix (Fin 3) (Fin 3) ℂ) :
    Continuous (leadingPairTest R) := by
  have hc (i : Fin 3) : Continuous (fun z : Fin 3 → ℂ => (R *ᵥ z) i) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  exact Complex.continuous_im.comp ((hc 0).mul (Complex.continuous_conj.comp (hc 1)))

theorem leadingPairTest_rotation (R : Matrix (Fin 3) (Fin 3) ℂ)
    (u : ℂ) (z : Fin 3 → ℂ) (hu : ‖u‖ = 1) :
    leadingPairTest R (u • z) = leadingPairTest R z := by
  have hm : u * conj u = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hu]; norm_num
  unfold leadingPairTest
  rw [Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  congr 1
  calc
    (u * (R *ᵥ z) 0) * (conj u * conj ((R *ᵥ z) 1)) =
      (u * conj u) * ((R *ᵥ z) 0 * conj ((R *ᵥ z) 1)) := by ring
    _ = _ := by rw [hm, one_mul]

private def insertTriple (j : Fin 3) (v : ℂ × ℂ × ℂ) : Fin 3 → ℂ :=
  Fin.insertNth j v.1 ![v.2.1, v.2.2]

private theorem insertTriple_recover (j : Fin 3) (z : Fin 3 → ℂ) :
    insertTriple j (z j,z (j.succAbove 0),z (j.succAbove 1)) = z := by
  apply (Fin.insertNth_eq_iff).mpr
  exact ⟨rfl, by funext i; fin_cases i <;> rfl⟩

private theorem insertTriple_norm (j : Fin 3) {x y z : ℂ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    insertTriple j (x,y,z) ∈ Torus 3 := by
  intro i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simpa [insertTriple] using hx
  · rw [insertTriple, Fin.insertNth_apply_succAbove]
    fin_cases k <;> assumption

private theorem insertTriple_continuous (j : Fin 3) : Continuous (insertTriple j) := by
  apply continuous_pi
  intro i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simpa only [insertTriple, Fin.insertNth_apply_same] using (continuous_fst :
      Continuous (fun z : ℂ × ℂ × ℂ => z.1))
  · simp only [insertTriple, Fin.insertNth_apply_succAbove]
    fin_cases k
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

private theorem insertTriple_smul (j : Fin 3) (u x y z : ℂ) :
    insertTriple j (u*x,u*y,u*z) = u • insertTriple j (x,y,z) := by
  funext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · simp [insertTriple]
  · fin_cases k <;> simp [insertTriple]

private theorem third_coordinate_insertTriple (R : Matrix (Fin 3) (Fin 3) ℂ)
    (j : Fin 3) (x y z : ℂ) :
    (R *ᵥ insertTriple j (x,y,z)) 2 =
      R 2 j*x + R 2 (j.succAbove 0)*y + R 2 (j.succAbove 1)*z := by
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_two]
  simp [insertTriple, add_assoc]

/-- Every distinguished side admits a phase-aligned torus point when the
three coefficients are nonzero and the opposite-sign closures are given. -/
theorem exists_distinguished_side_point
    (R : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) (hR : ∀ i, R 2 i ≠ 0)
    (z₁ z₂ : Torus 3) (hy₁ : (R *ᵥ z₁.val) 2 = 0) (hy₂ : (R *ᵥ z₂.val) 2 = 0)
    (hm : leadingPairTest R z₁.val ≤ 0) (hp : 0 ≤ leadingPairTest R z₂.val) :
    ∃ (z : Torus 3) (h : ℝ), 0 ≤ h ∧ h ≤ (∑ i, ‖R 2 i‖) - 2*‖R 2 j‖ ∧
      leadingPairTest R z.val = 0 ∧ R 2 j * z.val j = -(‖R 2 j‖ : ℂ) ∧
      (R *ᵥ z.val) 2 = (h : ℂ) := by
  let F : ℂ × ℂ × ℂ → ℝ := leadingPairTest R ∘ insertTriple j
  have hF : Continuous F := (leadingPairTest_continuous R).comp (insertTriple_continuous j)
  have hr (u x y z : ℂ) (hu : ‖u‖ = 1) : F (u*x,u*y,u*z) = F (x,y,z) := by
    exact (congrArg (leadingPairTest R) (insertTriple_smul j u x y z)).trans (leadingPairTest_rotation R u _ hu)
  have hclose (z : Torus 3) (hz : (R *ᵥ z.val) 2 = 0) :
      R 2 j * z.val j + R 2 (j.succAbove 0) * z.val (j.succAbove 0) +
      R 2 (j.succAbove 1) * z.val (j.succAbove 1) = 0 := by
    rw [← third_coordinate_insertTriple, insertTriple_recover, hz]
  obtain ⟨x,y,z,hx,hy,hz,hf,h,hh,hh',hA,hY⟩ :=
    exists_weighted_triangle_zero (R 2 j) (R 2 (j.succAbove 0)) (R 2 (j.succAbove 1))
      (hR _) (hR _) (hR _) F hF hr
      (z₁.property j) (z₁.property _) (z₁.property _) (z₂.property j) (z₂.property _) (z₂.property _)
      (hclose z₁ hy₁) (hclose z₂ hy₂)
      (by dsimp [F]; rwa [insertTriple_recover])
      (by dsimp [F]; rwa [insertTriple_recover])
  refine ⟨⟨insertTriple j (x,y,z), insertTriple_norm j hx hy hz⟩, h, hh, ?_, hf, ?_, ?_⟩
  · rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_two]
    linarith
  · simpa [insertTriple] using hA
  · rw [third_coordinate_insertTriple]
    exact hY

/-- A zero side allows a zero of the rotation-invariant test on the
third-row kernel itself. -/
theorem exists_degenerate_side_point
    (R : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) (hj : R 2 j = 0)
    (hnz : ∃ k, R 2 k ≠ 0)
    (z₁ z₂ : Torus 3) (hy₁ : (R *ᵥ z₁.val) 2 = 0) (hy₂ : (R *ᵥ z₂.val) 2 = 0)
    (hm : leadingPairTest R z₁.val ≤ 0) (hp : 0 ≤ leadingPairTest R z₂.val) :
    ∃ z : Torus 3, leadingPairTest R z.val = 0 ∧ (R *ᵥ z.val) 2 = 0 := by
  let A := R 2 (j.succAbove 0)
  let B := R 2 (j.succAbove 1)
  have hc (z : Torus 3) (hz : (R *ᵥ z.val) 2 = 0) :
       A * z.val (j.succAbove 0) + B * z.val (j.succAbove 1) = 0 := by
    have H := third_coordinate_insertTriple R j (z.val j) (z.val (j.succAbove 0)) (z.val (j.succAbove 1))
    rw [insertTriple_recover, hz, hj, zero_mul, zero_add] at H
    exact H.symm
  have ha : A ≠ 0 := by
    intro ha
    have hb : B = 0 := by
      have H := hc z₁ hy₁
      rw [ha, zero_mul, zero_add] at H
      have hzn : z₁.val (j.succAbove 1) ≠ 0 := by
        intro he
        have hnorm := z₁.property (j.succAbove 1)
        simp [he] at hnorm
      exact (mul_eq_zero.mp H).resolve_right hzn
    obtain ⟨k,hk⟩ := hnz
    apply hk
    refine Fin.succAboveCases j hj (fun i => ?_) k
    fin_cases i <;> assumption
  let F (v : ℂ × ℂ × ℂ) : ℝ := leadingPairTest R (insertTriple j (v.2.2,v.1,v.2.1))
  have hF : Continuous F :=
    ((leadingPairTest_continuous R).comp (insertTriple_continuous j)).comp
      ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hr (u x y z : ℂ) (hu : ‖u‖ = 1) : F (u*x,u*y,u*z) = F (x,y,z) :=
    (congrArg (leadingPairTest R) (insertTriple_smul j u z x y)).trans (leadingPairTest_rotation R u _ hu)
  obtain ⟨z,hz,hzero⟩ := exists_zero_side_triangle_zero A B ha F hF hr
    (z₁.property _) (z₁.property _) (z₁.property _) (z₂.property _) (z₂.property _)
    (hc z₁ hy₁) (hc z₂ hy₂)
    (by dsimp [F]; rwa [insertTriple_recover])
    (by dsimp [F]; rwa [insertTriple_recover])
  refine ⟨⟨insertTriple j (z,z₁.val (j.succAbove 0),z₁.val (j.succAbove 1)),
    insertTriple_norm j hz (z₁.property _) (z₁.property _)⟩, hzero, ?_⟩
  rw [third_coordinate_insertTriple, hj, zero_mul, zero_add]
  exact hc z₁ hy₁

end Tridisk

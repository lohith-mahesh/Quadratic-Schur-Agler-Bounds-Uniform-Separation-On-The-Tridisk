import Tridisk.ContactGeometry.SaturatedPinnedPositive
import Tridisk.FiniteMoments.PinnedNormAlgebra
import Tridisk.FiniteMoments.PinnedMaximum
import Tridisk.FiniteMoments.PinnedCoordinateChanges
import Tridisk.Homogeneous.TorusPolynomialIdentity
import Tridisk.Foundations.Constants

/-! The saturated linear bound for the two-degree pinned moment test. -/

namespace Tridisk.ContactGeometry

open MvPolynomial Matrix Complex Tridisk.FiniteMoments
open scoped ENNReal ComplexOrder ComplexConjugate InnerProductSpace InnerProduct Matrix.L2OpNorm

private theorem linearComponent_convex_mix (w : Fin 3 → ℝ) (t : ℝ) :
    linearComponent (fun i => (((1-t)*w i+t/3 : ℝ) : ℂ)) =
      ((1-t : ℝ) : ℂ) • linearComponent (fun i => (w i : ℂ)) +
        (t : ℂ) • linearComponent (fun _ : Fin 3 => (1/3 : ℂ)) := by
  unfold linearComponent
  rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,map_add,map_mul]
  rw [show C (↑t / 3 : ℂ) = C (t:ℂ)*C (1/3 : ℂ) by rw [← map_mul]; congr 1; ring]
  ring

private theorem quadraticPolynomial_smul (a : ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    quadraticPolynomial (a • B)=a • quadraticPolynomial B := by
  simp only [quadraticPolynomial,Matrix.smul_apply,smul_eq_mul,map_mul,
    Algebra.smul_def,MvPolynomial.algebraMap_eq,Finset.mul_sum,mul_assoc]

private theorem polydiskNorm_convexMix_le_one {d : ℕ} (p q : Polynomial d) (t : ℝ)
    (ht₀ : 0≤t) (ht₁ : t≤1) (hp : polydiskNorm p≤1) (hq : polydiskNorm q≤1) :
    polydiskNorm (((1-t : ℝ) : ℂ) • p + (t:ℂ) • q) ≤ 1 := by
  unfold polydiskNorm
  apply iSup_le
  intro z
  have hpz := scalar_eval_le_one hp z.val z.property
  have hqz := scalar_eval_le_one hq z.val z.property
  rw [← ENNReal.ofReal_one,map_add,eval_scalar_smul,eval_scalar_smul]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ‖(↑(1-t:ℝ) : ℂ)*eval z.val p‖+‖(t:ℂ)*eval z.val q‖ := norm_add_le _ _
    _ = (1-t)*‖eval z.val p‖+t*‖eval z.val q‖ := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht₁),
        abs_of_nonneg ht₀]
    _ ≤ (1-t)*1+t*1 := add_le_add (mul_le_mul_of_nonneg_left hpz (sub_nonneg.mpr ht₁))
      (mul_le_mul_of_nonneg_left hqz ht₀)
    _ = 1 := by ring

/-- The aligned saturated linear face, allowing zero weights by an exact
convex approximation. -/
theorem pinned_saturated_aligned_linear_le {N : ℕ} (hN : 2≤N) (w : Fin 3 → ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (B : Matrix (Fin 3) (Fin 3) ℂ) (hB : B.IsSymm)
    (h : polydiskNorm (linearComponent (fun i => (w i : ℂ)) + quadraticPolynomial B) ≤ 1) :
    pinnedNorm N (linearComponent (fun i => (w i : ℂ)) + quadraticPolynomial B) ≤
      ENNReal.ofReal (461/380) := by
  let p := linearComponent (fun i => (w i : ℂ)) + quadraticPolynomial B
  let q : Polynomial 3 := linearComponent (fun _ => (1/3 : ℂ))
  have hq : polydiskNorm q ≤ 1 := by
    have hn : (∑ _ : Fin 3, ‖(1/3 : ℂ)‖)=1 := by norm_num [Fin.sum_univ_three,norm_div]
    rw [linearComponent_scalarNorm,hn,ENNReal.ofReal_one]
  obtain ⟨G,hG,hGnorm⟩ := pinnedNorm_attains N p
  rw [hGnorm]
  apply ENNReal.ofReal_le_ofReal
  let F (t : ℝ) := ‖(((1-t : ℝ) : ℂ) • pinnedMomentVector hG p +
      (t : ℂ) • pinnedMomentVector hG q)‖
  have cF : Continuous F := by dsimp [F]; fun_prop
  have hF (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) : F t ≤ 461/380 := by
    let w' (i : Fin 3) := (1-t)*w i+t/3
    let B' := ((1-t : ℝ) : ℂ) • B
    have hw' (i : Fin 3) : 0<w' i :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hw i)) (div_pos ht.1 (by norm_num))
    have hW' : ∑ i,w' i=1 := by
      simp only [w',Finset.sum_add_distrib,← Finset.mul_sum,hW,mul_one,Fin.sum_univ_three]
      ring
    have hp' : linearComponent (fun i => (w' i : ℂ)) + quadraticPolynomial B' =
        (((1-t : ℝ) : ℂ) • p + (t : ℂ) • q) := by
      rw [show linearComponent (fun i => (w' i : ℂ)) = _ from linearComponent_convex_mix w t]
      simp only [p,q,B',quadraticPolynomial_smul,smul_add]
      abel
    have h' : polydiskNorm (linearComponent (fun i => (w' i : ℂ)) + quadraticPolynomial B') ≤ 1 := by
      rw [hp']
      exact polydiskNorm_convexMix_le_one p q t ht.1.le ht.2 h hq
    have hf := pinned_saturated_positive_moment_le hG hN w' hw' hW' B' (hB.smul _) h'
    have he := congrArg (fun e : Polynomial 3 => ‖pinnedMomentVector hG e‖) hp'
    simp only [pinnedMomentVector_add,pinnedMomentVector_smul] at he
    simp only [pinnedMomentVector_add] at hf
    exact he.symm.trans_le hf
  have hk : (0:ℝ) ∈ closure (Set.Ioc 0 1) := by rw [closure_Ioc (by norm_num)]; simp
  have h0 := (isClosed_le cF continuous_const).closure_subset_iff.mpr hF hk
  change F 0≤461/380 at h0
  simpa [F] using h0

/-- The normalized zero-constant face with saturated linear part. -/
theorem pinned_saturated_linear_le {N : ℕ} (hN : 2≤N) (l : Fin 3 → ℂ)
    (B : Matrix (Fin 3) (Fin 3) ℂ) (hB : B.IsSymm)
    (h : polydiskNorm (linearComponent l + quadraticPolynomial B) ≤ 1)
    (hl : polydiskNorm (linearComponent l) = 1) :
    pinnedNorm N (linearComponent l + quadraticPolynomial B) ≤ ENNReal.ofReal (461/380) := by
  let p := linearComponent l + quadraticPolynomial B
  let w (i : Fin 3) := ‖l i‖
  let φ (i : Fin 3) := aligningPhase (l i)
  let A : Matrix (Fin 3) (Fin 3) ℂ := fun i j => B i j*φ i*φ j
  have hA : A.IsSymm := Matrix.IsSymm.ext (fun i j => by dsimp [A]; rw [hB.apply i j]; ring)
  have hφ (i : Fin 3) : ‖φ i‖=1 := aligningPhase_unit _
  have hW : ∑ i,w i=1 := by
    rw [linearComponent_scalarNorm] at hl
    have hn := congrArg ENNReal.toReal hl
    simpa [w,ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => norm_nonneg (l i)))] using hn
  have hp : coordinateScale φ p = linearComponent (fun i => (w i : ℂ)) + quadraticPolynomial A := by
    apply polynomial_eq_of_torus_eval_eq
    intro z
    rw [eval_coordinateScale]
    simp only [p,map_add,eval_linearComponent,eval_quadraticPolynomial]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; simp [φ,w]
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp [A]; ring
  have hrot : polydiskNorm (linearComponent (fun i => (w i : ℂ)) + quadraticPolynomial A) ≤ 1 := by
    rw [← hp,polydiskNorm_coordinateRotation p φ hφ]
    exact h
  change pinnedNorm N p ≤ _
  rw [← pinnedNorm_coordinateRotation N p φ hφ, hp]
  exact pinned_saturated_aligned_linear_le hN w (fun i => norm_nonneg _) hW A hA hrot

end Tridisk.ContactGeometry

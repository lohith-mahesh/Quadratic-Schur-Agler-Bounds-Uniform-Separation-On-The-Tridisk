import Tridisk.MixedDegree.SymmetricConstantScalarData
import Tridisk.MixedDegree.SymmetricConstantPairing
import Tridisk.MixedDegree.SymmetricConstantShapes
import Tridisk.MixedDegree.EquilateralPermutationOrbit
import Tridisk.MixedDegree.SymmetricLargeEnvelope
import Tridisk.FiniteMoments.PinnedCorners
import Tridisk.Foundations.TorusCoefficientBound

/-! Sharp comparison and equality for the full permutation-symmetric
degree-two family. The original zero-constant API is unchanged. -/

namespace Tridisk

open MvPolynomial FiniteMoments
open scoped ENNReal Matrix
open SymmetricLarge

private theorem fullSymmetric_nonzero_scalar {p : Polynomial 3} (hp : p ≠ 0) :
    0 < scalarNormReal p := by
  by_contra! h
  apply hp
  ext m
  have hm := coefficient_norm_le_of_torus_bound p m (show 0 ≤ (0:ℝ) from le_rfl)
    (fun z => (torus_eval_le_scalarNormReal p z).trans h)
  simpa only [coeff_zero] using norm_le_zero_iff.mp hm

private theorem fullSymmetric_main_shape (a b ℓ c : ℂ) (z w : ℂ)
    (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ‖c+(3*ℓ)*z*symmetricSliceMean w+(3*(a+2*b))*z^2*symmetricSliceMean w^2+
      (3*(a-b))*z^2*symmetricSliceVariance w‖ ≤
      scalarNormReal (fullSymmetricPolynomial a b ℓ c) := by
  have hh := fullSymmetric_torusBound a b ℓ c z w hz hw
  convert hh using 1
  congr 1
  simp [Fin.sum_univ_four,evaluation,symmetricSliceMean,symmetricSliceVariance]
  ring

private theorem fullSymmetric_free_of_envelope (a b ℓ c : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, ‖ζ‖=1 →
      ‖c+(3*ℓ)*(t:ℂ)*ζ+(3*(a+2*b))*(t:ℂ)^2*ζ^2‖ + ‖3*(a-b)‖*(1-t^2) ≤ B) :
    schurAglerNorm (homogeneousLift (fullSymmetricPolynomial a b ℓ c)) ≤ ENNReal.ofReal B := by
  let p := fullSymmetricPolynomial a b ℓ c
  have hp := fullSymmetricPolynomial_totalDegree_le a b ℓ c
  apply symmetricConstant_free_upper _ c (3*ℓ) (3*(a+2*b)) (3*(a-b)) B hB _ _ hbound
  · obtain ⟨A,_,hA⟩ := exists_symmetric_homogeneousLift p hp
    exact ⟨A,hA.symm⟩
  · intro z
    rw [homogeneousLift_fullSymmetricPolynomial]
    simp [fullSymmetricLiftMean,fullSymmetricLiftVariance]
    ring

private theorem fullSymmetric_large_envelope (a b ℓ c : ℂ) (t : ℝ)
    (htt : 1/7 ≤ t) (ht : t ≤ 1) (g : ℂ) (hg : ‖g‖=1) :
    ‖c+(3*ℓ)*(t:ℂ)*g+(3*(a+2*b))*(t:ℂ)^2*g^2‖ + ‖3*(a-b)‖*(1-t^2) ≤
      (123/100 : ℝ)*scalarNormReal (fullSymmetricPolynomial a b ℓ c) := by
  let C : Fin 4 → ℂ := ![c,3*ℓ,3*(a+2*b),3*(a-b)]
  simpa [C] using large_envelope C _ t ENNReal.toReal_nonneg htt ht
    (fullSymmetric_coeffBound a b ℓ c) (fullSymmetric_torusBound a b ℓ c) g hg

private theorem fullSymmetric_free_upper (a b ℓ c : ℂ) :
    schurAglerNorm (homogeneousLift (fullSymmetricPolynomial a b ℓ c)) ≤
      ENNReal.ofReal gamma * polydiskNorm (fullSymmetricPolynomial a b ℓ c) := by
  let S := scalarNormReal (fullSymmetricPolynomial a b ℓ c)
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hγ : (1 : ℝ) ≤ gamma := by linarith only [gamma_bounds.1]
  have hcut : (123/100 : ℝ) ≤ gamma := by linarith only [gamma_bounds.1]
  rw [← ofReal_scalarNormReal,← ENNReal.ofReal_mul gamma_pos.le]
  apply fullSymmetric_free_of_envelope _ _ _ _ (gamma*S) (mul_nonneg gamma_pos.le hS)
  intro t ht ht' z hz
  by_cases hk : ‖3*(a-b)‖ ≤ ‖3*(a+2*b)‖
  · exact (symmetricConstant_dominant_mean c (3*ℓ) (3*(a+2*b)) (3*(a-b)) S hS hk
      (fullSymmetric_scalar_allEqual a b ℓ c) t ht ht' z hz).trans
      (by simpa using mul_le_mul_of_nonneg_right hγ hS)
  by_cases htL : t ≤ 1/7
  · have hh := symmetricConstant_small_envelope c (3*ℓ) (3*(a+2*b)) (3*(a-b)) S t
      (le_of_not_ge hk) ht htL (fullSymmetric_main_shape a b ℓ c) z hz
    linarith only [hh, norm_nonneg c,norm_nonneg (3*ℓ)]
  · exact (fullSymmetric_large_envelope a b ℓ c t (le_of_not_ge htL) ht' z hz).trans
      (mul_le_mul_of_nonneg_right hcut hS)

/-- The full symmetric sharp upper bound, including a nonzero constant, in
the stronger free-lift norm. -/
theorem fullPermutationSymmetric_free_upper (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), rename σ p = p) :
    schurAglerNorm (homogeneousLift p) ≤ ENNReal.ofReal gamma * polydiskNorm p := by
  obtain ⟨a,b,ℓ,c,rfl⟩ := exists_fullSymmetricPolynomial p hp hperm
  exact fullSymmetric_free_upper a b ℓ c

private theorem fullSymmetric_free_forces_homogeneous_equality (a b ℓ c : ℂ)
    (hn : fullSymmetricPolynomial a b ℓ c ≠ 0)
    (he : schurAglerNorm (homogeneousLift (fullSymmetricPolynomial a b ℓ c)) =
      ENNReal.ofReal gamma * polydiskNorm (fullSymmetricPolynomial a b ℓ c)) :
    c = 0 ∧ ℓ = 0 ∧ ‖3*(a-b)‖ = gamma * scalarNormReal (fullSymmetricPolynomial a b ℓ c) ∧
      ‖3*(a+2*b)‖ < ‖3*(a-b)‖ := by
  let S := scalarNormReal (fullSymmetricPolynomial a b ℓ c)
  have hS : 0 < S := fullSymmetric_nonzero_scalar hn
  have hγS : 0 < gamma*S := mul_pos gamma_pos hS
  have hcut : (123/100 : ℝ)*S < gamma*S :=
    mul_lt_mul_of_pos_right (by linarith only [gamma_bounds.1]) hS
  have hbase : ENNReal.ofReal (gamma*S) =
      ENNReal.ofReal gamma * polydiskNorm (fullSymmetricPolynomial a b ℓ c) := by
    rw [ENNReal.ofReal_mul gamma_pos.le,ofReal_scalarNormReal]
  have impossible (B : ℝ) (hB : 0 ≤ B) (hB' : B < gamma*S)
      (hb : schurAglerNorm (homogeneousLift (fullSymmetricPolynomial a b ℓ c)) ≤
        ENNReal.ofReal B) : False := by
    rw [he,←hbase] at hb
    exact (not_le_of_gt hB') ((ENNReal.ofReal_le_ofReal_iff hB).mp hb)
  have hk : ‖3*(a+2*b)‖ < ‖3*(a-b)‖ := by
    by_contra! hk
    apply impossible S hS.le (by
      have hM := mul_lt_mul_of_pos_right (show (1:ℝ) < gamma by linarith only [gamma_bounds.1]) hS
      simpa using hM)
    apply fullSymmetric_free_of_envelope _ _ _ _ S hS.le
    exact symmetricConstant_dominant_mean c (3*ℓ) (3*(a+2*b)) (3*(a-b)) S hS.le hk
      (fullSymmetric_scalar_allEqual a b ℓ c)
  have hzero : c = 0 ∧ ℓ = 0 := by
    by_contra hz
    let g := ‖c‖/50 + ‖3*ℓ‖/140
    have hg : 0 < g := by
      by_cases hc : c = 0
      · have hl : ℓ ≠ 0 := fun hl => hz ⟨hc,hl⟩
        have hm : (3 : ℂ)*ℓ ≠ 0 := mul_ne_zero (by norm_num) hl
        have hp := norm_pos_iff.mpr hm
        dsimp [g]
        rw [hc,norm_zero,zero_div,zero_add]
        exact div_pos hp (by norm_num)
      · dsimp [g]
        exact add_pos_of_pos_of_nonneg (div_pos (norm_pos_iff.mpr hc) (by norm_num)) (by positivity)
    let B := max ((123/100 : ℝ)*S) (gamma*S-g)
    have hB : 0 ≤ B := (by positivity : 0 ≤ (123/100 : ℝ)*S).trans (le_max_left _ _)
    apply impossible B hB (max_lt hcut (by dsimp [g] at hg ⊢; linarith only [hg]))
    apply fullSymmetric_free_of_envelope _ _ _ _ B hB
    intro t ht ht' z hz
    by_cases htl : t ≤ 1/7
    · have H := symmetricConstant_small_envelope c (3*ℓ) (3*(a+2*b)) (3*(a-b)) S t
        hk.le ht htl (fullSymmetric_main_shape a b ℓ c) z hz
      refine le_trans ?_ (le_max_right _ _)
      dsimp [g]
      linarith only [H]
    · exact (fullSymmetric_large_envelope a b ℓ c t (le_of_not_ge htl) ht' z hz).trans
        (le_max_left _ _)
  refine ⟨hzero.1,hzero.2,le_antisymm (fullSymmetric_scalar_K_le a b ℓ c) ?_,hk⟩
  by_contra! hd
  let B := max ((123/100 : ℝ)*S) ‖3*(a-b)‖
  have hB : 0 ≤ B := (norm_nonneg _).trans (le_max_right _ _)
  apply impossible B hB (max_lt hcut hd)
  apply fullSymmetric_free_of_envelope _ _ _ _ B hB
  intro t ht ht' z hz
  by_cases htl : t ≤ 1/7
  · refine le_trans ?_ (le_max_right _ _)
    have ht2 : 0 ≤ t^2 := sq_nonneg _
    rw [hzero.1,hzero.2]
    simp only [mul_zero,zero_mul,zero_add,norm_mul,norm_pow,hz,one_pow,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    have hscaled := mul_le_mul_of_nonneg_right hk.le ht2
    simp only [norm_mul] at hscaled
    nlinarith only [hscaled]
  · exact (fullSymmetric_large_envelope a b ℓ c t (le_of_not_ge htl) ht' z hz).trans
      (le_max_left _ _)

/-- Free-lift equality within the full symmetric family occurs precisely at
nonzero scalar multiples of the equilateral polynomial. -/
theorem fullPermutationSymmetric_free_equality_iff (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (hn : p ≠ 0)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), rename σ p = p) :
    schurAglerNorm (homogeneousLift p) = ENNReal.ofReal gamma * polydiskNorm p ↔
      ∃ c : ℂ, c ≠ 0 ∧ p = C c * equilateralPolynomial := by
  constructor
  · intro he
    obtain ⟨a,b,ℓ,c,rfl⟩ := exists_fullSymmetricPolynomial p hp hperm
    obtain ⟨hc,hl,hK,hHK⟩ := fullSymmetric_free_forces_homogeneous_equality a b ℓ c hn he
    subst c; subst ℓ
    have hq : fullSymmetricPolynomial a b 0 0 = quadraticPolynomial (symmetricCoefficients a b) := by
      simp [fullSymmetricPolynomial,symmetricMixedPolynomial]
    rw [hq] at hn hperm hK ⊢
    have hA : Matrix.IsSymm (symmetricCoefficients a b : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext i j
      simp [symmetricCoefficients,Matrix.transpose_apply,eq_comm]
    have hKN : ‖3*(a-b)‖ = 3*‖a-b‖ := by rw [norm_mul]; norm_num
    have hHN : ‖3*(a+2*b)‖ = 3*‖a+2*b‖ := by rw [norm_mul]; norm_num
    rw [hKN,hHN] at hHK
    have hab : ‖a+2*b‖ ≤ ‖a-b‖ := by linarith only [hHK]
    rw [hKN] at hK
    have heq := (homogeneous_equality_iff_equilateral_orbit _ hA hn).1
      (show schurAglerNorm (quadraticPolynomial (symmetricCoefficients a b)) =
          ENNReal.ofReal gamma * polydiskNorm (quadraticPolynomial (symmetricCoefficients a b)) by
        rw [symmetricPolynomial_schurAgler_eq,max_eq_right hab,hK,
          ENNReal.ofReal_mul gamma_pos.le,ofReal_scalarNormReal])
    exact equilateralPermutationOrbit heq hperm
  · rintro ⟨c,_,rfl⟩
    apply le_antisymm (fullPermutationSymmetric_free_upper _ hp hperm)
    rw [← equilateral_scalar_schurAgler_eq]
    exact (schurAglerNorm_le_pinnedNorm _ hp).trans (pinnedNorm_two_le_homogeneousLift _ hp)

/-- The pinned and actual comparisons, with the same equality orbit. -/
theorem fullPermutationSymmetric_pinned_upper (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), rename σ p = p) :
    pinnedNorm 2 p ≤ ENNReal.ofReal gamma * polydiskNorm p :=
  (pinnedNorm_two_le_homogeneousLift p hp).trans (fullPermutationSymmetric_free_upper p hp hperm)

theorem fullPermutationSymmetric_schurAgler_upper (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), rename σ p = p) :
    schurAglerNorm p ≤ ENNReal.ofReal gamma * polydiskNorm p :=
  (schurAglerNorm_le_pinnedNorm p hp).trans (fullPermutationSymmetric_pinned_upper p hp hperm)

theorem fullPermutationSymmetric_pinned_equality_iff (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (hn : p ≠ 0)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), rename σ p = p) :
    pinnedNorm 2 p = ENNReal.ofReal gamma * polydiskNorm p ↔
      ∃ c : ℂ, c ≠ 0 ∧ p = C c * equilateralPolynomial := by
  constructor
  · intro h
    apply (fullPermutationSymmetric_free_equality_iff p hp hn hperm).1
    have hl := pinnedNorm_two_le_homogeneousLift p hp
    rw [h] at hl
    exact le_antisymm (fullPermutationSymmetric_free_upper p hp hperm) hl
  · rintro ⟨c,_,rfl⟩
    apply le_antisymm (fullPermutationSymmetric_pinned_upper _ hp hperm)
    rw [← equilateral_scalar_schurAgler_eq]
    exact schurAglerNorm_le_pinnedNorm _ hp

theorem fullPermutationSymmetric_schurAgler_equality_iff (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (hn : p ≠ 0)
    (hperm : ∀ σ : Equiv.Perm (Fin 3), rename σ p = p) :
    schurAglerNorm p = ENNReal.ofReal gamma * polydiskNorm p ↔
      ∃ c : ℂ, c ≠ 0 ∧ p = C c * equilateralPolynomial := by
  constructor
  · intro h
    apply (fullPermutationSymmetric_pinned_equality_iff p hp hn hperm).1
    have hl := schurAglerNorm_le_pinnedNorm p hp
    rw [h] at hl
    exact le_antisymm (fullPermutationSymmetric_pinned_upper p hp hperm) hl
  · rintro ⟨c,_,rfl⟩
    exact equilateral_scalar_schurAgler_eq c

end Tridisk

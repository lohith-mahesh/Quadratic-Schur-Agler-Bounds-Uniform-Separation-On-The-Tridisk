import Tridisk.FiniteMoments.PinnedMaximum
import Tridisk.Foundations.CoordinateChanges

/-! Diagonal monomial scaling preserves pinned Gram feasibility for subunit
coordinate factors. Unimodular coordinate changes are therefore isometries. -/

namespace Tridisk.FiniteMoments

open Matrix MvPolynomial Complex
open scoped ENNReal ComplexOrder Matrix ComplexConjugate

variable {d N : ℕ}

private noncomputable def exponentFactor (r : Fin d → ℂ) (a : Exponent d) : ℂ :=
  ∏ i, r i ^ a i

@[simp] private theorem exponentFactor_zero (r : Fin d → ℂ) : exponentFactor r 0 = 1 := by
  simp [exponentFactor]

private theorem exponentFactor_add (r : Fin d → ℂ) (a b : Exponent d) :
    exponentFactor r (a+b)=exponentFactor r a*exponentFactor r b := by
  simp [exponentFactor,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

private theorem exponentFactor_coordinate (r : Fin d → ℂ) (i : Fin d) :
    exponentFactor r (coordinate i)=r i := by
  simp [exponentFactor,coordinate,pow_ite,Finset.prod_ite_eq']

private theorem scale_monomial (r : Fin d → ℂ) (a : Fin d →₀ ℕ) (c : ℂ) :
    coordinateScale r (monomial a c) = monomial a (exponentFactor r a*c) := by
  rw [coordinateScale,aeval_monomial,monomial_eq, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow, ← map_pow, Finset.prod_mul_distrib, ← map_prod, exponentFactor]
  rw [← mul_assoc, ← map_mul, mul_comm c]

private theorem coeff_scale (r : Fin d → ℂ) (p : Polynomial d) (a : Fin d →₀ ℕ) :
    coeff a (coordinateScale r p)=exponentFactor r a * coeff a p := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum,scale_monomial,coeff_sum,coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx,Ne.symm hx]
  · intro hx
    simp [MvPolynomial.not_mem_support_iff.mp hx]

private noncomputable def scalingDiagonal (r : Fin d → ℂ) : Gram d N := by
  classical
  exact Matrix.diagonal (fun a => exponentFactor r a.val)

private theorem scale_polyVector (r : Fin d → ℂ) (p : Polynomial d) :
    polynomialVector N (coordinateScale r p) =
      (scalingDiagonal r : Gram d N) *ᵥ polynomialVector N p := by
  classical
  funext a
  simp only [polynomialVector_apply,coeff_scale,scalingDiagonal,Matrix.mulVec_diagonal]
  have h : (Finsupp.equivFunOnFinite.symm a.val : Exponent d)=a.val :=
    Finsupp.equivFunOnFinite.apply_symm_apply a.val
  rw [h]

private theorem scalingDiagonal_comm_shift (r : Fin d → ℂ) (i : Fin d) (x : Vectors d N) :
    (scalingDiagonal r : Gram d N) *ᵥ vectorShift N i x =
      r i • vectorShift N i ((scalingDiagonal r : Gram d N) *ᵥ x) := by
  classical
  let D : Vectors d N →ₗ[ℂ] Vectors d N := (scalingDiagonal r : Gram d N).mulVecLin
  let S := vectorShift N i
  let L := D.comp S
  let R := r i • S.comp D
  change L x=R x
  suffices he : L=R by rw [he]
  apply (Pi.basisFun ℂ (DegreeBall d N)).ext
  intro a
  have ds (b : DegreeBall d N) (c : ℂ) :
      D (Pi.single b c)=Pi.single b (exponentFactor r b.val*c) := by
    ext k
    by_cases hb : k=b <;> simp [D,scalingDiagonal,mulVec_diagonal,Pi.single_apply,hb]
  simp only [Pi.basisFun_apply,L,R,LinearMap.comp_apply,LinearMap.smul_apply,S,ds,
    vectorShift_single,mul_one]
  by_cases ha : degree (a.val+coordinate i)≤N
  · let b : DegreeBall d N := ⟨a.val+coordinate i,ha⟩
    change D (match advance a (coordinate i) with | some k => Pi.single k 1 | none => 0) =
      r i • (match advance a (coordinate i) with
        | some k => Pi.single k (exponentFactor r a.val) | none => 0)
    have hb : advance a (coordinate i)=some b := by rw [advance,dif_pos ha]
    rw [hb,ds]
    have hc : exponentFactor r b.val=exponentFactor r a.val*r i := by
      change exponentFactor r (a.val+coordinate i)=_
      rw [exponentFactor_add,exponentFactor_coordinate]
    ext k
    by_cases hk : k=b <;> simp [Pi.single_apply,Pi.smul_apply,smul_eq_mul,hk,hc,mul_comm]
  · have hb : advance a (coordinate i)=none := by rw [advance,dif_neg ha]
    simp [hb]

private theorem gramEnergy_scale (G D : Gram d N) (x : Vectors d N) :
    gramEnergy (Dᴴ*G*D) x = gramEnergy G (D*ᵥx) := by
  unfold gramEnergy
  simp only [star_mulVec,dotProduct_mulVec,vecMul_vecMul]

private theorem gramEnergy_smul (G : Gram d N) (c : ℂ) (x : Vectors d N) :
    gramEnergy G (c • x)=‖c‖^2*gramEnergy G x := by
  unfold gramEnergy
  rw [star_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  rw [← mul_assoc,Complex.star_def,mul_comm (conj c) c,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem scaledGram_pinned (r : Fin d → ℂ) (hr : ∀ i,‖r i‖≤1)
    (G : Gram d N) (hG : IsPinnedGram G) :
    IsPinnedGram ((scalingDiagonal r : Gram d N)ᴴ*G*scalingDiagonal r) := by
  classical
  let D : Gram d N := scalingDiagonal r
  refine ⟨hG.posSemidef.conjTranspose_mul_mul_same D, ?_, ?_⟩
  · change (Dᴴ*G*D) (constantIndex d N) (constantIndex d N)=1
    have he : exponentFactor r (constantIndex d N).val=1 := exponentFactor_zero _
    simp [D,scalingDiagonal,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,
      he,hG.unitConstant]
  · intro i x hx
    rw [gramEnergy_scale,gramEnergy_scale]
    have hX : ∀ a : DegreeBall d N, N≤degree a.val→(D*ᵥx) a=0 := by
      intro a ha
      simp [D,scalingDiagonal,Matrix.mulVec_diagonal,hx a ha]
    rw [show D*ᵥvectorShift N i x=r i • vectorShift N i (D*ᵥx) from scalingDiagonal_comm_shift r i x,
      gramEnergy_smul]
    have hS := hG.shiftEnergy i (D*ᵥx) hX
    have hR := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (hr i)
    rw [one_pow] at hR
    exact (mul_le_of_le_one_left (gramEnergy_nonneg hG.posSemidef _) hR).trans hS

/-- Scaling each coordinate by a subunit number is contractive for the
pinned Gram norm at every cutoff. -/
theorem pinnedNorm_coordinateScale_le (N : ℕ) (p : Polynomial d) (r : Fin d → ℂ)
    (hr : ∀ i, ‖r i‖≤1) :
    pinnedNorm N (coordinateScale r p)≤pinnedNorm N p := by
  obtain ⟨G,hG,hNorm⟩ := pinnedNorm_attains N (coordinateScale r p)
  let D : Gram d N := scalingDiagonal r
  have hG' : IsPinnedGram (Dᴴ*G*D) := scaledGram_pinned r hr G hG
  have hE : ‖pinnedMomentVector hG (coordinateScale r p)‖=‖pinnedMomentVector hG' p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [pinnedMomentVector_norm_sq,pinnedMomentVector_norm_sq,scale_polyVector,gramEnergy_scale]
  rw [hNorm,hE]
  exact pinnedMoment_le_pinnedNorm hG' p

/-- Independent unimodular rotations preserve the pinned Gram norm. -/
theorem pinnedNorm_coordinateRotation (N : ℕ) (p : Polynomial d) (r : Fin d → ℂ)
    (hr : ∀ i, ‖r i‖=1) :
    pinnedNorm N (coordinateScale r p)=pinnedNorm N p := by
  apply le_antisymm (pinnedNorm_coordinateScale_le N p r (fun i => (hr i).le))
  let r' (i : Fin d) := conj (r i)
  have hR : (fun i => r' i*r i) = (1 : Fin d → ℂ) := by
    ext i
    rw [Pi.one_apply,show r' i*r i=r i*conj (r i) by dsimp [r']; ring,
      Complex.mul_conj, ← Complex.sq_norm, hr i]
    norm_num
  have hn := pinnedNorm_coordinateScale_le N (coordinateScale r p) r' (fun i => by simp [r',hr i])
  rwa [coordinateScale_comp,hR,coordinateScale_one] at hn

end Tridisk.FiniteMoments

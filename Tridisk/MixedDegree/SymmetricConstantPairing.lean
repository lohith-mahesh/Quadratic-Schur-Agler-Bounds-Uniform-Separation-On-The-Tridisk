import Tridisk.Foundations.QuadraticVariational
import Tridisk.Foundations.BidiskInequality
import Tridisk.Foundations.TorusMaximum
import Tridisk.MixedDegree.MissingMixedCoefficient

/-! The mean/variance upper estimate for free lifted symmetric quadratics. -/

namespace Tridisk

open scoped ENNReal Matrix BigOperators

private theorem pairing_eq_sum_evals {n : ℕ} {ι : Type} [Fintype ι]
    (A : Fin n → Fin n → ℂ) (u : Fin n → ι → ℂ) :
    quadraticPairing A u = ∑ k, MvPolynomial.eval (fun i => u i k) (quadraticPolynomial A) := by
  simp only [quadraticPairing,eval_quadraticPolynomial,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [Finset.sum_comm]

private theorem binary_columns_le {ι : Type} [Fintype ι]
    (c L H : ℂ) (x y : ι → ℂ) (S : ℝ)
    (hx : ∑ k, ‖x k‖^2 ≤ 1) (hy : ∑ k, ‖y k‖^2 ≤ 1) (hS : 0 ≤ S)
    (h : ∀ z : ℂ, ‖z‖=1 → ‖c+L*z+H*z^2‖ ≤ S) :
    ‖∑ k, (c*(x k)^2+L*x k*y k+H*(y k)^2)‖ ≤ S := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![c,L/2;L/2,H]
  have hEval (z : Fin 2 → ℂ) : MvPolynomial.eval z (quadraticPolynomial A) =
      c*z 0^2+L*z 0*z 1+H*z 1^2 := by
    rw [eval_quadraticPolynomial]
    simp [A,Fin.sum_univ_two]
    ring
  have hT : polydiskNorm (quadraticPolynomial A) ≤ ENNReal.ofReal S := by
    rw [polydiskNorm_eq_torusNorm]
    refine iSup_le fun z : Torus 2 => ENNReal.ofReal_le_ofReal ?_
    rw [hEval]
    have hne : z.val 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [z.property 0]; norm_num)
    rw [show c*z.val 0^2+L*z.val 0*z.val 1+H*z.val 1^2 =
      z.val 0^2*(c+L*(z.val 1/z.val 0)+H*(z.val 1/z.val 0)^2) by field_simp [hne] <;> ring,
      norm_mul,norm_pow,z.property 0,one_pow,one_mul]
    exact h _ (by rw [norm_div,z.property 1,z.property 0,div_one])
  let v : Fin 2 → ι → ℂ := ![x,y]
  have hv (i : Fin 2) : ∑ k, ‖v i k‖^2 ≤ 1 := by
    fin_cases i
    · exact hx
    · exact hy
  have hB := quadraticPairing_le_pairingNorm A v hv
  rw [← schurAglerNorm_quadraticPolynomial,schurAglerNorm_eq_polydiskNorm_bidisk,
    pairing_eq_sum_evals] at hB
  simp only [hEval] at hB
  exact (ENNReal.ofReal_le_ofReal_iff hS).1 (hB.trans hT)

private theorem symmetric_variance_norm_identity (x y z : ℂ) :
    let μ := (x+y+z)/3
    ‖x-μ‖^2+‖y-μ‖^2+‖z-μ‖^2 =
      ‖x‖^2+‖y‖^2+‖z‖^2-3*‖μ‖^2 := by
  dsimp only
  rw [show (x+y+z)/3 = ((1/3:ℝ):ℂ)*(x+y+z) by push_cast; ring]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,zero_add]
  ring

/-- Free lift upper bound from the pointwise binary-plus-variance envelope.
The distinguished homogenizing coordinate is numbered zero. -/
theorem symmetricConstant_free_upper (Q : Polynomial 4) (c L H K : ℂ) (S : ℝ) (hS : 0 ≤ S)
    (hQ : ∃ A : Fin 4 → Fin 4 → ℂ, Q = quadraticPolynomial A)
    (hEval : ∀ z : Fin 4 → ℂ,
      let μ := (z 1+z 2+z 3)/3
      MvPolynomial.eval z Q =
        c*(z 0)^2+L*z 0*μ+H*μ^2+K*((z 1^2+z 2^2+z 3^2)/3-μ^2))
    (hbound : ∀ t : ℝ, 0≤t → t≤1 → ∀ ζ : ℂ, ‖ζ‖=1 →
      ‖c+L*(t:ℂ)*ζ+H*(t:ℂ)^2*ζ^2‖ + ‖K‖*(1-t^2) ≤ S) :
    schurAglerNorm Q ≤ ENNReal.ofReal S := by
  obtain ⟨A,rfl⟩ := hQ
  rw [schurAglerNorm_quadraticPolynomial]
  refine sSup_le ?_
  rintro _ ⟨ι,hι,u,hu,rfl⟩
  letI := hι
  classical
  apply ENNReal.ofReal_le_ofReal
  let μ (k : ι) := (u 1 k+u 2 k+u 3 k)/3
  let t := Real.sqrt (∑ k, ‖μ k‖^2)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = ∑ k, ‖μ k‖^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hdev : (∑ k, (‖u 1 k-μ k‖^2+‖u 2 k-μ k‖^2+‖u 3 k-μ k‖^2)) ≤ 3*(1-t^2) := by
    have he : (∑ k, (‖u 1 k-μ k‖^2+‖u 2 k-μ k‖^2+‖u 3 k-μ k‖^2)) =
        (∑ k, ‖u 1 k‖^2)+(∑ k, ‖u 2 k‖^2)+(∑ k, ‖u 3 k‖^2)-3*(∑ k, ‖μ k‖^2) := by
      simp_rw [show ∀ k, ‖u 1 k-μ k‖^2+‖u 2 k-μ k‖^2+‖u 3 k-μ k‖^2 =
          ‖u 1 k‖^2+‖u 2 k‖^2+‖u 3 k‖^2-3*‖μ k‖^2
        from fun k => symmetric_variance_norm_identity (u 1 k) (u 2 k) (u 3 k)]
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
    rw [he,← ht2]
    linarith only [hu 1,hu 2,hu 3]
  have ht1 : t ≤ 1 := by
    apply (sq_le_sq₀ ht0 zero_le_one).mp
    have hd : 0 ≤ ∑ k, (‖u 1 k-μ k‖^2+‖u 2 k-μ k‖^2+‖u 3 k-μ k‖^2) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith only [hdev,hd]
  let y (k : ι) := μ k/(t:ℂ)
  have hy (k : ι) : (t:ℂ)*y k=μ k := by
    by_cases ht : t=0
    · have hm : ‖μ k‖^2 ≤ t^2 := by
        rw [ht2]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖μ j‖) (Finset.mem_univ k)
      rw [ht,zero_pow (by decide : (2:ℕ) ≠ 0)] at hm
      have he : ‖μ k‖=0 := sq_eq_zero_iff.mp (le_antisymm hm (sq_nonneg _))
      have hz : μ k=0 := norm_eq_zero.mp he
      simp [ht,hz]
    · dsimp [y]
      field_simp [Complex.ofReal_ne_zero.mpr ht]
  have hy1 : ∑ k, ‖y k‖^2 ≤ 1 := by
    by_cases ht : t=0
    · simp [y,ht]
    · simp only [y,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0,div_pow]
      simp only [div_eq_mul_inv,← Finset.sum_mul,← ht2,mul_inv_cancel₀ (pow_ne_zero 2 ht),le_rfl]
  let B := S-‖K‖*(1-t^2)
  have hB (ζ : ℂ) (hζ : ‖ζ‖=1) : ‖c+(L*(t:ℂ))*ζ+(H*(t:ℂ)^2)*ζ^2‖ ≤ B := by
    have hh := hbound t ht0 ht1 ζ hζ
    exact le_sub_iff_add_le.mpr hh
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 norm_one)
  have hBin := binary_columns_le c (L*(t:ℂ)) (H*(t:ℂ)^2) (u 0) y B (hu 0) hy1 hB0 hB
  have hBin' : ‖∑ k, (c*(u 0 k)^2+L*u 0 k*μ k+H*(μ k)^2)‖ ≤ B := by
    convert hBin using 2
    apply Finset.sum_congr rfl
    intro k _
    rw [← hy k]
    ring
  let W (k : ι) := ((u 1 k-μ k)^2+(u 2 k-μ k)^2+(u 3 k-μ k)^2)/3
  have hW : ‖∑ k,W k‖ ≤ 1-t^2 := by
    calc
      _ ≤ ∑ k, ‖W k‖ := norm_sum_le _ _
      _ ≤ ∑ k, ((‖u 1 k-μ k‖^2+‖u 2 k-μ k‖^2+‖u 3 k-μ k‖^2)/3) := by
        apply Finset.sum_le_sum
        intro k _
        rw [show ‖W k‖ = ‖(u 1 k-μ k)^2+(u 2 k-μ k)^2+(u 3 k-μ k)^2‖/3 by
          simp [W,norm_div]]
        apply (div_le_div_iff_of_pos_right (by norm_num : 0 < (3:ℝ))).mpr
        have hxy := norm_add_le ((u 1 k-μ k)^2) ((u 2 k-μ k)^2)
        have hxyz := norm_add_le ((u 1 k-μ k)^2+(u 2 k-μ k)^2) ((u 3 k-μ k)^2)
        simpa only [norm_pow] using hxyz.trans (add_le_add_right hxy _)
      _ ≤ _ := by
        simp only [div_eq_mul_inv,← Finset.sum_mul]
        linarith only [hdev]
  have hPair : quadraticPairing A u = (∑ k, (c*(u 0 k)^2+L*u 0 k*μ k+H*(μ k)^2)) +
      K*(∑ k,W k) := by
    rw [pairing_eq_sum_evals,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hEval]
    dsimp [W,μ]
    ring
  rw [hPair]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hv := mul_le_mul_of_nonneg_left hW (norm_nonneg K)
  dsimp [B] at hBin'
  linarith only [hBin',hv]

/-- In the branch in which the common-mean quadratic coefficient dominates,
the entire mean/variance envelope already lies below the scalar norm. -/
theorem symmetricConstant_dominant_mean (c L H K : ℂ) (S : ℝ) (hS : 0 ≤ S)
    (hK : ‖K‖ ≤ ‖H‖) (hT : ∀ z : ℂ, ‖z‖=1 → ‖c+L*z+H*z^2‖ ≤ S)
    (t : ℝ) (ht : 0≤t) (ht' : t≤1) (z : ℂ) (hz : ‖z‖=1) :
    ‖c+L*(t:ℂ)*z+H*(t:ℂ)^2*z^2‖ + ‖K‖*(1-t^2) ≤ S := by
  have hnorm : ‖(t:ℂ)*z‖ = t := by
    rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have h' := (quadraticSlice_interior_of_torus_norm c L H S hS hT ((t:ℂ)*z)
    (by rwa [hnorm])).2
  rw [hnorm,mul_pow] at h'
  have he : c+L*((t:ℂ)*z)+H*((t:ℂ)^2*z^2) = c+L*(t:ℂ)*z+H*(t:ℂ)^2*z^2 := by ring
  rw [he] at h'
  have htt : 0≤1-t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (show 0≤1+t by positivity)]
  linarith only [h',mul_le_mul_of_nonneg_right hK htt]

end Tridisk

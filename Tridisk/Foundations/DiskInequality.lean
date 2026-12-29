import Tridisk.Foundations.TorusMaximum
import Tridisk.Foundations.ScalarTests
import Tridisk.FiniteMoments.FejerApproximation
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The disk von Neumann inequality via a finite positive kernel for
nilpotent contractions and the Fejér approximation theorem. -/

namespace Tridisk

open scoped InnerProductSpace

theorem norm_smul_of_adjoint_sum {E ι : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (s : Finset ι)
    (B : ι → Operator E) (a : ι → ℂ) (L C : ℝ)
    (hB : ∑ j ∈ s, star (B j) * B j = (L : ℂ) • (1 : Operator E))
    (hL : 0 ≤ L) (hC : 0 ≤ C) (ha : ∀ j ∈ s, ‖a j‖ ≤ C) :
    ‖∑ j ∈ s, a j • (star (B j) * B j)‖ ≤ C * L := by
  have hsc (x : E) (hx : ‖x‖ = 1) : ∑ j ∈ s, ‖B j x‖ ^ 2 = L := by
    have hself (w : E) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
    have h := congrArg (fun A : Operator E => (⟪x, A x⟫_ℂ).re) hB
    simp only [ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hself,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right,
      Complex.re_ofReal_mul, hx, one_pow, mul_one] at h
    exact h
  apply norm_le_of_unit_corners _ (mul_nonneg hC hL)
  intro x y hx hy
  have hb (z : E) : ∀ j, 0 ≤ ‖B j z‖ := fun _ => norm_nonneg _
  have hcross : ∑ j ∈ s, ‖B j y‖ * ‖B j x‖ ≤ L := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun j _ => mul_nonneg (hb y j) (hb x j))) hL).mp
    calc
      (∑ j ∈ s, ‖B j y‖ * ‖B j x‖) ^ 2 ≤
          (∑ j ∈ s, ‖B j y‖ ^ 2) * (∑ j ∈ s, ‖B j x‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = L ^ 2 := by rw [hsc y hy, hsc x hx, pow_two]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    inner_sum, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ j ∈ s, ‖a j * ⟪B j y, B j x⟫_ℂ‖ ≤ ∑ j ∈ s, C * (‖B j y‖ * ‖B j x‖) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul (ha j hj) (norm_inner_le_norm _ _) (norm_nonneg _) hC
    _ = C * ∑ j ∈ s, ‖B j y‖ * ‖B j x‖ := (Finset.mul_sum ..).symm
    _ ≤ C * L := mul_le_mul_of_nonneg_left hcross hC

open ComplexConjugate

private theorem sum_root_pow {z : ℂ} {L k : ℕ} (hz : IsPrimitiveRoot z L)
    (hk : k < L) :
    ∑ j ∈ Finset.range L, (z ^ j) ^ k = if k = 0 then (L : ℂ) else 0 := by
  by_cases h0 : k = 0
  · simp [h0]
  rw [if_neg h0]
  simp_rw [← pow_mul, mul_comm _ k, pow_mul]
  have hz' : z ^ k ≠ 1 := fun he =>
    h0 (Nat.eq_zero_of_dvd_of_lt ((hz.pow_eq_one_iff_dvd k).mp he) hk)
  have htel := geom_sum_mul (z ^ k) L
  rw [← pow_mul, mul_comm k L, pow_mul, hz.pow_eq_one, one_pow, sub_self,
    mul_eq_zero] at htel
  exact htel.resolve_right (sub_ne_zero.mpr hz')

private theorem sum_root_orthogonal {z : ℂ} {L a b : ℕ} (hz : IsPrimitiveRoot z L)
    (ha : a < L) (hb : b < L) :
    ∑ j ∈ Finset.range L, (z ^ j) ^ a * (conj (z ^ j)) ^ b =
      if a = b then (L : ℂ) else 0 := by
  have hL : L ≠ 0 := Nat.ne_zero_of_lt ha
  have hunit (j : ℕ) : z ^ j * conj (z ^ j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz.norm'_eq_one hL,
      one_pow, one_pow, Complex.ofReal_one]
  rcases le_total b a with h | h
  · have hpow (j : ℕ) : (z ^ j) ^ a * (conj (z ^ j)) ^ b = (z ^ j) ^ (a - b) := by
      calc
        _ = (z ^ j) ^ (a - b) * ((z ^ j) * conj (z ^ j)) ^ b := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
        _ = _ := by rw [hunit, one_pow, mul_one]
    simp_rw [hpow]
    rw [sum_root_pow hz (lt_of_le_of_lt (Nat.sub_le _ _) ha)]
    by_cases hab : a = b
    · subst b; simp
    · have hn : a - b ≠ 0 := fun hz0 => hab (le_antisymm (Nat.sub_eq_zero_iff_le.mp hz0) h)
      simp [hab, hn]
  · have hpow (j : ℕ) : (z ^ j) ^ a * (conj (z ^ j)) ^ b = conj ((z ^ j) ^ (b - a)) := by
      calc
        _ = ((z ^ j) * conj (z ^ j)) ^ a * (conj (z ^ j)) ^ (b - a) := by
          rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le h]
        _ = (conj (z ^ j)) ^ (b - a) := by rw [hunit, one_pow, one_mul]
        _ = _ := (map_pow (conj : ℂ →+* ℂ) _ _).symm
    simp_rw [hpow]
    rw [← map_sum, sum_root_pow hz (lt_of_le_of_lt (Nat.sub_le _ _) hb)]
    by_cases hab : a = b
    · subst b; simp
    · have hn : b - a ≠ 0 := fun hz0 => hab (le_antisymm h (Nat.sub_eq_zero_iff_le.mp hz0))
      simp [hab, hn]

theorem sum_root_weighted_kernel {A : Type} [AddCommMonoid A]
    [Module ℂ A] {z : ℂ} {L N i : ℕ} (hz : IsPrimitiveRoot z L)
    (hi : i < L) (hN : N ≤ L) (v : ℕ → A) :
    ∑ j ∈ Finset.range L, (z ^ j) ^ i •
        (∑ k ∈ Finset.range N, (conj (z ^ j)) ^ k • v k) =
      if i < N then (L : ℂ) • v i else 0 := by
  classical
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  calc
    _ = ∑ k ∈ Finset.range N, (if i = k then (L : ℂ) else 0) • v k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [sum_root_orthogonal hz hi ((Finset.mem_range.mp hk).trans_le hN)]
    _ = _ := by
      by_cases hn : i < N <;>
        simp [hn, apply_ite, Finset.sum_ite_eq', Finset.mem_range]

private theorem exists_contraction_defect_factor {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : Operator E) (hT : ‖T‖ ≤ 1) :
    ∃ D : Operator E, star D * D = 1 - star T * T := by
  let A : Operator E := 1 - star T * T
  have hA : A.IsPositive := by
    refine ⟨by simp [A, IsSelfAdjoint], fun x => ?_⟩
    have hself (w : E) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
    change 0 ≤ (⟪A x, x⟫_ℂ).re
    simp only [A, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      inner_sub_left, ContinuousLinearMap.adjoint_inner_left, Complex.sub_re, hself]
    have hx : ‖T x‖ ≤ ‖x‖ :=
      (T.le_opNorm x).trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hT (norm_nonneg x))
    exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hx)
  obtain ⟨D, hD, -, hDs⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_spectrumRestricts hA.1 hA.spectrumRestricts
  exact ⟨D, by rw [hD.star_eq, ← sq, hDs]⟩

private noncomputable def nilpotentResolvent {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : Operator E) (N : ℕ) (z : ℂ) : Operator E :=
  ∑ k ∈ Finset.range N, (conj z • T) ^ k

/-- The real part of the finite nilpotent resolvent, with constant term
normalized to the identity, is positive at every unit scalar. -/
private theorem exists_nilpotentKernel_factor {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : Operator E) (hT : ‖T‖ ≤ 1)
    (N : ℕ) (hN : T ^ N = 0) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ B : Operator E, star B * B = nilpotentResolvent T N z +
        star (nilpotentResolvent T N z) - 1 := by
  let V := conj z • T
  let R := nilpotentResolvent T N z
  have hV : ‖V‖ ≤ 1 := by simpa [V, norm_smul, Complex.norm_conj, hz] using hT
  have hzN : V ^ N = 0 := by rw [show V = conj z • T from rfl, smul_pow, hN, smul_zero]
  let W := 1 - V
  have hWR : W * R = 1 := by
    change (1 - V) * (∑ k ∈ Finset.range N, V ^ k) = _
    rw [mul_neg_geom_sum, hzN, sub_zero]
  have hRW : star R * star W = 1 := by
    simpa only [star_mul, star_one] using congrArg star hWR
  obtain ⟨D, hD⟩ := exists_contraction_defect_factor V hV
  refine ⟨D * R, ?_⟩
  have hW : 1 - star V * V = star W + W - star W * W := by
    simp only [W, star_sub, star_one]
    noncomm_ring
  change star (D * R) * (D * R) = R + star R - 1
  calc
    _ = star R * (star D * D) * R := by rw [star_mul]; noncomm_ring
    _ = star R * (star W + W - star W * W) * R := by rw [hD, hW]
    _ = (star R * star W) * R + star R * (W * R) -
        (star R * star W) * (W * R) := by noncomm_ring
    _ = _ := by simp [hWR, hRW]

private theorem sum_root_direct_kernel {A : Type} [AddCommMonoid A]
    [Module ℂ A] {z : ℂ} {L N i : ℕ} (hz : IsPrimitiveRoot z L)
    (hiN : i + N ≤ L) (hN : 0 < N) (v : ℕ → A) :
    ∑ j ∈ Finset.range L, (z ^ j) ^ i •
        (∑ k ∈ Finset.range N, (z ^ j) ^ k • v k) =
      if i = 0 then (L : ℂ) • v 0 else 0 := by
  classical
  simp only [Finset.smul_sum, smul_smul, ← pow_add]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  calc
    _ = ∑ k ∈ Finset.range N, (if i + k = 0 then (L : ℂ) else 0) • v k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [sum_root_pow hz (by have := Finset.mem_range.mp hk; omega)]
    _ = _ := by
      by_cases hi : i = 0
      · subst i
        simp [apply_ite, Finset.sum_ite_eq', Finset.mem_range, hN]
      · simp [hi, Nat.add_eq_zero_iff]

private theorem sum_nilpotent_kernel_moment {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : Operator E) {N L i : ℕ}
    (hN : 0 < N) (hNil : T ^ N = 0) {z : ℂ} (hz : IsPrimitiveRoot z L)
    (hiN : i + N ≤ L) :
    ∑ j ∈ Finset.range L, (z ^ j) ^ i •
        (nilpotentResolvent T N (z ^ j) + star (nilpotentResolvent T N (z ^ j)) - 1) =
      (L : ℂ) • T ^ i := by
  have hi : i < L := by omega
  have hNL : N ≤ L := by omega
  have hzero (hi' : ¬ i < N) : T ^ i = 0 := by
    rw [← Nat.add_sub_of_le (Nat.le_of_not_gt hi'), pow_add, hNil, zero_mul]
  simp only [nilpotentResolvent, smul_pow, star_sum, star_smul, Complex.star_def,
    star_pow, Complex.conj_conj, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [sum_root_weighted_kernel hz hi hNL, sum_root_direct_kernel hz hiN hN,
    ← Finset.sum_smul, sum_root_pow hz hi]
  simp only [pow_zero]
  by_cases h : i = 0
  · subst i
    simp [hN]
  · by_cases hi' : i < N <;> simp [h, hi', hzero]

/-- The disk inequality for finite coefficient sums on nilpotent contractions.
The positive finite kernel recovers all the required coefficient moments. -/
theorem norm_polynomial_sum_le_disk_of_nilpotent {E ι : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : Operator E) (hT : ‖T‖ ≤ 1) {N : ℕ} (hN : 0 < N) (hNil : T ^ N = 0)
    (s : Finset ι) (a : ι → ℂ) (k : ι → ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ m ∈ s, a m * z ^ k m‖ ≤ C) :
    ‖∑ m ∈ s, a m • T ^ k m‖ ≤ C := by
  classical
  let L := N + ∑ m ∈ s, k m
  have hL : 0 < L := hN.trans_le (Nat.le_add_right ..)
  let z := Complex.exp (2 * Real.pi * Complex.I / L)
  have hz : IsPrimitiveRoot z L := Complex.isPrimitiveRoot_exp _ hL.ne'
  have hunit (j : ℕ) : ‖z ^ j‖ = 1 := by rw [norm_pow, hz.norm'_eq_one hL.ne', one_pow]
  choose B hB using fun j : ℕ => exists_nilpotentKernel_factor T hT N hNil (z ^ j) (hunit j)
  have hMom (i : ℕ) (hi : i + N ≤ L) :
      ∑ j ∈ Finset.range L, (z ^ j) ^ i • (star (B j) * B j) =
        (L : ℂ) • T ^ i := by
    simpa only [hB] using sum_nilpotent_kernel_moment T hN hNil hz hi
  have hsum : ∑ j ∈ Finset.range L, star (B j) * B j =
      ((L : ℝ) : ℂ) • (1 : Operator E) := by
    simpa using hMom 0 (by simp [L])
  have hPoly :
      ∑ j ∈ Finset.range L, (∑ m ∈ s, a m * (z ^ j) ^ k m) • (star (B j) * B j) =
      (L : ℂ) • ∑ m ∈ s, a m • T ^ k m := by
    calc
      _ = ∑ m ∈ s, a m • ∑ j ∈ Finset.range L, (z ^ j) ^ k m • (star (B j) * B j) := by
        simp only [Finset.sum_smul, mul_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hk : k m ≤ ∑ m ∈ s, k m :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
        rw [hMom _ (by change k m + N ≤ N + ∑ m ∈ s, k m; omega), smul_smul, smul_smul,
          mul_comm (a m)]
  have h := norm_smul_of_adjoint_sum (Finset.range L) B (fun j => ∑ m ∈ s, a m * (z ^ j) ^ k m)
    (L : ℝ) C hsum (by positivity) hC (fun j _ => ha _ (hunit j))
  rw [hPoly, norm_smul, Complex.norm_natCast, mul_comm C] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast hL)


open scoped ENNReal Topology
open Filter

private theorem eval_diskPolynomial {p : Polynomial 1} (z : ℂ) :
    MvPolynomial.eval (fun _ => z) p =
      ∑ m ∈ p.support, p.coeff m * z ^ m 0 := by
  simp only [MvPolynomial.eval_eq', Fin.prod_univ_one]

private theorem evaluate_diskPolynomial {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : Polynomial 1) (T : ContractionTuple 1 E) :
    evaluate p T = ∑ m ∈ p.support, p.coeff m • T.operator 0 ^ m 0 := by
  simp [evaluate, MvPolynomial.sum_def, List.ofFn_succ]

private theorem nilpotent_evaluation_le_polydiskNorm_disk {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (p : Polynomial 1) (T : ContractionTuple 1 E) {N : ℕ}
    (hT : FiniteMoments.JointlyNilpotent T N) :
    ‖evaluate p T‖ ≤ (polydiskNorm p).toReal := by
  have hNil : T.operator 0 ^ (N + 1) = 0 := by
    have h := hT (List.replicate (N + 1) (0 : Fin 1)) (by simp)
    simpa only [List.map_replicate, List.prod_replicate] using h
  have hf : polydiskNorm p ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top p).ne
  rw [evaluate_diskPolynomial]
  refine norm_polynomial_sum_le_disk_of_nilpotent (T.operator 0) (T.contractive 0)
    (Nat.zero_lt_succ N) hNil p.support p.coeff (fun m => m 0)
    (polydiskNorm p).toReal ENNReal.toReal_nonneg ?_
  intro z hz
  rw [← eval_diskPolynomial]
  let u : ClosedPolydisk 1 := ⟨fun _ => z, fun _ => by simp [hz]⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mp
    (le_iSup (fun x : ClosedPolydisk 1 =>
      ENNReal.ofReal ‖MvPolynomial.eval x.val p‖) u)

/-- The disk von Neumann inequality in the operator-evaluation convention
used by the Schur–Agler norm. -/
theorem evaluate_le_polydiskNorm_disk {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (p : Polynomial 1) (T : ContractionTuple 1 E) :
    ‖evaluate p T‖ ≤ (polydiskNorm p).toReal := by
  apply norm_le_of_unit_corners _ ENNReal.toReal_nonneg
  intro x y hx hy
  have hLim := (FiniteMoments.fejerCorner_tendsto p T x y).comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto hLim.norm
  refine Eventually.of_forall fun N => ?_
  letI : CompleteSpace (FiniteMoments.Grades (N + 1) E) := by
    change @CompleteSpace (Fin (N + 1) → E) (Pi.uniformSpace _)
    infer_instance
  exact (FiniteMoments.fejerCorner_norm_le (Nat.zero_lt_succ N) p T hx hy).trans <|
    nilpotent_evaluation_le_polydiskNorm_disk p _ (FiniteMoments.gradeTuple_jointlyNilpotent T)

/-- On the disk, the Schur–Agler norm is the scalar polynomial norm. -/
theorem schurAglerNorm_eq_polydiskNorm_disk (p : Polynomial 1) :
    schurAglerNorm p = polydiskNorm p := by
  apply le_antisymm _ (polydiskNorm_le_schurAglerNorm p)
  refine sSup_le ?_
  rintro _ ⟨E, g, h, hc, T, rfl⟩
  letI := g
  letI := h
  letI := hc
  have hf : polydiskNorm p ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top p).ne
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mpr (evaluate_le_polydiskNorm_disk p T)

end Tridisk

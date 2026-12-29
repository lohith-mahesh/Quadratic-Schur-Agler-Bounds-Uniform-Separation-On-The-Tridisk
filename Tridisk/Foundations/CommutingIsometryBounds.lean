import Tridisk.Foundations.DiskInequality

/-! Scalar bounds for commuting isometries by finite Fourier averages.
The argument uses commutation, not double commutation. -/

namespace Tridisk

open scoped InnerProductSpace ENNReal Topology
open ComplexConjugate Filter

private noncomputable def isometryFourierSum {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Operator E) (n : ℕ) (z : ℂ) : Operator E :=
  ∑ a ∈ Finset.range n, (conj z) ^ a • S ^ a

private theorem isometry_pow_star_mul_pow {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : Operator E} (hS : star S * S = 1) (n : ℕ) :
    star (S ^ n) * S ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = star (S ^ n) * (star S * S) * S ^ n := by
        rw [pow_succ', star_mul]
        noncomm_ring
      _ = 1 := by simpa only [hS, mul_one] using ih

/-- A one-isometry Fejér moment with an insertion commuting with the
isometry. No commutation with the adjoint is needed. -/
private theorem isometryFourierSum_inserted_moment {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S X : Operator E) (hS : star S * S = 1) (hXS : Commute X S)
    {z : ℂ} {L n i : ℕ} (hz : IsPrimitiveRoot z L) (hi : i + n ≤ L) :
    ∑ j ∈ Finset.range L, (z ^ j) ^ i •
        (star (isometryFourierSum S n (z ^ j)) * X * isometryFourierSum S n (z ^ j)) =
      ((L : ℂ) * (n - i : ℕ)) • (X * S ^ i) := by
  calc
    _ = ∑ a ∈ Finset.range n, ∑ j ∈ Finset.range L, (z ^ j) ^ (i + a) •
          ∑ b ∈ Finset.range n, (conj (z ^ j)) ^ b • (star (S ^ a) * X * S ^ b) := by
      simp only [isometryFourierSum, star_sum, star_smul, Complex.star_def, star_pow,
        starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm, Finset.smul_sum, smul_smul, pow_add, mul_assoc]
      trans ∑ j ∈ Finset.range L, ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        ((z ^ j) ^ i * ((z ^ j) ^ a * (conj (z ^ j)) ^ b)) •
          (star S ^ a * (X * S ^ b))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1
        ring
      · exact Finset.sum_comm
    _ = ∑ a ∈ Finset.range n,
          if i + a < n then (L : ℂ) • (X * S ^ i) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := Finset.mem_range.mp ha
      rw [sum_root_weighted_kernel hz (by omega) (by omega)]
      by_cases hn : i + a < n
      · rw [if_pos hn, if_pos hn]
        congr 1
        calc
          _ = star (S ^ a) * (X * S ^ a) * S ^ i := by
            rw [Nat.add_comm i a, pow_add]; noncomm_ring
          _ = (star (S ^ a) * S ^ a) * (X * S ^ i) := by
            rw [(hXS.pow_right a).eq]; noncomm_ring
          _ = _ := by rw [isometry_pow_star_mul_pow hS, one_mul]
      · rw [if_neg hn, if_neg hn]
    _ = _ := by
      rw [← Finset.sum_filter]
      have hset : (Finset.range n).filter (fun a => i + a < n) = Finset.range (n - i) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hset, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, mul_comm ((n - i : ℕ) : ℂ)]

private noncomputable def isometryPairFourierSum {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S T : Operator E) (n : ℕ) (z w : ℂ) : Operator E :=
  isometryFourierSum S n z * isometryFourierSum T n w

private theorem isometryPairFourierSum_moment {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S T : Operator E) (hS : star S * S = 1) (hT : star T * T = 1) (hST : Commute S T)
    {z : ℂ} {L n i k : ℕ} (hz : IsPrimitiveRoot z L) (hi : i + n ≤ L) (hk : k + n ≤ L) :
    ∑ j ∈ (Finset.range L).product (Finset.range L), ((z ^ j.1) ^ i * (z ^ j.2) ^ k) •
        (star (isometryPairFourierSum S T n (z ^ j.1) (z ^ j.2)) *
          isometryPairFourierSum S T n (z ^ j.1) (z ^ j.2)) =
      (((L : ℂ) ^ 2) * (n - i : ℕ) * (n - k : ℕ)) • (S ^ i * T ^ k) := by
  let A (j : ℕ) := isometryFourierSum S n (z ^ j)
  let B (j : ℕ) := isometryFourierSum T n (z ^ j)
  let a (j : ℕ) := (z ^ j) ^ i
  let b (j : ℕ) := (z ^ j) ^ k
  have hA : ∑ j ∈ Finset.range L, a j • (star (A j) * A j) =
      ((L : ℂ) * (n - i : ℕ)) • S ^ i := by
    simpa [A, a] using
      isometryFourierSum_inserted_moment S 1 hS (Commute.one_left S) hz hi
  have hB : ∑ j ∈ Finset.range L, b j • (star (B j) * S ^ i * B j) =
      ((L : ℂ) * (n - k : ℕ)) • (S ^ i * T ^ k) :=
    isometryFourierSum_inserted_moment T (S ^ i) hT (hST.pow_left i) hz hk
  change ∑ j ∈ (Finset.range L).product (Finset.range L),
      (a j.1 * b j.2) • (star (A j.1 * B j.2) * (A j.1 * B j.2)) = _
  rw [Finset.product_eq_sprod, Finset.sum_product_right' (Finset.range L) (Finset.range L)
    (fun u v => (a u * b v) • (star (A u * B v) * (A u * B v)))]
  calc
    _ = ∑ v ∈ Finset.range L,
          b v • (star (B v) * (∑ u ∈ Finset.range L, a u • (star (A u) * A u)) * B v) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, star_mul, smul_smul,
        smul_mul_assoc, mul_smul_comm, mul_assoc, mul_comm (b v)]
    _ = _ := by
      rw [hA]
      calc
        _ = ((L : ℂ) * (n - i : ℕ)) •
              ∑ v ∈ Finset.range L, b v • (star (B v) * S ^ i * B v) := by
          simp only [mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_smul]
          apply Finset.sum_congr rfl
          intro v _
          rw [mul_comm (b v)]
        _ = _ := by
          rw [hB, smul_smul]
          congr 1
          ring

private noncomputable def isometryPairFejerWeight (n k : ℕ) : ℂ := (↑(n - k : ℕ) : ℂ) / n

private theorem norm_pair_fejer_sum {E ι : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S T : Operator E) (hS : star S * S = 1) (hT : star T * T = 1) (hST : Commute S T)
    (n : ℕ) (hn : 0 < n) (s : Finset ι) (a : ι → ℂ) (i k : ι → ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
      ‖∑ m ∈ s, a m * (z ^ i m * w ^ k m)‖ ≤ C) :
    ‖∑ m ∈ s, (a m * (isometryPairFejerWeight n (i m) * isometryPairFejerWeight n (k m))) •
        (S ^ i m * T ^ k m)‖ ≤ C := by
  classical
  let L := n + ∑ m ∈ s, (i m + k m)
  have hL : 0 < L := hn.trans_le (Nat.le_add_right ..)
  let z := Complex.exp (2 * Real.pi * Complex.I / L)
  have hz : IsPrimitiveRoot z L := Complex.isPrimitiveRoot_exp _ hL.ne'
  have hunit (j : ℕ) : ‖z ^ j‖ = 1 := by rw [norm_pow, hz.norm'_eq_one hL.ne', one_pow]
  let B (j : ℕ × ℕ) := isometryPairFourierSum S T n (z ^ j.1) (z ^ j.2)
  let d := (Finset.range L).product (Finset.range L)
  let R : ℝ := (L : ℝ) ^ 2 * (n : ℝ) ^ 2
  have hR : 0 < R := by
    dsimp [R]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
    positivity
  have hNL : n ≤ L := Nat.le_add_right ..
  have hsum : ∑ j ∈ d, star (B j) * B j = (R : ℂ) • (1 : Operator E) := by
    have hm := isometryPairFourierSum_moment S T hS hT hST hz
      (show 0 + n ≤ L by simpa using hNL) (show 0 + n ≤ L by simpa using hNL)
    simpa [B, d, R, pow_two, mul_assoc] using hm
  have hScale (b c : ℕ) :
      ((L : ℂ) ^ 2 * (n - b : ℕ) * (n - c : ℕ)) =
        (R : ℂ) * (isometryPairFejerWeight n b * isometryPairFejerWeight n c) := by
    simp only [R, isometryPairFejerWeight, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hnz]
    ring
  have hPoly :
      ∑ j ∈ d, (∑ m ∈ s, a m * ((z ^ j.1) ^ i m * (z ^ j.2) ^ k m)) •
          (star (B j) * B j) =
        (R : ℂ) • ∑ m ∈ s,
          (a m * (isometryPairFejerWeight n (i m) * isometryPairFejerWeight n (k m))) •
            (S ^ i m * T ^ k m) := by
    calc
      _ = ∑ m ∈ s, a m • ∑ j ∈ d,
          ((z ^ j.1) ^ i m * (z ^ j.2) ^ k m) • (star (B j) * B j) := by
        simp only [Finset.sum_smul, mul_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hj : i m + k m ≤ ∑ m ∈ s, (i m + k m) :=
          Finset.single_le_sum (f := fun m => i m + k m) (fun _ _ => Nat.zero_le _) hm
        have hi : i m + n ≤ L := by dsimp [L]; omega
        have hk : k m + n ≤ L := by dsimp [L]; omega
        change a m • (∑ j ∈ (Finset.range L).product (Finset.range L),
          ((z ^ j.1) ^ i m * (z ^ j.2) ^ k m) • (star (B j) * B j)) = _
        rw [isometryPairFourierSum_moment S T hS hT hST hz hi hk, hScale]
        simp only [smul_smul]
        congr 1
        ring
  have h := norm_smul_of_adjoint_sum d B
    (fun j => ∑ m ∈ s, a m * ((z ^ j.1) ^ i m * (z ^ j.2) ^ k m))
    R C hsum hR.le hC (fun j _ => ha _ _ (hunit j.1) (hunit j.2))
  rw [hPoly, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    mul_comm C] at h
  exact le_of_mul_le_mul_left h hR

private theorem tendsto_isometryPairFejerWeight (k : ℕ) :
    Tendsto (fun n : ℕ => isometryPairFejerWeight n k) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) - (k : ℝ) / n) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat k)
  have hl : Tendsto (fun n : ℕ => (↑(n - k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    apply h.congr'
    filter_upwards [eventually_ge_atTop (max k 1)] with n hn
    have hk : k ≤ n := (le_max_left ..).trans hn
    have hn1 : 1 ≤ n := (le_max_right ..).trans hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have h : n ≠ 0 := by omega
      exact_mod_cast h
    rw [Nat.cast_sub hk, sub_div, div_self hn0]
  simpa only [isometryPairFejerWeight, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_one] using hl.ofReal

/-- A finite polynomial sum on a commuting isometric pair is bounded
by its scalar bound on the two-variable torus. -/
theorem norm_sum_le_of_commuting_isometries {E ι : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S T : Operator E) (hS : star S * S = 1) (hT : star T * T = 1) (hST : Commute S T)
    (s : Finset ι) (a : ι → ℂ) (i k : ι → ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
      ‖∑ m ∈ s, a m * (z ^ i m * w ^ k m)‖ ≤ C) :
    ‖∑ m ∈ s, a m • (S ^ i m * T ^ k m)‖ ≤ C := by
  have hlim : Tendsto (fun n : ℕ => ∑ m ∈ s,
      (a m * (isometryPairFejerWeight n (i m) * isometryPairFejerWeight n (k m))) •
        (S ^ i m * T ^ k m)) atTop
      (𝓝 (∑ m ∈ s, a m • (S ^ i m * T ^ k m))) := by
    apply tendsto_finset_sum
    intro m _
    have hprod := (tendsto_isometryPairFejerWeight (i m)).mul
      (tendsto_isometryPairFejerWeight (k m))
    simpa only [one_mul, mul_one] using
      ((tendsto_const_nhds (x := a m)).mul hprod).smul tendsto_const_nhds
  apply le_of_tendsto hlim.norm
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact norm_pair_fejer_sum S T hS hT hST n hn s a i k C hC ha

theorem evaluate_le_polydiskNorm_commuting_isometries {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (p : Polynomial 2) (T : ContractionTuple 2 E)
    (hT : ∀ k x, ‖T.operator k x‖ = ‖x‖) :
    ‖evaluate p T‖ ≤ (polydiskNorm p).toReal := by
  have hiso (j : Fin 2) : star (T.operator j) * T.operator j = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (hT j)
  have hf : polydiskNorm p ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]; exact (torusNorm_lt_top p).ne
  have hEval : evaluate p T = ∑ m ∈ p.support, p.coeff m •
      (T.operator 0 ^ m 0 * T.operator 1 ^ m 1) := by
    simp [evaluate, MvPolynomial.sum_def, List.ofFn_succ]
  rw [hEval]
  refine norm_sum_le_of_commuting_isometries _ _ (hiso 0) (hiso 1) (T.commutes 0 1)
    p.support p.coeff (fun m => m 0) (fun m => m 1)
    (polydiskNorm p).toReal ENNReal.toReal_nonneg ?_
  intro z w hz hw
  let u : Fin 2 → ℂ := ![z, w]
  let v : ClosedPolydisk 2 := ⟨u, by
    intro j
    fin_cases j <;> simp [u, hz, hw]⟩
  have hev : MvPolynomial.eval u p =
      ∑ m ∈ p.support, p.coeff m * (z ^ m 0 * w ^ m 1) := by
    simp only [MvPolynomial.eval_eq', Fin.prod_univ_two]
    rfl
  rw [← hev]
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mp
    (le_iSup (fun x : ClosedPolydisk 2 => ENNReal.ofReal ‖MvPolynomial.eval x.val p‖) v)

end Tridisk

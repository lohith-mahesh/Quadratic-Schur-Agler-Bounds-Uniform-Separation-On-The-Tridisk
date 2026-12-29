import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

namespace Tridisk

open Set
open scoped Matrix

abbrev BrickmanVector := Fin 3 → ℝ

noncomputable def brickmanMass (x : BrickmanVector) : ℝ := ∑ i, x i ^ 2

private noncomputable def brickmanDiag (d x : BrickmanVector) : ℝ := ∑ i, d i * x i ^ 2

private noncomputable def brickmanNormalize (x : BrickmanVector) : BrickmanVector :=
  fun i => x i / Real.sqrt (brickmanMass x)

private theorem brickmanMass_neg (x : BrickmanVector) : brickmanMass (-x) = brickmanMass x := by
  simp [brickmanMass, neg_sq]

private theorem brickmanDiag_neg (d x : BrickmanVector) : brickmanDiag d (-x) = brickmanDiag d x := by
  simp [brickmanDiag, neg_sq]

private theorem brickmanMass_pos {x : BrickmanVector} (hx : x ≠ 0) : 0 < brickmanMass x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact (sq_pos_of_ne_zero hi').trans_le (Finset.single_le_sum
    (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

private theorem brickmanMass_normalize {x : BrickmanVector} (hx : x ≠ 0) :
    brickmanMass (brickmanNormalize x) = 1 := by
  have hpos := brickmanMass_pos hx
  simp only [brickmanMass, brickmanNormalize, div_pow, ← Finset.sum_div,
    Real.sq_sqrt hpos.le]
  change brickmanMass x / Real.sqrt (brickmanMass x) ^ 2 = 1
  rw [Real.sq_sqrt hpos.le, div_self hpos.ne']

private theorem brickmanDiag_normalize {d x : BrickmanVector} (h : brickmanDiag d x = 0) :
    brickmanDiag d (brickmanNormalize x) = 0 := by
  simp only [brickmanDiag, brickmanNormalize, div_pow, ← mul_div_assoc, ← Finset.sum_div]
  change brickmanDiag d x / _ = 0
  rw [h, zero_div]

private theorem brickmanNormalize_eq_self {x : BrickmanVector} (h : brickmanMass x = 1) :
    brickmanNormalize x = x := by
  funext i
  simp [brickmanNormalize, h]

private theorem continuous_brickmanMass : Continuous brickmanMass := by
  unfold brickmanMass
  exact continuous_finset_sum _ (fun i _ => (continuous_apply i).pow _)

private theorem continuousOn_brickmanNormalize :
    ContinuousOn brickmanNormalize ({0}ᶜ : Set BrickmanVector) := by
  refine continuousOn_pi.mpr fun i => ?_
  apply (continuous_apply i).continuousOn.div continuous_brickmanMass.sqrt.continuousOn
  intro x hx
  exact (Real.sqrt_pos.mpr (brickmanMass_pos (by simpa using hx))).ne'

private theorem intermediate_between {X : Type} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) {t : ℝ}
    (ht : t ∈ Set.uIcc (f x) (f y)) : ∃ z ∈ s, f z = t := by
  rcases le_total (f x) (f y) with h | h
  · rw [Set.uIcc_of_le h] at ht
    exact hs.intermediate_value hx hy hf ht
  · rw [Set.uIcc_comm, Set.uIcc_of_le h] at ht
    exact hs.intermediate_value hy hx hf ht

private theorem brickman_positive_head_interp
    (d : BrickmanVector) (h0 : 0 < d 0) (h1 : d 1 ≤ 0) (h2 : d 2 ≤ 0)
    (f : BrickmanVector → ℝ) (hf : Continuous f) (heven : ∀ x, f (-x) = f x)
    (x y : BrickmanVector) (hx : brickmanMass x = 1) (hy : brickmanMass y = 1)
    (hdx : brickmanDiag d x = 0) (hdy : brickmanDiag d y = 0)
    (t : ℝ) (ht : t ∈ Set.uIcc (f x) (f y)) :
    ∃ z : BrickmanVector, brickmanMass z = 1 ∧ brickmanDiag d z = 0 ∧ f z = t := by
  let g (u : ℝ × ℝ) := (-d 1 * u.1 ^ 2 - d 2 * u.2 ^ 2) / d 0
  let lift (u : ℝ × ℝ) : BrickmanVector := ![Real.sqrt (g u), u.1, u.2]
  have hg (u : ℝ × ℝ) : 0 ≤ g u := by
    apply div_nonneg _ h0.le
    have hh1 := mul_nonneg (neg_nonneg.mpr h1) (sq_nonneg u.1)
    have hh2 := mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg u.2)
    linarith
  have hdiag (u : ℝ × ℝ) : brickmanDiag d (lift u) = 0 := by
    simp only [brickmanDiag, lift, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Real.sq_sqrt (hg u)]
    dsimp [g]
    field_simp [h0.ne']
    ring
  let s : Set (ℝ × ℝ) := {0}ᶜ
  have hnonzero (u : ℝ × ℝ) (hu : u ∈ s) : lift u ≠ 0 := by
    intro h
    apply (show u ≠ 0 by simpa [s] using hu)
    apply Prod.ext
    · simpa [lift] using congrFun h (1 : Fin 3)
    · simpa [lift] using congrFun h (2 : Fin 3)
  have hcont : Continuous lift := by
    have hgc : Continuous g := by dsimp [g]; fun_prop
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa [lift] using hgc.sqrt
    · simpa [lift] using (continuous_fst : Continuous fun u : ℝ × ℝ => u.1)
    · simpa [lift] using (continuous_snd : Continuous fun u : ℝ × ℝ => u.2)
  have hncont : ContinuousOn (fun u : ℝ × ℝ => f (brickmanNormalize (lift u))) s :=
    hf.continuousOn.comp (continuousOn_brickmanNormalize.comp hcont.continuousOn
      (fun u hu => by simpa using hnonzero u hu)) (fun _ _ => mem_univ _)
  have hpre : IsPreconnected s := by
    have hr : 1 < Module.rank ℝ (ℝ × ℝ) := by
      rw [← Module.finrank_eq_rank]
      norm_num [Module.finrank_prod]
    exact (isConnected_compl_singleton_of_one_lt_rank hr (0 : ℝ × ℝ)).isPreconnected
  have anchor (v : BrickmanVector) (hv : brickmanMass v = 1) (hdv : brickmanDiag d v = 0) :
      ∃ u ∈ s, f (brickmanNormalize (lift u)) = f v := by
    let w : BrickmanVector := if 0 ≤ v 0 then v else -v
    have hw0 : 0 ≤ w 0 := by
      by_cases h : 0 ≤ v 0
      · simpa [w, h] using h
      · simpa [w, h] using (neg_nonneg.mpr (le_of_not_ge h))
    have hwm : brickmanMass w = 1 := by
      by_cases h : 0 ≤ v 0 <;> simp [w, h, brickmanMass_neg, hv]
    have hwf : f w = f v := by
      by_cases h : 0 ≤ v 0 <;> simp [w, h, heven]
    have hwd : brickmanDiag d w = 0 := by
      by_cases h : 0 ≤ v 0 <;> simp [w, h, brickmanDiag_neg, hdv]
    let u : ℝ × ℝ := (w 1, w 2)
    have heq : g u = (w 0) ^ 2 := by
      apply (div_eq_iff h0.ne').mpr
      simp only [brickmanDiag, Fin.sum_univ_three] at hwd
      dsimp [g, u]
      nlinarith only [hwd]
    have hl : lift u = w := by
      funext i
      fin_cases i <;> simp [lift, u, heq, Real.sqrt_sq hw0]
    have hu : u ∈ s := by
      change u ≠ 0
      intro hh
      have h₁ : w 1 = 0 := congrArg Prod.fst hh
      have h₂ : w 2 = 0 := congrArg Prod.snd hh
      have h₀ : w 0 ^ 2 = 0 := by simpa [g, u, h₁, h₂] using heq.symm
      simp [brickmanMass, Fin.sum_univ_three, h₀, h₁, h₂] at hwm
    refine ⟨u, hu, ?_⟩
    rw [hl, brickmanNormalize_eq_self hwm, hwf]
  obtain ⟨u, hu, hux⟩ := anchor x hx hdx
  obtain ⟨v, hv, hvy⟩ := anchor y hy hdy
  obtain ⟨w, hw, hwt⟩ := intermediate_between hpre hncont hu hv
    (by simpa only [hux, hvy] using ht)
  exact ⟨brickmanNormalize (lift w), brickmanMass_normalize (hnonzero w hw),
    brickmanDiag_normalize (hdiag w), hwt⟩

private theorem brickmanDiag_neg_left (d x : BrickmanVector) :
    brickmanDiag (-d) x = -(brickmanDiag d x) := by
  simp [brickmanDiag, Finset.sum_neg_distrib]

private theorem brickman_nonnegative_diag_interp
    (d : BrickmanVector) (hd : ∀ j, 0 ≤ d j)
    (f : BrickmanVector → ℝ) (hf : Continuous f) (heven : ∀ x, f (-x) = f x)
    (x y : BrickmanVector) (hx : brickmanMass x = 1) (hy : brickmanMass y = 1)
    (hdx : brickmanDiag d x = 0) (hdy : brickmanDiag d y = 0)
    (t : ℝ) (ht : t ∈ Set.uIcc (f x) (f y)) :
    ∃ z : BrickmanVector, brickmanMass z = 1 ∧ brickmanDiag d z = 0 ∧ f z = t := by
  let w : BrickmanVector := if 0 ≤ dotProduct x y then y else -y
  have hwm : brickmanMass w = 1 := by
    by_cases h : 0 ≤ dotProduct x y <;> simp [w, h, brickmanMass_neg, hy]
  have hwf : f w = f y := by
    by_cases h : 0 ≤ dotProduct x y <;> simp [w, h, heven]
  have hwd : brickmanDiag d w = 0 := by
    by_cases h : 0 ≤ dotProduct x y <;> simp [w, h, brickmanDiag_neg, hdy]
  have hdot : 0 ≤ dotProduct x w := by
    by_cases h : 0 ≤ dotProduct x y
    · simpa [w, h]
    · simpa [w, h, dotProduct_neg] using (neg_nonneg.mpr (le_of_not_ge h))
  have vanish (u : BrickmanVector) (hu : brickmanDiag d u = 0) :
      ∀ j, d j ≠ 0 → u j = 0 := by
    intro j hj
    have ht : d j * u j ^ 2 = 0 := by
      apply le_antisymm _ (mul_nonneg (hd j) (sq_nonneg _))
      rw [← hu]
      exact Finset.single_le_sum (f := fun i => d i * u i ^ 2)
        (fun i _ => mul_nonneg (hd i) (sq_nonneg _)) (Finset.mem_univ _)
    have hz := (mul_eq_zero.mp ht).resolve_left hj
    exact pow_eq_zero hz
  let g (r : ℝ) : BrickmanVector := (1 - r) • x + r • w
  have hgd (r : ℝ) : brickmanDiag d (g r) = 0 := by
    unfold brickmanDiag
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : d j = 0
    · simp [hj]
    · simp [g, Pi.smul_apply, vanish x hdx j hj, vanish w hwd j hj]
  have hgn (r : ℝ) (hr : r ∈ Set.Icc 0 1) : g r ≠ 0 := by
    intro hz
    by_cases h : r = 1
    · have hw : w = 0 := by simpa [g, h] using hz
      simp [brickmanMass, hw] at hwm
    · have hprod : dotProduct x (g r) = 1 - r + r * dotProduct x w := by
        simp only [g, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hxx : dotProduct x x = 1 := by simpa [brickmanMass, pow_two, dotProduct] using hx
        rw [hxx, mul_one]
      rw [hz, dotProduct_zero] at hprod
      have hlt : r < 1 := lt_of_le_of_ne hr.2 h
      nlinarith [mul_nonneg hr.1 hdot]
  have hgc : Continuous g := by dsimp [g]; fun_prop
  have hfc : ContinuousOn (fun r => f (brickmanNormalize (g r))) (Set.Icc 0 1) :=
    hf.continuousOn.comp (continuousOn_brickmanNormalize.comp hgc.continuousOn
      (fun r hr => by simpa using hgn r hr)) (fun _ _ => mem_univ _)
  have hleft : f (brickmanNormalize (g 0)) = f x := by
    simp [g, brickmanNormalize_eq_self hx]
  have hright : f (brickmanNormalize (g 1)) = f y := by
    simp [g, brickmanNormalize_eq_self hwm, hwf]
  obtain ⟨r, hr, hrt⟩ := intermediate_between isPreconnected_Icc hfc
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (by simpa only [hleft, hright] using ht)
  exact ⟨brickmanNormalize (g r), brickmanMass_normalize (hgn r hr),
    brickmanDiag_normalize (hgd r), hrt⟩

private theorem brickman_positive_head_interp_at
    (d : BrickmanVector) (j : Fin 3) (hj : 0 < d j) (hr : ∀ k, k ≠ j → d k ≤ 0)
    (f : BrickmanVector → ℝ) (hf : Continuous f) (heven : ∀ x, f (-x) = f x)
    (x y : BrickmanVector) (hx : brickmanMass x = 1) (hy : brickmanMass y = 1)
    (hdx : brickmanDiag d x = 0) (hdy : brickmanDiag d y = 0)
    (t : ℝ) (ht : t ∈ Set.uIcc (f x) (f y)) :
    ∃ z : BrickmanVector, brickmanMass z = 1 ∧ brickmanDiag d z = 0 ∧ f z = t := by
  classical
  let e := Equiv.swap (0 : Fin 3) j
  let g (v : BrickmanVector) := v ∘ e
  have he (v : BrickmanVector) : g (g v) = v := by
    funext a
    simp [g, e]
  have hm (v : BrickmanVector) : brickmanMass (g v) = brickmanMass v := by
    unfold brickmanMass
    exact Equiv.sum_comp e (fun k => v k ^ 2)
  have hD (v : BrickmanVector) : brickmanDiag (g d) (g v) = brickmanDiag d v := by
    unfold brickmanDiag
    exact Equiv.sum_comp e (fun k => d k * v k ^ 2)
  have gc : Continuous g := by
    exact continuous_pi fun k => continuous_apply (e k)
  have godd (v : BrickmanVector) : g (-v) = -g v := by rfl
  have hj' : 0 < g d 0 := by simpa [g, e] using hj
  have hr' (k : Fin 3) (hk : k ≠ 0) : g d k ≤ 0 := by
    apply hr
    intro h
    have he0 : e 0 = j := by simp [e]
    exact hk (e.injective (h.trans he0.symm))
  have h₁ : (1 : Fin 3) ≠ 0 := by decide
  have h₂ : (2 : Fin 3) ≠ 0 := by decide
  obtain ⟨z, hz, hDz, hfz⟩ := brickman_positive_head_interp (g d) hj'
    (hr' 1 h₁) (hr' 2 h₂) (f ∘ g) (hf.comp gc)
    (fun v => by simp only [Function.comp_apply, godd, heven])
    (g x) (g y) (by rw [hm, hx]) (by rw [hm, hy]) (by rw [hD, hdx]) (by rw [hD, hdy])
    t (by simpa only [Function.comp_apply, he] using ht)
  refine ⟨g z, by rw [hm, hz], ?_, hfz⟩
  have h := hD (g z)
  rw [he] at h
  exact h.symm.trans hDz

/-- Every continuous even test takes its intermediate endpoint values on the
unit zero-locus of a diagonal quadratic in three real coordinates. -/
theorem brickman_diagonal_interpolation
    (d : BrickmanVector) (f : BrickmanVector → ℝ) (hf : Continuous f) (heven : ∀ x, f (-x) = f x)
    (x y : BrickmanVector) (hx : brickmanMass x = 1) (hy : brickmanMass y = 1)
    (hdx : brickmanDiag d x = 0) (hdy : brickmanDiag d y = 0)
    (t : ℝ) (ht : t ∈ Set.uIcc (f x) (f y)) :
    ∃ z : BrickmanVector, brickmanMass z = 1 ∧ brickmanDiag d z = 0 ∧ f z = t := by
  classical
  by_cases hpos : ∀ j, 0 ≤ d j
  · exact brickman_nonnegative_diag_interp d hpos f hf heven x y hx hy hdx hdy t ht
  by_cases hneg : ∀ j, d j ≤ 0
  · obtain ⟨z, hm, hD, hF⟩ := brickman_nonnegative_diag_interp (-d)
      (fun j => neg_nonneg.mpr (hneg j)) f hf heven x y hx hy
      (by rw [brickmanDiag_neg_left, hdx, neg_zero]) (by rw [brickmanDiag_neg_left, hdy, neg_zero]) t ht
    exact ⟨z, hm, neg_eq_zero.mp (by rwa [brickmanDiag_neg_left] at hD), hF⟩
  push_neg at hpos hneg
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  by_cases hsingle : ∀ k, k ≠ j → d k ≤ 0
  · exact brickman_positive_head_interp_at d j hj hsingle f hf heven x y hx hy hdx hdy t ht
  push_neg at hsingle
  obtain ⟨k, hkj, hk⟩ := hsingle
  have hij : i ≠ j := fun h => by rw [h] at hi; linarith
  have hik : i ≠ k := fun h => by rw [h] at hi; linarith
  have hr (l : Fin 3) (hl : l ≠ i) : (-d) l ≤ 0 := by
    have hmember : l = j ∨ l = k := by
      simp only [← Fin.val_ne_iff] at hkj hij hik hl
      simp only [← Fin.val_eq_val]
      omega
    rcases hmember with rfl | rfl
    · exact neg_nonpos.mpr hj.le
    · exact neg_nonpos.mpr hk.le
  obtain ⟨z, hm, hD, hF⟩ := brickman_positive_head_interp_at (-d) i
    (neg_pos.mpr hi) hr f hf heven x y hx hy
    (by rw [brickmanDiag_neg_left, hdx, neg_zero]) (by rw [brickmanDiag_neg_left, hdy, neg_zero]) t ht
  exact ⟨z, hm, neg_eq_zero.mp (by rwa [brickmanDiag_neg_left] at hD), hF⟩

noncomputable def brickmanForm (A : Matrix (Fin 3) (Fin 3) ℝ)
    (x : BrickmanVector) : ℝ := dotProduct x (A *ᵥ x)

private theorem brickmanMass_eq_dot (x : BrickmanVector) :
    brickmanMass x = dotProduct x x := by simp [brickmanMass, dotProduct, pow_two]

private theorem continuous_brickmanMulVec (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (fun x : BrickmanVector => A *ᵥ x) := by
  refine continuous_pi fun i => ?_
  change Continuous (fun x : BrickmanVector => ∑ j : Fin 3, A i j * x j)
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)

private theorem continuous_brickmanForm (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (brickmanForm A) := by
  unfold brickmanForm dotProduct
  exact continuous_finset_sum _ fun i _ =>
    (continuous_apply i).mul ((continuous_apply i).comp (continuous_brickmanMulVec A))

private theorem brickmanForm_neg (A : Matrix (Fin 3) (Fin 3) ℝ) (x : BrickmanVector) :
    brickmanForm A (-x) = brickmanForm A x := by
  simp [brickmanForm, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]

private theorem brickmanForm_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) (x : BrickmanVector) :
    brickmanForm (A - B) x = brickmanForm A x - brickmanForm B x := by
  simp [brickmanForm, Matrix.sub_mulVec, dotProduct_sub]

private theorem brickmanForm_smul (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (x : BrickmanVector) : brickmanForm (r • A) x = r * brickmanForm A x := by
  simp [brickmanForm, Matrix.smul_mulVec_assoc, dotProduct_smul]

private theorem brickmanForm_one (x : BrickmanVector) :
    brickmanForm 1 x = brickmanMass x := by
  simp [brickmanForm, brickmanMass_eq_dot]

private theorem brickman_isHermitian_smul (r : ℝ) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) : (r • A).IsHermitian := by
  change star (r • A) = r • A
  rw [star_smul, star_trivial, show star A = A from hA]

/-- An even continuous scalar test has the intermediate value property on
the unit vectors annihilated by a real symmetric form in dimension three. -/
theorem brickman_zero_form_interpolation
    (C : Matrix (Fin 3) (Fin 3) ℝ) (hC : C.IsHermitian)
    (f : BrickmanVector → ℝ) (hf : Continuous f) (heven : ∀ x, f (-x) = f x)
    (x y : BrickmanVector) (hx : brickmanMass x = 1) (hy : brickmanMass y = 1)
    (hcx : brickmanForm C x = 0) (hcy : brickmanForm C y = 0)
    (t : ℝ) (ht : t ∈ Set.uIcc (f x) (f y)) :
    ∃ z : BrickmanVector, brickmanMass z = 1 ∧ brickmanForm C z = 0 ∧ f z = t := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := hC.eigenvectorUnitary
  let d := hC.eigenvalues
  have hunit : U ∈ unitary (Matrix (Fin 3) (Fin 3) ℝ) := hC.eigenvectorUnitary.2
  have hUU : U * star U = 1 := unitary.mul_star_self_of_mem hunit
  have hUstarU : star U * U = 1 := unitary.star_mul_self_of_mem hunit
  have hD : star U * C * U = Matrix.diagonal d := hC.star_mul_self_mul_eq_diagonal
  have hAdj (A : Matrix (Fin 3) (Fin 3) ℝ) (v w : BrickmanVector) :
      dotProduct (A *ᵥ v) w = dotProduct v (star A *ᵥ w) := by
    have htA : star A = Aᵀ := by
      ext i j; simp [Matrix.star_apply, Matrix.transpose_apply]
    rw [dotProduct_comm (A *ᵥ v) w, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm, htA]
  have hm (v : BrickmanVector) : brickmanMass (U *ᵥ v) = brickmanMass v := by
    rw [brickmanMass_eq_dot, brickmanMass_eq_dot, hAdj, Matrix.mulVec_mulVec,
      hUstarU, Matrix.one_mulVec]
  have hform (v : BrickmanVector) : brickmanForm C (U *ᵥ v) = brickmanDiag d v := by
    unfold brickmanForm
    rw [hAdj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hD]
    simp [brickmanDiag, dotProduct, Matrix.mulVec_diagonal, pow_two, mul_left_comm]
  let a := star U *ᵥ x
  let b := star U *ᵥ y
  have hax : U *ᵥ a = x := by simp [a, Matrix.mulVec_mulVec, hUU]
  have hby : U *ᵥ b = y := by simp [b, Matrix.mulVec_mulVec, hUU]
  have ham : brickmanMass a = 1 := by rw [← hm, hax, hx]
  have hbm : brickmanMass b = 1 := by rw [← hm, hby, hy]
  have had : brickmanDiag d a = 0 := by rw [← hform, hax, hcx]
  have hbd : brickmanDiag d b = 0 := by rw [← hform, hby, hcy]
  have hfc : Continuous (fun v : BrickmanVector => f (U *ᵥ v)) :=
    hf.comp (continuous_brickmanMulVec U)
  obtain ⟨z, hz, hdz, hfz⟩ := brickman_diagonal_interpolation d _ hfc
    (fun v => by rw [Matrix.mulVec_neg, heven]) a b ham hbm had hbd t
    (by simpa only [hax, hby] using ht)
  exact ⟨U *ᵥ z, (hm z).trans hz, (hform z).trans hdz, hfz⟩

private theorem brickman_blend_mem_uIcc (a b r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    r * a + (1 - r) * b ∈ Set.uIcc a b := by
  rcases le_total a b with hab | hab
  · rw [Set.uIcc_of_le hab]
    constructor <;> nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hab),
      mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hab)]
  · rw [Set.uIcc_comm, Set.uIcc_of_le hab]
    constructor <;> nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hab),
      mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hab)]

/-- Brickman's joint range interpolation on the real two-sphere. -/
theorem brickman_joint_interpolation
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (x y : BrickmanVector) (hx : brickmanMass x = 1) (hy : brickmanMass y = 1)
    (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    ∃ z : BrickmanVector, brickmanMass z = 1 ∧
      brickmanForm A z = r * brickmanForm A x + (1 - r) * brickmanForm A y ∧
      brickmanForm B z = r * brickmanForm B x + (1 - r) * brickmanForm B y := by
  by_cases hAx : brickmanForm A x = brickmanForm A y
  · let C := A - (brickmanForm A x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hC : C.IsHermitian := hA.sub (brickman_isHermitian_smul _ Matrix.isHermitian_one)
    have hq (v : BrickmanVector) (hv : brickmanMass v = 1) :
        brickmanForm C v = brickmanForm A v - brickmanForm A x := by
      simp [C, brickmanForm_sub, brickmanForm_smul, brickmanForm_one, hv]
    have hcx : brickmanForm C x = 0 := by rw [hq _ hx, sub_self]
    have hcy : brickmanForm C y = 0 := by rw [hq _ hy, hAx, sub_self]
    obtain ⟨z, hz, hCz, hBz⟩ := brickman_zero_form_interpolation C hC (brickmanForm B)
      (continuous_brickmanForm B) (brickmanForm_neg B) x y hx hy hcx hcy _
      (brickman_blend_mem_uIcc _ _ r hr)
    rw [hq _ hz] at hCz
    refine ⟨z, hz, ?_, hBz⟩
    rw [← hAx, sub_eq_zero.mp hCz]
    ring
  · let s := (brickmanForm B y - brickmanForm B x) / (brickmanForm A y - brickmanForm A x)
    let μ := brickmanForm B x - s * brickmanForm A x
    let C := B - s • A - μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hC : C.IsHermitian :=
      (hB.sub (brickman_isHermitian_smul _ hA)).sub (brickman_isHermitian_smul _ Matrix.isHermitian_one)
    have hq (v : BrickmanVector) (hv : brickmanMass v = 1) :
        brickmanForm C v = brickmanForm B v - s * brickmanForm A v - μ := by
      simp [C, brickmanForm_sub, brickmanForm_smul, brickmanForm_one, hv]
    have hs : s * (brickmanForm A y - brickmanForm A x) =
        brickmanForm B y - brickmanForm B x := by
      dsimp [s]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hAx))
    have hcx : brickmanForm C x = 0 := by rw [hq _ hx, sub_self]
    have hcy : brickmanForm C y = 0 := by
      rw [hq _ hy]; dsimp [μ]
      nlinarith only [hs]
    obtain ⟨z, hz, hCz, hAz⟩ := brickman_zero_form_interpolation C hC (brickmanForm A)
      (continuous_brickmanForm A) (brickmanForm_neg A) x y hx hy hcx hcy _
      (brickman_blend_mem_uIcc _ _ r hr)
    rw [hq _ hz] at hCz
    rw [hAz] at hCz
    refine ⟨z, hz, hAz, ?_⟩
    dsimp [μ] at hCz
    linear_combination hCz + (1 - r) * hs

/-- The joint numerical range of a pair of real symmetric quadratic forms on
the real two-sphere is convex. -/
theorem convex_brickman_joint_range
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Convex ℝ {v : ℝ × ℝ | ∃ x : BrickmanVector,
      brickmanMass x = 1 ∧ v = (brickmanForm A x, brickmanForm B x)} := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  have hb' : b = 1 - a := by linarith
  obtain ⟨z, hz, hAz, hBz⟩ := brickman_joint_interpolation A B hA hB x y hx hy a ⟨ha, ha1⟩
  exact ⟨z, hz, by simp [hAz, hBz, hb']⟩

private noncomputable def brickmanComplexForm (u : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (u i).re * (u j).re + (u i).im * (u j).im

private theorem brickmanComplexForm_isHermitian (u : Fin 3 → ℂ) :
    (brickmanComplexForm u).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, brickmanComplexForm, mul_comm]

private theorem brickmanComplexForm_apply (u : Fin 3 → ℂ) (x : BrickmanVector) :
    brickmanForm (brickmanComplexForm u) x =
      ‖∑ j, u j * (x j : ℂ)‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [brickmanForm, brickmanComplexForm, dotProduct, Matrix.mulVec,
    Complex.re_sum, Complex.im_sum, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, Fin.sum_univ_three]
  ring

/-- Taking the squared modulus of two complex coordinate maps on real unit
vectors gives the same joint interpolation property. -/
theorem brickman_squared_moduli_interpolation
    (u v : Fin 3 → ℂ) (x y : BrickmanVector) (hx : brickmanMass x = 1) (hy : brickmanMass y = 1)
    (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    ∃ z : BrickmanVector, brickmanMass z = 1 ∧
      ‖∑ j, u j * (z j : ℂ)‖ ^ 2 =
        r * ‖∑ j, u j * (x j : ℂ)‖ ^ 2 + (1 - r) * ‖∑ j, u j * (y j : ℂ)‖ ^ 2 ∧
      ‖∑ j, v j * (z j : ℂ)‖ ^ 2 =
        r * ‖∑ j, v j * (x j : ℂ)‖ ^ 2 + (1 - r) * ‖∑ j, v j * (y j : ℂ)‖ ^ 2 := by
  simpa only [brickmanComplexForm_apply] using
    brickman_joint_interpolation _ _ (brickmanComplexForm_isHermitian u)
      (brickmanComplexForm_isHermitian v) x y hx hy r hr

/-- The coordinate-basis mixture used in the tridisk Takagi reduction. -/
theorem brickman_squared_moduli_basis_mixture
    (u v : Fin 3 → ℂ) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    ∃ z : BrickmanVector, brickmanMass z = 1 ∧
      ‖∑ j, u j * (z j : ℂ)‖ ^ 2 = r * ‖u 0‖ ^ 2 + (1 - r) * ‖u 1‖ ^ 2 ∧
      ‖∑ j, v j * (z j : ℂ)‖ ^ 2 = r * ‖v 0‖ ^ 2 + (1 - r) * ‖v 1‖ ^ 2 := by
  simpa [Fin.sum_univ_three] using
    brickman_squared_moduli_interpolation u v ![1, 0, 0] ![0, 1, 0]
      (by simp [brickmanMass, Fin.sum_univ_three]) (by simp [brickmanMass, Fin.sum_univ_three]) r hr

end Tridisk

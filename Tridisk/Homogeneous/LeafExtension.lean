import Tridisk.Homogeneous.LeafPairings
import Tridisk.Foundations.RealGramProgram
import Tridisk.Foundations.TorusMaximum

/-! The leaf-extension argument by a tilt of the parent diagonal.
Taking the scalar chord changes only this diagonal in the core. -/

namespace Tridisk

open scoped BigOperators ENNReal

noncomputable section

/-- Coefficient matrix obtained by placing a new coordinate first and attaching
its only mixed monomial to the parent. The two matrix entries each contain half
of the ordinary mixed coefficient. -/
def pendantMatrix {d : ℕ} (A : Fin d → Fin d → ℂ) (p : Fin d) (a b : ℂ) :
    Fin (d+1) → Fin (d+1) → ℂ :=
  Fin.cases (Fin.cases a (fun j => if j = p then b / 2 else 0))
    (fun i => Fin.cases (if i = p then b / 2 else 0) (A i))

/-- Tilt of a single diagonal entry. -/
def pendantTilt {d : ℕ} (A : Fin d → Fin d → ℂ) (p : Fin d) (c : ℂ) :
    Fin d → Fin d → ℂ :=
  fun i j => A i j + if i = p ∧ j = p then c else 0

private theorem pendant_split_sum {d : ℕ} (A : Fin d → Fin d → ℂ) (p : Fin d) (a b : ℂ)
    (v : Fin (d+1) → Fin (d+1) → ℂ) (hv : v 0 p.succ = v p.succ 0) :
    (∑ i, ∑ j, pendantMatrix A p a b i j * v i j) =
      (∑ i : Fin d, ∑ j : Fin d, A i j * v i.succ j.succ) + a * v 0 0 +
      b * v p.succ 0 := by
  classical
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, pendantMatrix, Fin.cases_zero, Fin.cases_succ]
  rw [Finset.sum_add_distrib]
  have hs (f : Fin d → ℂ) : (∑ i, (if i = p then b / 2 else 0) * f i) =
      (b / 2) * f p := by
    simp [ite_mul]
  rw [hs, hs, hv]
  ring

private theorem pendant_pairing {d : ℕ} {ι : Type} [Fintype ι]
    (A : Fin d → Fin d → ℂ) (p : Fin d) (a b : ℂ) (u : Fin (d+1) → ι → ℂ) :
    quadraticPairing (pendantMatrix A p a b) u =
      quadraticPairing A (fun (i : Fin d) (k : ι) => u i.succ k) +
        (∑ k, (a * (u 0 k * u 0 k) + b * (u p.succ k * u 0 k))) := by
  unfold quadraticPairing
  have hv : (∑ k : ι, u 0 k * u p.succ k) = (∑ k : ι, u p.succ k * u 0 k) :=
    Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have H := pendant_split_sum A p a b (fun i j => ∑ k : ι, u i k * u j k) hv
  dsimp only at H
  rw [H, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  ring

private theorem pendant_scalar {d : ℕ}
    (A : Fin d → Fin d → ℂ) (p : Fin d) (a b : ℂ) (u : Fin d → ℂ) (z : ℂ) :
    MvPolynomial.eval (Fin.cons z u) (quadraticPolynomial (pendantMatrix A p a b)) =
      MvPolynomial.eval u (quadraticPolynomial A) + (a * (z * z) + b * (u p * z)) := by
  rw [eval_quadraticPolynomial, eval_quadraticPolynomial]
  let uz : Fin (d+1) → ℂ := Fin.cons z u
  let v (i j : Fin (d+1)) : ℂ := uz i * uz j
  have hv : v 0 p.succ = v p.succ 0 := mul_comm (uz 0) (uz p.succ)
  have H := pendant_split_sum A p a b v hv
  dsimp only [v, uz] at H
  rw [H]
  simp [Fin.cons_zero, Fin.cons_succ]
  ring

private theorem pendant_tilt_sum {d : ℕ} (A : Fin d → Fin d → ℂ) (p : Fin d) (c : ℂ)
    (v : Fin d → Fin d → ℂ) :
    (∑ i, ∑ j, pendantTilt A p c i j * v i j) =
      (∑ i, ∑ j, A i j * v i j) + c * v p p := by
  classical
  simp only [pendantTilt, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp [ite_and]

/-- Pad with two private cancelling complex coordinates per column. This
preserves bilinear moments while making all column norms equal to one. -/
private theorem exists_unit_pendant_columns {d : ℕ} {ι : Type} [Fintype ι]
    (u : Fin d → ι → ℂ) (hu : ∀ i, ∑ k, ‖u i k‖ ^ 2 ≤ 1) :
    ∃ v : Fin d → (ι ⊕ (Fin d ⊕ Fin d)) → ℂ,
      (∀ i, ∑ k, ‖v i k‖ ^ 2 = 1) ∧
      ∀ i j, (∑ k, v i k * v j k) = ∑ k, u i k * u j k := by
  classical
  let t (i : Fin d) := Real.sqrt ((1 - ∑ k, ‖u i k‖ ^ 2) / 2)
  let v (i : Fin d) : ι ⊕ (Fin d ⊕ Fin d) → ℂ :=
    Sum.elim (u i) (Sum.elim (fun j => if j = i then (t i : ℂ) else 0)
      (fun j => if j = i then Complex.I * (t i : ℂ) else 0))
  refine ⟨v, ?_, ?_⟩
  · intro i
    have ht : 0 ≤ t i := Real.sqrt_nonneg _
    have htsq : (t i) ^ 2 = (1 - ∑ k, ‖u i k‖ ^ 2) / 2 :=
      Real.sq_sqrt (by linarith [hu i])
    simp only [Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr, apply_ite,
      norm_zero, zero_pow (by decide : 2 ≠ 0), norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    simp [htsq]
  · intro i j
    simp only [Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr]
    by_cases h : i = j
    · subst j
      simp [ite_mul, mul_ite, Complex.I_mul_I, mul_mul_mul_comm]
    · have h0 (x y : ℂ) :
          (∑ k : Fin d, (if k = i then x else 0) * (if k = j then y else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k = i
        · have hkj : k ≠ j := fun hj => h (hk.symm.trans hj)
          simp [hkj]
        · simp [hk]
      rw [h0, h0, add_zero, add_zero]

private theorem pendant_scalar_norm_lower {d : ℕ} (A : Fin d → Fin d → ℂ) (p : Fin d)
    (a b D : ℂ) (C : ℝ)
    (hscalar : ∀ u : ℂ, ‖u‖ = 1 → ∃ z : ℂ, ‖z‖ = 1 ∧
      C + (D * (u*u)).re ≤ (a*(z*z) + b*(u*z)).re) :
    C + (polydiskNorm (quadraticPolynomial (pendantTilt A p D))).toReal ≤
      (polydiskNorm (quadraticPolynomial (pendantMatrix A p a b))).toReal := by
  rw [polydiskNorm_eq_torusNorm, polydiskNorm_eq_torusNorm]
  obtain ⟨w, hw⟩ := exists_torus_norming_point (quadraticPolynomial (pendantTilt A p D))
  rw [hw, ENNReal.toReal_ofReal (norm_nonneg _)]
  obtain ⟨s, hs, hs'⟩ := exists_square_phase
    (MvPolynomial.eval w.val (quadraticPolynomial (pendantTilt A p D)))
  let u (i : Fin d) := s * w.val i
  have hu : ∀ i, ‖u i‖ = 1 := by intro i; simp [u,norm_mul,hs,w.property i]
  have hrot (B : Fin d → Fin d → ℂ) : MvPolynomial.eval u (quadraticPolynomial B) =
      s ^ 2 * MvPolynomial.eval w.val (quadraticPolynomial B) := by
    simp only [eval_quadraticPolynomial, u]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  obtain ⟨z, hz, hbound⟩ := hscalar (u p) (hu p)
  let x : Torus (d+1) := ⟨Fin.cons z u, Fin.cases hz hu⟩
  have hnorm :
      ‖MvPolynomial.eval x.val (quadraticPolynomial (pendantMatrix A p a b))‖ ≤
        (torusNorm (quadraticPolynomial (pendantMatrix A p a b))).toReal := by
    have hh := ENNReal.toReal_mono (torusNorm_lt_top _).ne
      (le_iSup (fun y : Torus (d+1) => ENNReal.ofReal
        ‖MvPolynomial.eval y.val (quadraticPolynomial (pendantMatrix A p a b))‖) x)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hh
  refine le_trans ?_ ((Complex.re_le_norm _).trans hnorm)
  change _ ≤ (MvPolynomial.eval (Fin.cons z u)
    (quadraticPolynomial (pendantMatrix A p a b))).re
  rw [pendant_scalar, Complex.add_re]
  have he := hrot (pendantTilt A p D)
  rw [← he] at hs'
  rw [eval_quadraticPolynomial, pendant_tilt_sum A p D, Complex.add_re,
    ← eval_quadraticPolynomial] at hs'
  linarith only [hs', hbound]

/-- The abstract transfer step. A common affine parent-moment bound for the
leaf is transferred through the given core inequality on the tilted diagonal. -/
theorem pendant_extension_of_chord {d : ℕ} (A : Fin d → Fin d → ℂ) (p : Fin d)
    (a b D : ℂ) (C g : ℝ) (hg : 0 ≤ g)
    (hcore : schurAglerNorm (quadraticPolynomial (pendantTilt A p D)) ≤
      ENNReal.ofReal g * polydiskNorm (quadraticPolynomial (pendantTilt A p D)))
    (hscalar : ∀ u : ℂ, ‖u‖ = 1 →
      ∃ z : ℂ, ‖z‖ = 1 ∧ C + (D * (u*u)).re ≤ (a*(z*z) + b*(u*z)).re)
    (hcol : ∀ (ι : Type) [Fintype ι] (u z : ι → ℂ),
      (∑ k, ‖u k‖ ^ 2 = 1) → (∑ k, ‖z k‖ ^ 2 = 1) →
      (∑ k, (a*(z k*z k) + b*(u k*z k))).re ≤ g*C + (D * ∑ k, u k*u k).re) :
    schurAglerNorm (quadraticPolynomial (pendantMatrix A p a b)) ≤
      ENNReal.ofReal g * polydiskNorm (quadraticPolynomial (pendantMatrix A p a b)) := by
  let P := quadraticPolynomial (pendantMatrix A p a b)
  let Q := quadraticPolynomial (pendantTilt A p D)
  have hPD {n : ℕ} (q : Polynomial n) : polydiskNorm q ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top _).ne
  have hq := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hPD Q)) hcore
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hg] at hq
  have hsc := pendant_scalar_norm_lower A p a b D C hscalar
  change C + (polydiskNorm Q).toReal ≤ (polydiskNorm P).toReal at hsc
  rw [schurAglerNorm_quadraticPolynomial]
  refine sSup_le ?_
  rintro _ ⟨ι, hι, u, hunit, rfl⟩
  obtain ⟨v, hv, he⟩ := exists_unit_pendant_columns u hunit
  have hpair : quadraticPairing (pendantMatrix A p a b) v =
      quadraticPairing (pendantMatrix A p a b) u := by simp only [quadraticPairing, he]
  obtain ⟨s, hs, hs'⟩ := exists_square_phase (quadraticPairing (pendantMatrix A p a b) v)
  let v' (i : Fin (d+1)) (j : ι ⊕ (Fin (d+1) ⊕ Fin (d+1))) := s * v i j
  have hv' (i : Fin (d+1)) : ∑ k, ‖v' i k‖ ^ 2 = 1 := by
    simpa [v', norm_mul, hs] using hv i
  have hcv := hcol _ (fun k => v' p.succ k) (v' 0) (hv' _) (hv' _)
  have htilted : quadraticPairing (pendantTilt A p D) (fun i => v' i.succ) =
      quadraticPairing A (fun i => v' i.succ) + D * ∑ k, v' p.succ k * v' p.succ k := by
    unfold quadraticPairing
    exact pendant_tilt_sum A p D _
  have hbound :
      (quadraticPairing (pendantTilt A p D) (fun i => v' i.succ)).re ≤
      (schurAglerNorm Q).toReal := by
    have hh := quadraticPairing_le_pairingNorm (pendantTilt A p D) (fun i => v' i.succ)
      (fun i => (hv' _).le)
    rw [← schurAglerNorm_quadraticPolynomial] at hh
    have hc := ENNReal.toReal_mono (schurAglerNorm_lt_top Q).ne hh
    exact (Complex.re_le_norm _).trans (by simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hc)
  rw [htilted, Complex.add_re] at hbound
  have hreal : ‖quadraticPairing (pendantMatrix A p a b) u‖ =
      (quadraticPairing (pendantMatrix A p a b) v').re := by
    dsimp only [v']
    rw [quadraticPairing_rotate, hs', hpair]
  have hfinal : ‖quadraticPairing (pendantMatrix A p a b) u‖ ≤
      g * (polydiskNorm P).toReal := by
    rw [hreal, pendant_pairing, Complex.add_re]
    have hh := mul_le_mul_of_nonneg_left hsc hg
    nlinarith only [hcv, hbound, hq, hh]
  change ENNReal.ofReal _ ≤ ENNReal.ofReal g * polydiskNorm P
  rw [← ENNReal.ofReal_toReal (hPD P), ← ENNReal.ofReal_mul hg]
  exact ENNReal.ofReal_le_ofReal hfinal

private theorem pendant_ofReal_mul_re (r : ℝ) (v : ℂ) :
    ((r : ℂ) * v).re = r * v.re := by
  simp [Complex.mul_re]

/-- The leaf extension for a normalized real square coefficient and nonnegative
mixed coefficient. The core bound is used only at the chord's diagonal tilt. -/
theorem pendant_extension_normalized {d : ℕ} (A : Fin d → Fin d → ℂ)
    (p : Fin d) {r g : ℝ} (hr : 0 ≤ r) (hg : 7 * Real.sqrt 21 / 27 ≤ g)
    (hcore : schurAglerNorm (quadraticPolynomial (pendantTilt A p (leafChordSlope r))) ≤
      ENNReal.ofReal g * polydiskNorm
        (quadraticPolynomial (pendantTilt A p (leafChordSlope r)))) :
    schurAglerNorm (quadraticPolynomial (pendantMatrix A p 1 r)) ≤
      ENNReal.ofReal g * polydiskNorm (quadraticPolynomial (pendantMatrix A p 1 r)) := by
  have hgn : 0 ≤ g := le_trans (by positivity) hg
  refine pendant_extension_of_chord A p 1 r (leafChordSlope r) (leafChordCenter r) g
    hgn hcore ?_ ?_
  · intro u hu
    obtain ⟨z, hz, hh⟩ := exists_leaf_scalar_phase_ge_chord hr hu
    refine ⟨z, hz, ?_⟩
    simpa only [one_mul, pendant_ofReal_mul_re] using hh
  · intro ι hι u z hu hz
    letI := hι
    have hh := leaf_column_re_le_chord_add hr hu hz
    have hc := leaf_chord_center_add_margin_le hr hg
    simp only [one_mul, pendant_ofReal_mul_re]
    linarith only [hh, hc]

private theorem pendant_square_phase_eq (a : ℂ) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ a * (α * α) = (‖a‖ : ℂ) := by
  obtain ⟨α, hα, ha⟩ := exists_square_phase a
  refine ⟨α, hα, ?_⟩
  have he : a * (α * α) = α ^ 2 * a := by ring
  rw [he]
  apply Complex.ext
  · exact ha
  · have hh : ‖α ^ 2 * a‖ = ‖a‖ := by simp [norm_mul, norm_pow, hα]
    have hv := congrArg (fun x : ℝ => x ^ 2) hh
    change ‖α ^ 2 * a‖ ^ 2 = ‖a‖ ^ 2 at hv
    rw [Complex.sq_norm, Complex.normSq_apply, ha] at hv
    simp only [Complex.ofReal_im]
    have ht : ((α ^ 2 * a).im) ^ 2 = 0 := by nlinarith only [hv]
    exact pow_eq_zero ht

private theorem pendant_zero_square {d : ℕ} (A : Fin d → Fin d → ℂ)
    (p : Fin d) (b : ℂ) {g : ℝ} (hg : 1 ≤ g)
    (hcore : ∀ D : ℂ, schurAglerNorm (quadraticPolynomial (pendantTilt A p D)) ≤
      ENNReal.ofReal g * polydiskNorm (quadraticPolynomial (pendantTilt A p D))) :
    schurAglerNorm (quadraticPolynomial (pendantMatrix A p 0 b)) ≤
      ENNReal.ofReal g * polydiskNorm (quadraticPolynomial (pendantMatrix A p 0 b)) := by
  refine pendant_extension_of_chord A p 0 b 0 ‖b‖ g (by linarith) (hcore 0) ?_ ?_
  · intro u hu
    obtain ⟨z, hz, he⟩ := pendant_square_phase_eq (b * u)
    refine ⟨z*z, by simp [norm_mul, hz], ?_⟩
    have he' : b * (u * (z * z)) = (‖b‖ : ℂ) := by
      rw [← mul_assoc, he, norm_mul, hu, mul_one]
    simp [he']
  · intro ι hι u z hu hz
    letI := hι
    have hc := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k => ‖u k‖) (fun k => ‖z k‖)
    simp only [hu, hz, Real.sqrt_one, one_mul] at hc
    have hh :
        (∑ k, b * (u k * z k)).re ≤ ‖b‖ := calc
      _ ≤ ‖∑ k, b * (u k * z k)‖ := Complex.re_le_norm _
      _ ≤ ∑ k, ‖b * (u k * z k)‖ := norm_sum_le _ _
      _ = ‖b‖ * ∑ k, ‖u k‖ * ‖z k‖ := by simp only [norm_mul, Finset.mul_sum]
      _ ≤ ‖b‖ := mul_le_of_le_one_right (norm_nonneg _) hc
    have hbg : ‖b‖ ≤ g * ‖b‖ := by
      simpa using mul_le_mul_of_nonneg_right hg (norm_nonneg b)
    simpa using hh.trans hbg

private theorem pendant_extension_pos_square {d : ℕ} (A : Fin d → Fin d → ℂ)
    (p : Fin d) {a b : ℂ} (ha : a ≠ 0) {g : ℝ} (hg : 7 * Real.sqrt 21 / 27 ≤ g)
    (hcore : ∀ D : ℂ, schurAglerNorm (quadraticPolynomial (pendantTilt A p D)) ≤
      ENNReal.ofReal g * polydiskNorm (quadraticPolynomial (pendantTilt A p D))) :
    schurAglerNorm (quadraticPolynomial (pendantMatrix A p a b)) ≤
      ENNReal.ofReal g * polydiskNorm (quadraticPolynomial (pendantMatrix A p a b)) := by
  obtain ⟨α, hα, ha'⟩ := pendant_square_phase_eq a
  have hα0 : α ≠ 0 := by
    intro he
    rw [he, norm_zero] at hα
    exact zero_ne_one hα
  let r := ‖b‖ / ‖a‖
  let A₀ := ‖a‖
  have hA₀ : 0 < A₀ := norm_pos_iff.mpr ha
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hAr : A₀ * r = ‖b‖ := by
    dsimp [A₀, r]
    field_simp [norm_ne_zero_iff.mpr ha]
  have hAr' : (A₀ : ℂ) * (r : ℂ) = (‖b‖ : ℂ) := by exact_mod_cast hAr
  obtain ⟨β, hβ, hb⟩ : ∃ β : ℂ, ‖β‖ = 1 ∧ b * α = (‖b‖ : ℂ) * β := by
    by_cases h : b = 0
    · exact ⟨1, norm_one, by simp [h]⟩
    have hp := norm_pos_iff.mpr h
    refine ⟨(b * α) / (‖b‖ : ℂ), ?_, ?_⟩
    · simp [norm_div, norm_mul, hα, hp.ne']
    · symm
      calc
        (‖b‖ : ℂ) * ((b * α) / (‖b‖ : ℂ)) =
            ((b * α) / (‖b‖ : ℂ)) * (‖b‖ : ℂ) := mul_comm _ _
        _ = b * α := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')
  let D : ℂ := (A₀ : ℂ) * (leafChordSlope r : ℂ) * (β * β)
  have hD (v : ℂ) : (D*v).re =
      A₀ * (leafChordSlope r * ((β * β) * v).re) := by
    have he : D * v =
        (A₀ : ℂ) * ((leafChordSlope r : ℂ) * ((β * β) * v)) := by dsimp [D]; ring
    rw [he, pendant_ofReal_mul_re, pendant_ofReal_mul_re]
  have hfactor (u w : ℂ) :
      a * ((α*w) * (α*w)) + b * (u * (α*w)) =
        (A₀ : ℂ) * (w*w + (r : ℂ) * ((β*u)*w)) := by
    calc
      _ = (a*(α*α)) * (w*w) + (b*α) * (u*w) := by ring
      _ = _ := by rw [ha', hb, ← hAr']; change _ = _; ring
  have hgn : 0 ≤ g := le_trans (by positivity) hg
  refine pendant_extension_of_chord A p a b D (A₀ * leafChordCenter r) g
    hgn (hcore D) ?_ ?_
  · intro u hu
    obtain ⟨w, hw, hbound⟩ := exists_leaf_scalar_phase_ge_chord hr
      (u := β*u) (by simp [norm_mul, hβ, hu])
    refine ⟨α*w, by simp [norm_mul, hα, hw], ?_⟩
    have he : (β * β) * (u*u) = (β*u) * (β*u) := by ring
    rw [hfactor, hD, he, pendant_ofReal_mul_re, ← mul_add]
    exact mul_le_mul_of_nonneg_left hbound hA₀.le
  · intro ι hι u z hu hz
    letI := hι
    let U (k : ι) := β * u k
    let W (k : ι) := α⁻¹ * z k
    have hU : ∑ k, ‖U k‖ ^ 2 = 1 := by simpa [U, norm_mul, hβ] using hu
    have hW : ∑ k, ‖W k‖ ^ 2 = 1 := by simpa [W, norm_mul, norm_inv, hα] using hz
    have hw (k : ι) : α * W k = z k := by simp [W, ← mul_assoc, hα0]
    have hsum :
        (∑ k, (a*(z k*z k) + b*(u k*z k))) =
          (A₀ : ℂ) * ∑ k, (W k*W k + (r : ℂ)*(U k*W k)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by rw [← hw k, hfactor])
    have hparent : (β*β) * ∑ k, u k * u k = ∑ k, U k * U k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by dsimp [U]; ring)
    rw [hsum, hD, hparent, pendant_ofReal_mul_re]
    have hh := leaf_column_re_le_chord_add hr hU hW
    have hc := leaf_chord_center_add_margin_le hr hg
    have he :
        (∑ k, (W k*W k + (r : ℂ)*(U k*W k))).re ≤
          g * leafChordCenter r + leafChordSlope r * (∑ k, U k*U k).re := by
      linarith only [hh, hc]
    have h := mul_le_mul_of_nonneg_left he hA₀.le
    nlinarith only [h]

/-- Extending a core by one leaf preserves a bound at least
\(7\sqrt{21}/27\), provided the same bound holds after every diagonal
tilt at the parent. Both leaf coefficients may be arbitrary complex numbers. -/
theorem pendant_extension {d : ℕ} (A : Fin d → Fin d → ℂ) (p : Fin d) (a b : ℂ)
    {g : ℝ} (hg : 7 * Real.sqrt 21 / 27 ≤ g)
    (hcore : ∀ D : ℂ, schurAglerNorm (quadraticPolynomial (pendantTilt A p D)) ≤
      ENNReal.ofReal g * polydiskNorm (quadraticPolynomial (pendantTilt A p D))) :
    schurAglerNorm (quadraticPolynomial (pendantMatrix A p a b)) ≤
      ENNReal.ofReal g * polydiskNorm (quadraticPolynomial (pendantMatrix A p a b)) := by
  by_cases ha : a = 0
  · subst a
    have hz : (4 : ℝ) < Real.sqrt 21 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    exact pendant_zero_square A p b (by linarith only [hg, hz]) hcore
  · exact pendant_extension_pos_square A p ha hg hcore


end

end Tridisk


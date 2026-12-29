import Tridisk.FiniteMoments.PinnedMaximum

/-!
# The partial-shift matrix test and restriction

The padded energy inequalities are precisely the positive semidefinite
partial-shift defects. Restricting to any smaller degree ball preserves
feasibility and preserves objectives whose degree fits the smaller ball.
-/

namespace Tridisk.FiniteMoments

open Matrix
open scoped Matrix ComplexOrder ENNReal

variable {d M N : ℕ} {G : Gram d N}

/-- Zero-pad along a finite index embedding. -/
private noncomputable def pad {α β : Type} (f : α ↪ β) (x : α → ℂ) : β → ℂ :=
  Function.extend f x 0

@[simp] private theorem pad_apply {α β : Type} (f : α ↪ β) (x : α → ℂ) (a : α) :
    pad f x (f a) = x a :=
  f.injective.extend_apply x 0 a

private theorem pad_outside {α β : Type} (f : α ↪ β) (x : α → ℂ) (b : β)
    (h : ¬ ∃ a, f a = b) : pad f x b = 0 :=
  Function.extend_apply' (f := f) x (0 : β → ℂ) b h

private theorem sum_pad {α β : Type} [Fintype α] [Fintype β]
    (f : α ↪ β) (x : α → ℂ) (g : β → ℂ) :
    ∑ b, pad f x b * g b = ∑ a, x a * g (f a) := by
  classical
  calc
    _ = ∑ b ∈ Finset.univ.image f, pad f x b * g b := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      have h : ¬ ∃ a, f a = b := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hb
        exact hb
      rw [pad_outside f x b h, zero_mul]
    _ = _ := by rw [Finset.sum_image (fun _ _ _ _ e => f.injective e)]; simp

private theorem pad_star {α β : Type} (f : α ↪ β) (x : α → ℂ) :
    star (pad f x) = pad f (star x) := by
  funext b
  by_cases h : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := h
    simp [Pi.star_apply]
  · simp [Pi.star_apply, pad_outside, h]

private theorem submatrix_form {α β : Type} [Fintype α] [Fintype β] (A : Matrix β β ℂ)
    (f : α ↪ β) (x y : α → ℂ) :
    star x ⬝ᵥ A.submatrix f f *ᵥ y = star (pad f x) ⬝ᵥ A *ᵥ pad f y := by
  rw [pad_star, dotProduct, dotProduct, sum_pad]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  change (∑ a' : α, A (f a) (f a') * y a') = ∑ b : β, A (f a) b * pad f y b
  simp only [mul_comm (A (f a) _), sum_pad]

private theorem pad_restrict {α β : Type} (f : α ↪ β) (x : β → ℂ)
    (hx : ∀ b, (¬ ∃ a, f a = b) → x b = 0) :
    pad f (fun a => x (f a)) = x := by
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    simp
  · rw [pad_outside _ _ _ hb, hx b hb]

abbrev PinnedInput (d N : ℕ) := {a : DegreeBall d N // degree a.val < N}

private def pinnedInputEmbedding (d N : ℕ) : PinnedInput d N ↪ DegreeBall d N :=
  ⟨Subtype.val, fun _ _ => Subtype.ext⟩

private noncomputable def fullShiftDefect (G : Gram d N) (i : Fin d) : Gram d N :=
  G - (shiftMatrix N i)ᴴ * G * shiftMatrix N i

private theorem fullShiftDefect_form (G : Gram d N) (i : Fin d) (x y : Vectors d N) :
    star x ⬝ᵥ fullShiftDefect G i *ᵥ y = star x ⬝ᵥ G *ᵥ y -
      star (vectorShift N i x) ⬝ᵥ G *ᵥ vectorShift N i y := by
  unfold fullShiftDefect
  rw [Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star, shiftMatrix_mulVec, shiftMatrix_mulVec]

private theorem real_form_of_hermitian (A : Gram d N) (hA : A.IsHermitian)
    (x : Vectors d N) : (star x ⬝ᵥ A *ᵥ x).im = 0 := by
  have hreal : star (star x ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ x := by
    simp only [← star_dotProduct_star, Matrix.star_mulVec, hA.eq,
      ← Matrix.dotProduct_mulVec, star_star]
  have him := congrArg Complex.im hreal
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

/-- The Hermitian defect on strictly lower-degree input coefficients. This is
the difference of the two Gram compressions along inclusion and multiplication
by the coordinate, respectively. -/
noncomputable def pinnedDefect (G : Gram d N) (i : Fin d) :
    Matrix (PinnedInput d N) (PinnedInput d N) ℂ := by
  classical
  exact (fullShiftDefect G i).submatrix (pinnedInputEmbedding d N) (pinnedInputEmbedding d N)

private theorem fullShiftDefect_hermitian (hG : G.IsHermitian) (i : Fin d) :
    (fullShiftDefect G i).IsHermitian :=
  hG.sub (Matrix.isHermitian_conjTranspose_mul_mul _ hG)

theorem isPinnedGram_iff (G : Gram d N) :
    IsPinnedGram G ↔ G.PosSemidef ∧
      G (constantIndex d N) (constantIndex d N) = 1 ∧
      ∀ i, (pinnedDefect G i).PosSemidef := by
  classical
  let e := pinnedInputEmbedding d N
  constructor
  · intro h
    refine ⟨h.posSemidef, h.unitConstant, fun i => ⟨(fullShiftDefect_hermitian
      h.posSemidef.isHermitian i).submatrix e, fun x => ?_⟩⟩
    change 0 ≤ star x ⬝ᵥ (fullShiftDefect G i).submatrix e e *ᵥ x
    rw [submatrix_form]
    have hx : ∀ a : DegreeBall d N, N ≤ degree a.val → pad e x a = 0 := by
      intro a ha
      apply pad_outside
      rintro ⟨b, rfl⟩
      exact (not_lt_of_ge ha) b.property
    rw [Complex.nonneg_iff]
    refine ⟨?_, (real_form_of_hermitian _ (fullShiftDefect_hermitian h.posSemidef.isHermitian i) _).symm⟩
    rw [fullShiftDefect_form, Complex.sub_re]
    exact sub_nonneg.mpr (h.shiftEnergy i _ hx)
  · rintro ⟨hp, hu, hd⟩
    refine ⟨hp, hu, fun i x hx => ?_⟩
    have hpad : pad e (fun a => x (e a)) = x := by
      apply pad_restrict
      intro b hb
      apply hx b
      exact le_of_not_gt fun h => hb ⟨⟨b, h⟩, rfl⟩
    have h := (hd i).2 (fun a => x (e a))
    change 0 ≤ star (fun a => x (e a)) ⬝ᵥ
      (fullShiftDefect G i).submatrix e e *ᵥ (fun a => x (e a)) at h
    rw [submatrix_form, hpad, fullShiftDefect_form, Complex.nonneg_iff,
      Complex.sub_re] at h
    exact sub_nonneg.mp h.1

def pinnedStepIndex (a : PinnedInput d N) (i : Fin d) : DegreeBall d N :=
  ⟨a.val.val + coordinate i, by simp; exact a.property⟩

theorem pinnedDefect_entry (G : Gram d N) (i : Fin d) (a b : PinnedInput d N) :
    pinnedDefect G i a b = G a.val b.val - G (pinnedStepIndex a i) (pinnedStepIndex b i) := by
  classical
  have hsa : degree (a.val.val + coordinate i) ≤ N := (pinnedStepIndex a i).property
  have hsb : degree (b.val.val + coordinate i) ≤ N := (pinnedStepIndex b i).property
  have hs := fullShiftDefect_form G i (Pi.single a.val 1) (Pi.single b.val 1)
  rw [vectorShift_single, vectorShift_single, advance, dif_pos hsa, advance, dif_pos hsb] at hs
  simpa [pinnedDefect, pinnedInputEmbedding, pinnedStepIndex, ← Pi.single_star,
    Matrix.mulVec_single_one, single_one_dotProduct] using hs

theorem pinnedDefect_eq_compressions (G : Gram d N) (i : Fin d) :
    pinnedDefect G i = G.submatrix Subtype.val Subtype.val -
      G.submatrix (fun a => pinnedStepIndex a i) (fun b => pinnedStepIndex b i) := by
  ext a b
  exact pinnedDefect_entry G i a b

/-- Embed a smaller ball by retaining the same monomial exponents. -/
def includeDegreeBall (h : M ≤ N) : DegreeBall d M ↪ DegreeBall d N :=
  ⟨fun a => ⟨a.val, a.property.trans h⟩, fun _ _ e => Subtype.ext (congrArg (fun a : DegreeBall d N => a.val) e)⟩

def restrictGram (G : Gram d N) (h : M ≤ N) : Gram d M :=
  G.submatrix (includeDegreeBall h) (includeDegreeBall h)

theorem IsPinnedGram.restrict (hG : IsPinnedGram G) (h : M ≤ N) :
    IsPinnedGram (restrictGram G h) := by
  classical
  obtain ⟨hp, hu, hd⟩ := (isPinnedGram_iff G).mp hG
  apply (isPinnedGram_iff _).mpr
  refine ⟨hp.submatrix _, hu, fun i => ?_⟩
  let e : PinnedInput d M → PinnedInput d N :=
    fun a => ⟨includeDegreeBall h a.val, a.property.trans_le h⟩
  have he : pinnedDefect (restrictGram G h) i = (pinnedDefect G i).submatrix e e := by
    ext a b
    simp only [Matrix.submatrix_apply, pinnedDefect_entry]
    rfl
  rw [he]
  exact (hd i).submatrix e

theorem restrictGram_polynomial_energy (G : Gram d N) (p : Polynomial d)
    (h : M ≤ N) (hp : p.totalDegree ≤ M) :
    gramEnergy (restrictGram G h) (polynomialVector M p) = gramEnergy G (polynomialVector N p) := by
  let e : DegreeBall d M ↪ DegreeBall d N := includeDegreeBall h
  have hpad : pad e (polynomialVector M p) = polynomialVector N p := by
    have hre : (fun a => polynomialVector N p (e a)) = polynomialVector M p := by
      funext a
      rw [polynomialVector_apply, polynomialVector_apply]
      rfl
    rw [← hre]
    apply pad_restrict
    intro b hb
    apply (polynomialVector_mem_grade p hp) b
    exact lt_of_not_ge fun hd => hb ⟨⟨b.val, hd⟩, Subtype.ext rfl⟩
  unfold gramEnergy restrictGram
  rw [submatrix_form, hpad]

theorem pinnedNorm_antitone (p : Polynomial d) (h : M ≤ N) (hp : p.totalDegree ≤ M) :
    pinnedNorm N p ≤ pinnedNorm M p := by
  refine iSup_le fun G => ?_
  rw [← restrictGram_polynomial_energy G.val p h hp,
    ← pinnedMomentVector_norm_sq (G.property.restrict h), Real.sqrt_sq (norm_nonneg _)]
  exact pinnedMoment_le_pinnedNorm (G.property.restrict h) p

end Tridisk.FiniteMoments

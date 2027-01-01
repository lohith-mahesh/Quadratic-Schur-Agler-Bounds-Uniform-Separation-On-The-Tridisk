import Tridisk.MixedDegree.PinnedSlicePolygon

/-! A finite adjacent-chord cover of a normalized lens, including the
anisotropic scaling and the reflected half. -/

namespace Tridisk.MixedDegree

private theorem exists_adjacent_enclosure (X : ℕ → ℝ) (n : ℕ) (x : ℝ)
    (h₀ : X 0 ≤ x) (h₁ : x ≤ X n) (hn : 0 < n) :
    ∃ i < n, X i ≤ x ∧ x ≤ X (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hℕ : n=0
    · subst n
      exact ⟨0,by decide,h₀,h₁⟩
    · by_cases h : x ≤ X n
      · obtain ⟨i,hi,hl,hr⟩ := ih h (Nat.pos_of_ne_zero hℕ)
        exact ⟨i,hi.trans (Nat.lt_succ_self _),hl,hr⟩
      · exact ⟨n,Nat.lt_succ_self _,(lt_of_not_ge h).le,h₁⟩

private def pinnedSliceAnisotropicScale (A B : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨A*z.re,B*z.im⟩
  map_add' z w := by apply Complex.ext <;> simp <;> ring
  map_smul' s z := by apply Complex.ext <;> simp [Complex.real_smul] <;> ring

/-- Consecutive verified tangent chords cover the whole scaled lens.
Only the endpoint equations and a right-side reach check are needed;
no sorting or geometric assumptions about the input vertices are trusted. -/
theorem pinnedSliceLens_mem_convexHull_of_tangent_cover
    (V : Set ℂ) (n : ℕ) (X Y : ℕ → ℝ) (c A B : ℝ)
    (hn : 0 < n) (hc : 0 ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hx₀ : X 0 = 0) (hx₁ : 1-c ≤ X n)
    (hy : ∀ i ≤ n, 0 ≤ Y i)
    (ht : ∀ i < n, ∃ p q : ℝ, 0 < q ∧ p^2+q^2=1 ∧
      p*(X i+c)+q*Y i=1 ∧ p*(X (i+1)+c)+q*Y (i+1)=1)
    (hVt : ∀ i ≤ n, (⟨A*X i,B*Y i⟩ : ℂ) ∈ V)
    (hVb : ∀ i ≤ n, (⟨A*X i,B*(-Y i)⟩ : ℂ) ∈ V)
    (hVneg : ∀ z ∈ V, -z ∈ V)
    (z : ℂ) (hz : (|z.re|/A+c)^2+(z.im/B)^2 ≤ 1) :
    z ∈ convexHull ℝ V := by
  let W : Set ℂ := {q | ∃ i ≤ n, q=⟨X i,Y i⟩ ∨ q=⟨X i,-Y i⟩}
  have hnorm (x y : ℝ) (hx : 0 ≤ x) (h : (|x|+c)^2+y^2≤1) :
      (⟨x,y⟩ : ℂ) ∈ convexHull ℝ W := by
    have hxC : 0 ≤ x+c := add_nonneg hx hc
    rw [abs_of_nonneg hx] at h
    have hh : x+c≤1 := (sq_le_sq₀ hxC zero_le_one).1 (by nlinarith only [h,sq_nonneg y])
    have hxe : x ≤ X n := (show x≤1-c by linarith only [hh]).trans hx₁
    obtain ⟨i,hi,hL,hR⟩ := exists_adjacent_enclosure X n x (by simpa only [hx₀] using hx) hxe hn
    obtain ⟨p,q,hq,hP,hT,hT'⟩ := ht i hi
    have hi' : i+1 ≤ n := Nat.succ_le_of_lt hi
    rw [← abs_of_nonneg hx] at h
    exact pinnedSliceLens_mem_convexHull_of_tangent_chord W x y c p q (X i) (X (i+1))
      (Y i) (Y (i+1)) h hx hq hP hL hR (hy i hi.le) (hy (i+1) hi') hT hT'
      ⟨i,hi.le,Or.inl rfl⟩ ⟨i+1,hi',Or.inl rfl⟩ ⟨i,hi.le,Or.inr rfl⟩ ⟨i+1,hi',Or.inr rfl⟩
  have hpos (w : ℂ) (hw : 0 ≤ w.re) (he : (|w.re|/A+c)^2+(w.im/B)^2≤1) :
      w ∈ convexHull ℝ V := by
    let F := pinnedSliceAnisotropicScale A B
    let u : ℂ := ⟨w.re/A,w.im/B⟩
    have hu : u ∈ convexHull ℝ W := hnorm _ _ (div_nonneg hw hA.le)
      (by rwa [abs_div,abs_of_nonneg hA.le])
    have hFu : F u=w := by
      apply Complex.ext
      · change A*(w.re/A)=w.re
        field_simp [hA.ne']
      · change B*(w.im/B)=w.im
        field_simp [hB.ne']
    have hFw : w ∈ F '' convexHull ℝ W := ⟨u,hu,hFu⟩
    rw [LinearMap.image_convexHull] at hFw
    apply convexHull_mono _ hFw
    rintro v ⟨w,⟨i,hi,hW|hW⟩,rfl⟩
    · rw [hW]
      exact hVt i hi
    · rw [hW]
      exact hVb i hi
  by_cases hp : 0 ≤ z.re
  · exact hpos z hp hz
  have hpneg : 0 ≤ (-z).re := by
    simpa only [Complex.neg_re,neg_nonneg] using (le_of_not_ge hp : z.re ≤ 0)
  have hzneg : (|(-z).re|/A+c)^2+((-z).im/B)^2≤1 := by
    simpa only [Complex.neg_re,Complex.neg_im,abs_neg,neg_div,neg_sq] using hz
  have hnz : -z ∈ convexHull ℝ V := hpos (-z) hpneg hzneg
  let N : ℂ →ₗ[ℝ] ℂ := -LinearMap.id
  have hNz : z ∈ N '' convexHull ℝ V := ⟨-z,hnz,by simp [N]⟩
  rw [LinearMap.image_convexHull] at hNz
  apply convexHull_mono _ hNz
  rintro w ⟨v,hv,rfl⟩
  exact hVneg v hv

end Tridisk.MixedDegree

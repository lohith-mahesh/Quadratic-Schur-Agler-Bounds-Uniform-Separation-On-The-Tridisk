import Tridisk.ContactGeometry.LocalPooledCorner

/-! Sharp Euclidean recovery of the linear moments at a pinned corner. -/

namespace Tridisk.ContactGeometry

open Finset
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def l₂ (f : Fin 3 → ℝ) := Real.sqrt (∑ i, (f i)^2)

private theorem l₂_mono {f g : Fin 3 → ℝ} (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    l₂ f ≤ l₂ g :=
  Real.sqrt_le_sqrt (sum_le_sum fun i _ => (sq_le_sq₀ (hf i) ((hf i).trans (h i))).2 (h i))

private theorem l₂_add (f g : Fin 3 → ℝ) : l₂ (f+g) ≤ l₂ f+l₂ g :=
  pooled_real_l2_triangle f g

private theorem l₂_const (a : ℝ) (h : 0 ≤ a) : l₂ (fun _ => a) = Real.sqrt 3*a := by
  simp only [l₂,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_cast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_sq h]

private theorem l₂_mul (c : ℝ) (f : Fin 3 → ℝ) (h : 0 ≤ c) :
    l₂ (fun i => c*f i) = c*l₂ f := by
  simp only [l₂,mul_pow,← mul_sum,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq h]

private theorem l₂_pairs (f : Fin 3 → ℝ) :
    l₂ ![f 0+f 1,f 0+f 2,f 1+f 2] ≤ 2*l₂ f := by
  rw [← l₂_mul 2 f (by norm_num)]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three]
  change (f 0+f 1)^2+(f 0+f 2)^2+(f 1+f 2)^2 ≤
    (2*f 0)^2+(2*f 1)^2+(2*f 2)^2
  nlinarith only [sq_nonneg (f 0-f 1),sq_nonneg (f 0-f 2),sq_nonneg (f 1-f 2)]

omit [CompleteSpace H] in
private theorem pair_vectors (e : Fin 3 → H) :
    l₂ (fun i => ‖e i‖) ≤ l₂ ![‖e 0+e 1‖,‖e 0+e 2‖,‖e 1+e 2‖] := by
  apply Real.sqrt_le_sqrt
  simpa [Fin.sum_univ_three] using pooled_triangle_incidence (e 0) (e 1) (e 2)

private theorem l₂_recover (a : Fin 3 → ℂ) :
    (3/2)*l₂ (fun i => ‖a i‖) ≤
      l₂ (fun i => ‖((3:ℂ)/2)*a i+(∑ j,a j)/2‖) := by
  rw [← l₂_mul _ _ (by norm_num)]
  apply Real.sqrt_le_sqrt
  have h (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [l₂,Fin.sum_univ_three]
  simp_rw [h]
  simp [Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im,
    Complex.mul_re,Complex.mul_im]
  ring_nf
  nlinarith only [h (a 0),h (a 1),h (a 2),sq_nonneg ((a 0).re+(a 1).re+(a 2).re),
    sq_nonneg ((a 0).im+(a 1).im+(a 2).im)]

set_option maxHeartbeats 650000 in
/-- The three linear moments are controlled in Euclidean norm, with
the defects summed before Cauchy--Schwarz. -/
theorem pooled_corner_linear
    (A : Fin 3 → H →L[ℂ] H) (hA : ∀ i, ‖A i‖ ≤ 1) (x y : H)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hc : ∀ i j, A i (A j x) = A j (A i x)) :
    let X := fun i => A i x
    let Y := fun i => (ContinuousLinearMap.adjoint (A i)) y
    Real.sqrt (∑ i, ‖⟪X i,y⟫_ℂ‖^2) ≤ (2/3)*
      (4*Real.sqrt (∑ i, ‖X i-Y i‖^2)+
       8*Real.sqrt (6-(∑ i, ‖X i‖^2)-(∑ i, ‖Y i‖^2))+
       2*Real.sqrt 3*‖∑ i, X i‖) := by
  let X := fun i => A i x
  let Y := fun i => (ContinuousLinearMap.adjoint (A i)) y
  let Δ := 6-(∑ i, ‖X i‖^2)-(∑ i, ‖Y i‖^2)
  let v := ‖∑ i,X i‖
  let b := fun i => ⟪X i,y⟫_ℂ
  let d := fun i => ‖A i (X i)-y‖
  let u := fun i => ‖x-(ContinuousLinearMap.adjoint (A i)) (X i)‖
  let z := ((1/2 : ℝ) : ℂ) • y
  let e := ![A 0 (X 1)+z,A 0 (X 2)+z,A 1 (X 2)+z]
  have hc' (i j : Fin 3) : A i (X j) = A j (X i) := hc i j
  have hA' (i : Fin 3) (w : H) : ‖A i w‖ ≤ ‖w‖ :=
    ((A i).le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) (hA i))
  have hX (i : Fin 3) : ‖X i‖ ≤ 1 := (hA' i x).trans_eq hx
  have hY (i : Fin 3) : ‖Y i‖ ≤ 1 := by
    exact ((ContinuousLinearMap.adjoint (A i)).le_opNorm y).trans (by simpa [hy] using hA i)
  have hf (i : Fin 3) : (u i)^2 ≤ 1-‖X i‖^2 := by
    simpa [u,X,hx] using contraction_forward_defect (A i) (hA i) x
  have hu : l₂ u ≤ Real.sqrt Δ := by
    apply Real.sqrt_le_sqrt
    have h₁ := sum_le_sum (s := univ) (fun i _ => hf i)
    have h₂ : ∑ i, ‖Y i‖^2 ≤ 3 := by
      calc
        _ ≤ ∑ _ : Fin 3, (1 : ℝ) := sum_le_sum fun i _ => by
          simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 (hY i)
        _ = 3 := by simp
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h₁
    norm_num at h₁
    dsimp [Δ]
    linarith only [h₁,h₂]
  have hd := pooled_corner_diagonal_error A hA x y hx hy
  change l₂ d ≤ l₂ (fun i => ‖X i-Y i‖)+Real.sqrt Δ at hd
  have hp (i : Fin 3) : ‖A i (∑ j, X j) - (A i (X i)-y)‖ ≤ v+d i :=
    (norm_sub_le _ _).trans (add_le_add_right (hA' i _) _)
  have hp₀ : e 0+e 1 = A 0 (∑ j,X j) - (A 0 (X 0)-y) := by
    simp [e,z,Fin.sum_univ_three,map_add]; module
  have hp₁ : e 0+e 2 = A 1 (∑ j,X j) - (A 1 (X 1)-y) := by
    simp [e,z,Fin.sum_univ_three,map_add,hc' 0 1]; module
  have hp₂ : e 1+e 2 = A 2 (∑ j,X j) - (A 2 (X 2)-y) := by
    simp [e,z,Fin.sum_univ_three,map_add,hc' 0 2,hc' 1 2]; module
  have he : l₂ (fun i => ‖e i‖) ≤ Real.sqrt 3*v+l₂ d := by
    calc
      _ ≤ l₂ ![‖e 0+e 1‖,‖e 0+e 2‖,‖e 1+e 2‖] := pair_vectors e
      _ ≤ l₂ (fun i => v+d i) := l₂_mono (by intro i; fin_cases i <;> simp) (by
        intro i
        fin_cases i
        · simpa only [Matrix.cons_val_zero, hp₀] using hp 0
        · simpa only [Matrix.cons_val_one, hp₁] using hp 1
        · simpa only [Matrix.cons_val_two, hp₂] using hp 2)
      _ ≤ _ := by simpa only [l₂_const v (norm_nonneg _)] using l₂_add (fun _ => v) d
  have hComp (i j : Fin 3) :
      ‖⟪x, X j⟫_ℂ - ⟪X i, A i (X j)⟫_ℂ‖ ≤ u i := by
    rw [← (A i).adjoint_inner_left,← inner_sub_left]
    exact (norm_inner_le_norm _ _ (𝕜 := ℂ)).trans (mul_le_of_le_one_right (norm_nonneg _) (hX j))
  have hDiag (j : Fin 3) : ‖⟪x,X j⟫_ℂ-b j‖ ≤ u j+d j := by
    have h := (norm_inner_le_norm (X j) (A j (X j)-y) (𝕜 := ℂ)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hX j))
    rw [inner_sub_right] at h
    change ‖⟪X j,A j (X j)⟫_ℂ-b j‖ ≤ d j at h
    have hh := (norm_add_le (⟪x,X j⟫_ℂ-⟪X j,A j (X j)⟫_ℂ)
      (⟪X j,A j (X j)⟫_ℂ-b j)).trans (add_le_add (hComp j j) h)
    rwa [sub_add_sub_cancel] at hh
  have hOff (i j : Fin 3) :
      ‖b j+b i/2‖ ≤ (u j+d j)+(u i+‖A i (X j)+z‖) := by
    have hz : ⟪X i,z⟫_ℂ = b i/2 := by
      simp only [z,b,inner_smul_right]
      push_cast
      ring
    have h := (norm_inner_le_norm (X i) (A i (X j)+z) (𝕜 := ℂ)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hX i))
    rw [inner_add_right,hz] at h
    have hh := (norm_add_le (⟪x,X j⟫_ℂ-⟪X i,A i (X j)⟫_ℂ)
      (⟪X i,A i (X j)⟫_ℂ+b i/2)).trans (add_le_add (hComp i j) h)
    rw [show (⟪x,X j⟫_ℂ-⟪X i,A i (X j)⟫_ℂ)+(⟪X i,A i (X j)⟫_ℂ+b i/2) =
      ⟪x,X j⟫_ℂ+b i/2 by ring] at hh
    have hh' := (norm_sub_le (⟪x,X j⟫_ℂ+b i/2) (⟪x,X j⟫_ℂ-b j)).trans (add_le_add hh (hDiag j))
    rw [show (⟪x,X j⟫_ℂ+b i/2)-(⟪x,X j⟫_ℂ-b j)=b j+b i/2 by ring] at hh'
    exact hh'.trans_eq (add_comm _ _)
  let c := ![‖e 0‖+‖e 1‖,‖e 0‖+‖e 2‖,‖e 1‖+‖e 2‖]
  have hg (j : Fin 3) : ‖((3:ℂ)/2)*b j+(∑ i,b i)/2‖ ≤ 2*d j+2*u j+(u (j+1)+u (j+2))+c j := by
    have heq : ((3:ℂ)/2)*b j+(∑ i,b i)/2 =
        (b j+b (j+1)/2)+(b j+b (j+2)/2) := by
      fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
    rw [heq]
    have hh := (norm_add_le _ _).trans
      (add_le_add (hOff (j+1) j) (hOff (j+2) j))
    have h₀ : A (j+1) (X j)+z = e (if j = 0 then 0 else if j = 1 then 2 else 1) := by
      fin_cases j <;> simp [e,hc' 1 0,hc' 2 1]
    have h₁ : A (j+2) (X j)+z = e (if j = 0 then 1 else if j = 1 then 0 else 2) := by
      fin_cases j <;> simp [e,hc' 2 0]
    rw [h₀,h₁] at hh
    have hcEq : c j = ‖e (if j = 0 then 0 else if j = 1 then 2 else 1)‖+
        ‖e (if j = 0 then 1 else if j = 1 then 0 else 2)‖ := by
      fin_cases j
      · rfl
      · change ‖e 0‖+‖e 2‖=‖e 2‖+‖e 0‖
        exact add_comm _ _
      · rfl
    rw [← heq] at hh ⊢
    rw [hcEq]
    linarith only [hh]
  let o := fun j : Fin 3 => u (j+1)+u (j+2)
  have ho : l₂ o ≤ 2*l₂ u := by
    have heq : l₂ o = l₂ ![u 0+u 1,u 0+u 2,u 1+u 2] := by
      simp only [l₂,Fin.sum_univ_three]
      congr 1
      change (u 1+u 2)^2+(u 2+u 0)^2+(u 0+u 1)^2 =
        (u 0+u 1)^2+(u 0+u 2)^2+(u 1+u 2)^2
      ring
    rw [heq]
    exact l₂_pairs u
  have hbudget : (3/2)*l₂ (fun i => ‖b i‖) ≤ 2*l₂ d+4*l₂ u+2*l₂ (fun i => ‖e i‖) := by
    have h₀ := l₂_mono (fun i => norm_nonneg (((3:ℂ)/2)*b i+(∑ j,b j)/2)) hg
    have h₁ := l₂_add (fun j => 2*d j+2*u j+o j) c
    have h₂ := l₂_add (fun j => 2*d j+2*u j) o
    have h₃ := l₂_add (fun j => 2*d j) (fun j => 2*u j)
    change l₂ (fun j => 2*d j+2*u j+o j+c j) ≤ l₂ (fun j => 2*d j+2*u j+o j)+l₂ c at h₁
    change l₂ (fun j => 2*d j+2*u j+o j) ≤ l₂ (fun j => 2*d j+2*u j)+l₂ o at h₂
    change l₂ (fun j => 2*d j+2*u j) ≤ _ at h₃
    rw [l₂_mul 2 _ (by norm_num), l₂_mul 2 _ (by norm_num)] at h₃
    have h₄ := l₂_pairs (fun i => ‖e i‖)
    change l₂ c ≤ _ at h₄
    linarith only [l₂_recover b,h₀,h₁,h₂,h₃,ho,h₄]
  change l₂ (fun i => ‖b i‖) ≤ (2/3)*(4*l₂ (fun i => ‖X i-Y i‖)+8*Real.sqrt Δ+2*Real.sqrt 3*v)
  linarith only [hbudget,he,hd,hu]

end Tridisk.ContactGeometry

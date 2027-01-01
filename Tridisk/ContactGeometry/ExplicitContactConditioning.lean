import Tridisk.ContactGeometry.ExplicitKernelEnergy

/-! Sharp conditioning for six conjugate-paired contact tests. -/

namespace Tridisk.ContactGeometry

open Finset

noncomputable def pairedMean (x y : Fin 3 → ℝ) (j : Fin 3) : ℝ := (x j+y j)/2

noncomputable def pairedDifference (x y : Fin 3 → ℝ) (j : Fin 3) : ℝ := (x j-y j)/2

theorem paired_contact_simplex {x y : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i, x i ≤ δ) (hy : ∀ i, y i ≤ δ)
    (hsum : (∑ i, x i)+(∑ i, y i) = 0) :
    let p := pairedMean x y
    let d := pairedDifference x y
    (∑ i, p i) = 0 ∧ (∑ i, (p i)^2) ≤ 6*δ^2 ∧
      3*(squareMean d)^2 ≤ 3*δ^2 ∧
      (∑ i, (d i-squareMean d)^2) ≤ 6*δ^2 := by
  dsimp only
  let p := pairedMean x y
  let d := pairedDifference x y
  have hp : ∀ i, 0 ≤ δ-p i := fun i => by dsimp [p,pairedMean]; linarith [hx i,hy i]
  have hn : (∑ i, p i) = 0 := by
    simp [Fin.sum_univ_three,p,pairedMean] at hsum ⊢
    linarith only [hsum]
  have hd : ∀ i, |d i| ≤ δ-p i := fun i => by
    rw [abs_le]
    dsimp [d,p,pairedMean,pairedDifference]
    constructor <;> linarith [hx i,hy i]
  have ha : |d 0|+|d 1|+|d 2| ≤ 3*δ := by
    simp only [Fin.sum_univ_three] at hn
    linarith only [hd 0,hd 1,hd 2,hn]
  have hb : (|d 0|+|d 1|+|d 2|)^2 ≤ (3*δ)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 ha
  have hc : |d 0+d 1+d 2| ≤ |d 0|+|d 1|+|d 2| :=
    (abs_add_le (d 0+d 1) (d 2)).trans (add_le_add_right (abs_add_le _ _) _)
  have hcs : (d 0+d 1+d 2)^2 ≤ (3*δ)^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hc.trans ha)
    simpa only [sq_abs] using hh
  have hab (i j : Fin 3) : 0 ≤ 2*(|d i| * |d j|)+d i*d j := by
    rw [← abs_mul]
    linarith only [neg_abs_le (d i*d j),abs_nonneg (d i*d j)]
  have hcent : (∑ i, (d i-squareMean d)^2) ≤ 6*δ^2 := by
    simp only [Fin.sum_univ_three,squareMean]
    have hh : d 0 ^ 2 = |d 0| ^ 2 := (sq_abs _).symm
    have hh' : d 1 ^ 2 = |d 1| ^ 2 := (sq_abs _).symm
    have hh'' : d 2 ^ 2 = |d 2| ^ 2 := (sq_abs _).symm
    nlinarith only [hb,hab 0 1,hab 0 2,hab 1 2,hh,hh',hh'']
  refine ⟨hn,?_,?_,hcent⟩
  · change (∑ i, (p i)^2) ≤ _
    simp only [Fin.sum_univ_three] at hn ⊢
    have h₁ := mul_nonneg (hp 0) (hp 1)
    have h₂ := mul_nonneg (hp 0) (hp 2)
    have h₃ := mul_nonneg (hp 1) (hp 2)
    have he := congrArg (fun t : ℝ => t^2) hn
    have he' := congrArg (fun t : ℝ => δ*t) hn
    change (p 0+p 1+p 2)^2 = (0 : ℝ)^2 at he
    change δ*(p 0+p 1+p 2) = δ*0 at he'
    nlinarith only [h₁,h₂,h₃,he,he']
  · unfold squareMean
    nlinarith only [hcs]

/-- Norm bounds for the inverse correction supported in real squares and
imaginary half-mixed coefficients. The hypotheses are the three multipliers
of the actual contact test, certified by the geometric contact calculation. -/
theorem paired_contact_conditioning {x y : Fin 3 → ℝ} {δ κ ζ₀ ζ₁ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i, x i ≤ δ) (hy : ∀ i, y i ≤ δ) (hsum : (∑ i, x i)+(∑ i, y i) = 0)
    (hκ : (4/25 : ℝ) ≤ κ) (hζ₀ : (69/100 : ℝ) ≤ ζ₀) (hζ₁ : (8/5 : ℝ) ≤ ζ₁) :
    let p := pairedMean x y
    let d := pairedDifference x y
    let E (j : Fin 3) := p j/κ
    let I (j : Fin 3) := -(squareMean d)/ζ₀-(d j-squareMean d)/ζ₁
    (∑ i, E i) = 0 ∧
      Real.sqrt (∑ i, (E i)^2) ≤ 16*δ ∧
      Real.sqrt (4*(∑ i, (I i)^2)) ≤ 6*δ ∧
      Real.sqrt ((∑ i, (E i)^2)+4*(∑ i, (I i)^2)) ≤ (33/2)*δ := by
  dsimp only
  let p := pairedMean x y
  let d := pairedDifference x y
  obtain ⟨hS,hP,hMean,hCenter⟩ := paired_contact_simplex hδ hx hy hsum
  change ∑ i, p i = 0 at hS
  change (∑ i, (p i)^2) ≤ 6*δ^2 at hP
  change 3*(squareMean d)^2 ≤ 3*δ^2 at hMean
  change (∑ i, (d i-squareMean d)^2) ≤ 6*δ^2 at hCenter
  have hb (a b ζ : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hζ : b ≤ ζ) :
      a/ζ^2 ≤ a/b^2 := by
    apply div_le_div_of_nonneg_left ha (sq_pos_of_pos hb)
    exact (sq_le_sq₀ hb.le (hb.le.trans hζ)).2 hζ
  have hE : (∑ i, (p i/κ)^2) ≤ (6/(4/25)^2)*δ^2 := by
    simp_rw [div_pow, ← sum_div]
    calc
      _ ≤ (6*δ^2)/κ^2 := div_le_div_of_nonneg_right hP (sq_nonneg _)
      _ ≤ (6*δ^2)/(4/25)^2 := hb _ _ _ (by positivity) (by norm_num) hκ
      _ = _ := by ring
  have heq :
      (∑ i : Fin 3, (-(squareMean d)/ζ₀-(d i-squareMean d)/ζ₁)^2) =
      3*(squareMean d)^2/ζ₀^2+(∑ i : Fin 3, (d i-squareMean d)^2)/ζ₁^2 := by
    simp only [Fin.sum_univ_three,squareMean]
    ring
  have hi₀ : 3*(squareMean d)^2/ζ₀^2 ≤ (3/(69/100)^2)*δ^2 := by
    calc
      _ ≤ (3*δ^2)/ζ₀^2 := div_le_div_of_nonneg_right hMean (sq_nonneg _)
      _ ≤ (3*δ^2)/(69/100)^2 := hb _ _ _ (by positivity) (by norm_num) hζ₀
      _ = _ := by ring
  have hi₁ : (∑ i, (d i-squareMean d)^2)/ζ₁^2 ≤ (6/(8/5)^2)*δ^2 := by
    calc
      _ ≤ (6*δ^2)/ζ₁^2 := div_le_div_of_nonneg_right hCenter (sq_nonneg _)
      _ ≤ (6*δ^2)/(8/5)^2 := hb _ _ _ (by positivity) (by norm_num) hζ₁
      _ = _ := by ring
  refine ⟨by change (∑ i, p i/κ) = 0; rw [← sum_div,hS,zero_div],?_,?_,?_⟩
  all_goals
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
  · change (∑ i, (p i/κ)^2) ≤ _
    nlinarith only [hE,sq_nonneg δ]
  · change 4*(∑ i : Fin 3, (-(squareMean d)/ζ₀-(d i-squareMean d)/ζ₁)^2) ≤ _
    rw [heq]
    nlinarith only [hi₀,hi₁,sq_nonneg δ]
  · change (∑ i, (p i/κ)^2)+4*(∑ i : Fin 3, (-(squareMean d)/ζ₀-(d i-squareMean d)/ζ₁)^2) ≤ _
    rw [heq]
    nlinarith only [hE,hi₀,hi₁,sq_nonneg δ]

/-- The unscaled contact identities, with `star Q` rather than the
phase alone. These separate the even real square and odd mixed responses. -/
theorem explicit_conditioning_contacts (b : ℝ)
    (hb : b^2 = (7*Real.sqrt 13-23)/8) (hb₀ : 0 ≤ b) :
    let w := exceptionalPoint (Real.sqrt 13) b
    let Q := equilateralContactValue (Real.sqrt 13) w
    let S := equilateralSize
    (4/25 : ℝ) ≤ (star Q * (w^2-1)).re / S ∧
      (69/100 : ℝ) ≤ (star Q * (2*(1+2*w))).im / S ∧
      (8/5 : ℝ) ≤ (star Q * (2*(1-w))).im / S := by
  dsimp only
  let r := Real.sqrt 13
  let w := exceptionalPoint r b
  let Q := equilateralContactValue r w
  have hr : r^2 = 13 := Real.sq_sqrt (by norm_num)
  have hb' : b^2 = (7*r-23)/8 := hb
  have hlow : (36055 : ℝ)/10000 ≤ r := sqrtThirteen_bounds.1.le
  have hhigh : r ≤ (36056 : ℝ)/10000 := sqrtThirteen_bounds.2.le
  have hS : equilateralSize ≤ 4307/1000 := by
    unfold equilateralSize
    apply (div_le_iff₀ gamma_pos).2
    unfold alpha
    linarith only [hhigh,gamma_bounds.1]
  have hb₁ : (66/125 : ℝ) ≤ b := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 66/125) hb₀).1
    nlinarith only [hb',hlow]
  have hκ : (star Q * (w^2-1)).re = (25*r-86)/6 :=
    (equilateral_circle_identities hr hb').2.1
  have h₀ : (star Q * (2*(1+2*w))).im = (5*r-1)*b/3 := by
    dsimp [Q,w]
    rw [contact_value_components hr hb']
    simp [exceptionalPoint,Complex.mul_re,Complex.mul_im]
    linear_combination (b/2)*hr
  have h₁ : (star Q * (2*(1-w))).im = (2*r+32)*b/3 := by
    dsimp [Q,w]
    rw [contact_value_components hr hb']
    simp [exceptionalPoint,Complex.mul_re,Complex.mul_im]
    linear_combination (-b/4)*hr
  change (4/25 : ℝ) ≤ (star Q * (w^2-1)).re / equilateralSize ∧
      (69/100 : ℝ) ≤ (star Q * (2*(1+2*w))).im / equilateralSize ∧
      (8/5 : ℝ) ≤ (star Q * (2*(1-w))).im / equilateralSize
  rw [hκ,h₀,h₁]
  refine ⟨(le_div_iff₀ equilateralSize_pos).2 ?_,
    (le_div_iff₀ equilateralSize_pos).2 ?_,(le_div_iff₀ equilateralSize_pos).2 ?_⟩
  · linarith only [hS,hlow]
  · have h := mul_le_mul (show (5*(36055/10000)-1 : ℝ) ≤ 5*r-1 by linarith)
      hb₁ (by norm_num) (show 0 ≤ 5*r-1 by linarith)
    linarith only [hS,h]
  · have h := mul_le_mul (show (2*(36055/10000)+32 : ℝ) ≤ 2*r+32 by linarith)
      hb₁ (by norm_num) (show 0 ≤ 2*r+32 by linarith)
    linarith only [hS,h]

/-- Algebraic realization of the paired inverse in the manuscript:
`p` is the even test, `d` the odd test, and `B` the opposite half-mixed
coefficient. A zero sum of the even tests forces equality of the square and
half-mixed means. -/
theorem paired_contact_inverse (A B J p d : Fin 3 → ℝ) (κ ξ μ ζ₀ ζ₁ : ℝ)
    (hκ : κ ≠ 0) (hμ : μ ≠ 0) (hζ₀ : ζ₀ ≠ 0) (hζ₁ : ζ₁ ≠ 0)
    (hP : ∑ i, p i = 0)
    (hp : ∀ i, p i = μ*(squareMean A-squareMean B)+
      κ*(A i-squareMean A)+ξ*(B i-squareMean B))
    (hd : ∀ i, d i = -ζ₀*squareMean J-ζ₁*(J i-squareMean J)) :
    let E (i : Fin 3) := p i/κ
    let I (i : Fin 3) := -(squareMean d)/ζ₀-(d i-squareMean d)/ζ₁
    let K (i : Fin 3) := A i-E i
    squareMean K = squareMean B ∧
      (∀ i, ξ*(B i-squareMean B) = -κ*(K i-squareMean K)) ∧ I = J := by
  dsimp only
  have hs : p 0+p 1+p 2 = 0 := by simpa only [Fin.sum_univ_three] using hP
  have hz : μ*(squareMean A-squareMean B) = 0 := by
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    unfold squareMean at *
    linarith only [h0,h1,h2,hs]
  have hm : squareMean A = squareMean B :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hμ)
  have hK : squareMean (fun i => A i-p i/κ) = squareMean B := by
    rw [← hm]
    unfold squareMean
    field_simp [hκ]
    linarith only [hs]
  refine ⟨hK,fun i => ?_,?_⟩
  · rw [hK]
    have h := hp i
    rw [hm,sub_self,mul_zero,zero_add] at h
    field_simp [hκ]
    linear_combination -κ*h
  · have hMean : squareMean d = -ζ₀*squareMean J := by
      have h0 := hd 0
      have h1 := hd 1
      have h2 := hd 2
      unfold squareMean at *
      linarith only [h0,h1,h2]
    funext i
    have h := hd i
    rw [hMean]
    field_simp [hζ₀,hζ₁]
    linear_combination -h

end Tridisk.ContactGeometry

import Tridisk.MixedDegree.PinnedLargeSquare

/-! Transfer a uniform scalar chart envelope to the unrestricted
operator bound for all degree-at-most-two polynomials on the tridisk. -/

namespace Tridisk.MixedDegree

open scoped ENNReal Matrix
open MvPolynomial

noncomputable section

/-- The normalized scalar chart statement sufficient for the uniform operator estimate.
The chart uses homogeneous bidisk coefficients, so its two undistinguished
variables and the homogenizing coordinate range independently over the torus. -/
def PinnedSliceChartBound : Prop :=
  ∀ (d : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    (b : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (a : ℂ),
    (∃ t : ℝ, t < 1 ∧ ∀ (z : Torus 3) (u : ℂ), ‖u‖ = 1 →
      ‖d z.val z.val + b z.val * u + a * u ^ 2‖ ≤ t) →
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ‖a‖ ≤ C ∧ A + C ≤ 61899 / 50000 ∧
      ∀ (z : Torus 3) (u : ℂ),
        ‖d z.val z.val + b z.val * u + a * u ^ 2‖ ≤ A + C * ‖u‖ ^ 2

private def chartBilinear (t x y xx xy yy : ℂ) :
    (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun z w => t*z 0*w 0 + x*z 0*w 1 + y*z 0*w 2 +
      xx*z 1*w 1 + xy*z 1*w 2 + yy*z 2*w 2)
    (by intros; simp [Pi.add_apply]; ring)
    (by intros; simp [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp [Pi.add_apply]; ring)
    (by intros; simp [Pi.smul_apply, smul_eq_mul]; ring)

private def chartLinear (t x y : ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun z := t*z 0 + x*z 1 + y*z 2
  map_add' := by intros; simp [Pi.add_apply]; ring
  map_smul' := by intros; simp [Pi.smul_apply, smul_eq_mul]; ring

private theorem pinned_chart_representation (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    ∃ (d b : Polynomial 2) (a : ℂ)
      (D : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (B : (Fin 3 → ℂ) →ₗ[ℂ] ℂ),
      p = pinnedSlicePolynomial d b a ∧
      (∀ x y : ℂ, D ![1,x,y] ![1,x,y] = eval ![x,y] d) ∧
      (∀ x y : ℂ, B ![1,x,y] = eval ![x,y] b) := by
  let m : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let c := p.coeff m
  let q := p - monomial m c
  have hMon' : monomial m c = C c * X 0 * X (1 : Fin 3) := by
    rw [C_mul_X_eq_monomial, monomial_add_single, pow_one]
  have hMon : (monomial m c).totalDegree ≤ 2 := by
    rw [hMon']
    have hCX := totalDegree_mul (C c) (X (0 : Fin 3))
    have h := totalDegree_mul (C c * X 0) (X (1 : Fin 3))
    simp only [totalDegree_C, totalDegree_X, zero_add] at hCX h
    omega
  have hq : q.totalDegree ≤ 2 := (totalDegree_sub _ _).trans (max_le hp hMon)
  have hq0 : q.coeff m = 0 := by simp [q,c]
  have hChart := missingMixed_polynomial_X_chart q hq hq0
  dsimp only at hChart
  let dt := q.coeff 0
  let dx := q.coeff (Finsupp.single 0 1)
  let dy := q.coeff (Finsupp.single 1 1)
  let dxx := q.coeff (Finsupp.single 0 2)
  let dyy := q.coeff (Finsupp.single 1 2)
  let bt := q.coeff (Finsupp.single 2 1)
  let bx := q.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)
  let byy := q.coeff (Finsupp.single 1 1 + Finsupp.single 2 1)
  let a := q.coeff (Finsupp.single 2 2)
  let d : Polynomial 2 := C dt + C dx*X 0 + C dy*X 1 + C dxx*X 0^2 +
    C dyy*X 1^2 + C c*X 0*X 1
  let b : Polynomial 2 := C bt + C bx*X 0 + C byy*X 1
  refine ⟨d,b,a,chartBilinear dt dx dy dxx c dyy,chartLinear bt bx byy,?_,?_,?_⟩
  · conv_lhs => rw [show p = q + monomial m c by dsimp [q]; ring, hChart, hMon']
    simp [pinnedSlicePolynomial,d,b,dt,dx,dy,dxx,dyy,bt,bx,byy,a,Fin.castSucc]
    ring
  · intro x y
    simp [chartBilinear,LinearMap.mk₂_apply,d]
    ring
  · intro x y
    simp [chartLinear,b]

private theorem eval_pinned_chart (d b : Polynomial 2) (a x y u : ℂ) :
    eval ![x,y,u] (pinnedSlicePolynomial d b a) =
      eval ![x,y] d + eval ![x,y] b*u + a*u^2 := by
  have ht : (![x,y,u] : Fin 3 → ℂ) ∘ Fin.castSucc = ![x,y] := by
    funext i
    fin_cases i <;> rfl
  simp [pinnedSlicePolynomial,eval_rename,ht]

private theorem homogeneous_chart_eval (p : Polynomial 3) (d b : Polynomial 2) (a : ℂ)
    (D : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (B : (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    (hp : p = pinnedSlicePolynomial d b a)
    (hD : ∀ x y : ℂ, D ![1,x,y] ![1,x,y] = eval ![x,y] d)
    (hB : ∀ x y : ℂ, B ![1,x,y] = eval ![x,y] b)
    (z : Fin 3 → ℂ) (u : ℂ) (hz : z 0 ≠ 0) :
    D z z + B z*u + a*u^2 =
      z 0 ^ 2 * eval ![z 1/z 0,z 2/z 0,u/z 0] p := by
  let x := z 1/z 0
  let y := z 2/z 0
  let v : Fin 3 → ℂ := ![1,x,y]
  have hv : z = z 0 • v := by
    funext i
    fin_cases i
    · change z 0 = z 0 * 1
      ring
    · change z 1 = z 0 * (z 1/z 0)
      field_simp
    · change z 2 = z 0 * (z 2/z 0)
      field_simp
  have hd : D z z = z 0 ^ 2 * D v v := by
    calc
      D z z = D (z 0 • v) (z 0 • v) := congrArg₂ (fun r s => D r s) hv hv
      _ = _ := by simp [LinearMap.smul_apply, smul_eq_mul]; ring
  have hb : B z = z 0 * B v := by
    calc
      B z = B (z 0 • v) := congrArg B hv
      _ = _ := by simp [smul_eq_mul]
  rw [hp, eval_pinned_chart, hd, hb]
  change z 0 ^ 2 * D v v + z 0 * B v*u + a*u^2 =
    z 0 ^ 2 * (eval ![x,y] d + eval ![x,y] b*(u/z 0) + a*(u/z 0)^2)
  rw [← hD x y, ← hB x y]
  field_simp
  ring

private theorem pinned_chart_envelope_at_budget (hchart : PinnedSliceChartBound) (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (S : ℝ) (hS : 0 < S) (hBudget : (polydiskNorm p).toReal < S) :
    ∃ (d b : Polynomial 2) (a : ℂ) (A C : ℝ),
      p = pinnedSlicePolynomial d b a ∧ 0 ≤ A ∧ 0 ≤ C ∧ ‖a‖ ≤ C ∧
      A+C ≤ (61899/50000)*S ∧
      ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ∀ u : ℂ,
        ‖eval ![x,y] d + eval ![x,y] b*u + a*u^2‖ ≤ A+C*‖u‖^2 := by
  obtain ⟨d,b,a,D,B,hpform,hD,hB⟩ := pinned_chart_representation p hp
  let c : ℂ := (S : ℂ)⁻¹
  have hscale (w : ℂ) : ‖c*w‖ = ‖w‖ / S := by
    simp [c, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS,
      div_eq_mul_inv, mul_comm]
  have hscaled (z : Fin 3 → ℂ) (u : ℂ) :
      ‖(c • D) z z + (c • B) z*u + (c*a)*u^2‖ =
        ‖D z z + B z*u + a*u^2‖ / S := by
    rw [← hscale]
    congr 1
    simp only [LinearMap.smul_apply, smul_eq_mul]
    ring
  have hfin : polydiskNorm p ≠ ⊤ := by
    rw [polydiskNorm_eq_torusNorm]
    exact (torusNorm_lt_top p).ne
  have hnormalized : ∃ t : ℝ, t < 1 ∧ ∀ (z : Torus 3) (u : ℂ), ‖u‖ = 1 →
      ‖(c • D) z.val z.val + (c • B) z.val*u + (c*a)*u^2‖ ≤ t := by
    refine ⟨(polydiskNorm p).toReal / S, ?_, ?_⟩
    · exact (div_lt_iff₀ hS).mpr (by simpa using hBudget)
    · intro z u hu
      have hzNorm (i : Fin 3) : ‖z.val i‖ = 1 := z.property i
      have hz : z.val 0 ≠ 0 := by
        intro h
        have hz0 := hzNorm 0
        simp [h] at hz0
      let w : Torus 3 :=
        ⟨![z.val 1/z.val 0,z.val 2/z.val 0,u/z.val 0],
          by intro i; fin_cases i <;> simp [norm_div, hzNorm, hu]⟩
      have hw : ENNReal.ofReal ‖eval w.val p‖ ≤ polydiskNorm p := by
        rw [polydiskNorm_eq_torusNorm]
        exact le_iSup (fun t : Torus 3 => ENNReal.ofReal ‖eval t.val p‖) w
      rw [hscaled, homogeneous_chart_eval p d b a D B hpform hD hB z.val u hz]
      change ‖z.val 0 ^ 2 * eval w.val p‖ / S ≤ (polydiskNorm p).toReal / S
      simp only [norm_mul, norm_pow, hzNorm, one_pow, one_mul]
      exact div_le_div_of_nonneg_right ((ENNReal.ofReal_le_iff_le_toReal hfin).mp hw) hS.le
  obtain ⟨A,C,hA,hC,ha,hsum,henv⟩ := hchart (c • D) (c • B) (c*a) hnormalized
  have hA' : 0 ≤ S*A := mul_nonneg hS.le hA
  have hC' : 0 ≤ S*C := mul_nonneg hS.le hC
  have ha' : ‖a‖ ≤ S*C := by
    rw [hscale] at ha
    simpa [mul_comm] using (div_le_iff₀ hS).mp ha
  refine ⟨d,b,a,S*A,S*C,hpform,hA',hC',ha',?_,?_⟩
  · calc
      _ = (A+C)*S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum hS.le
  · intro x y hx hy u
    let z : Torus 3 := ⟨![1,x,y], by intro i; fin_cases i <;> simp [hx,hy]⟩
    have h := henv z u
    rw [hscaled] at h
    change ‖D ![1,x,y] ![1,x,y] + B ![1,x,y]*u + a*u^2‖ / S ≤ _ at h
    rw [hD, hB] at h
    refine ((div_le_iff₀ hS).mp h).trans_eq ?_
    ring

private theorem chart_operator_at_budget (hchart : PinnedSliceChartBound) (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (S : ℝ) (hS : 0 < S) (hBudget : (polydiskNorm p).toReal < S) :
    schurAglerNorm p ≤ ENNReal.ofReal ((61899/50000)*S) := by
  obtain ⟨d,b,a,A,C,hform,hA,hC,ha,hAC,hdom⟩ :=
    pinned_chart_envelope_at_budget hchart p hp S hS hBudget
  rw [hform]
  exact (schurAglerNorm_pinnedSlice_le d b a A C hA hC ha hdom).trans (ENNReal.ofReal_le_ofReal hAC)

/-- A common relaxed majorant at every positive tolerance gives an exact-budget
majorant. Minimization on a fixed compact rectangle avoids requiring a
strictly positive real normalization at the exact budget. -/
private theorem exactEnvelope_of_relaxed {ι κ : Type} (F : ι → κ → ℝ) (g : κ → ℝ)
    (R : ℝ)
    (h : ∀ e : ℝ, 0 < e → ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ A+C ≤ R+e ∧
      ∀ z w, F z w ≤ A+C*g w) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ A+C ≤ R ∧ ∀ z w, F z w ≤ A+C*g w := by
  let box : Set (ℝ × ℝ) := Set.Icc (0, 0) (R+1, R+1)
  let feasible : Set (ℝ × ℝ) := box ∩ ⋂ z : ι, ⋂ w : κ, {x | F z w ≤ x.1+x.2*g w}
  have hbox : IsCompact box := isCompact_Icc
  have hc : IsCompact feasible := hbox.inter_right (isClosed_iInter fun z =>
    isClosed_iInter fun w => isClosed_le continuous_const
      (continuous_fst.add (continuous_snd.mul continuous_const)))
  have hmem (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hs : A+C ≤ R+1)
      (hdom : ∀ z w, F z w ≤ A+C*g w) : (A,C) ∈ feasible := by
    change (A,C) ∈ box ∧ (A,C) ∈ ⋂ z : ι, ⋂ w : κ, {x | F z w ≤ x.1+x.2*g w}
    refine ⟨⟨⟨hA,hC⟩,⟨?_,?_⟩⟩, by simpa using hdom⟩
    · change A ≤ R+1
      linarith
    · change C ≤ R+1
      linarith
  have hn : feasible.Nonempty := by
    obtain ⟨A,C,hA,hC,hs,hh⟩ := h 1 zero_lt_one
    exact ⟨(A,C),hmem A C hA hC hs hh⟩
  obtain ⟨⟨A,C⟩,hx,hmin⟩ := hc.exists_isMinOn hn
    (continuous_fst.add continuous_snd : Continuous fun x : ℝ × ℝ => x.1+x.2).continuousOn
  have hx' : (A,C) ∈ box ∧ ∀ z w, F z w ≤ A+C*g w := by simpa [feasible] using hx
  refine ⟨A,C,hx'.1.1.1,hx'.1.1.2,le_of_forall_pos_le_add fun e he => ?_,hx'.2⟩
  obtain ⟨a,c,ha,hc,hs,hh⟩ := h (min e 1) (lt_min he zero_lt_one)
  have hm := hmin (hmem a c ha hc (hs.trans (add_le_add_left (min_le_right _ _) _)) hh)
  exact hm.trans (hs.trans (add_le_add_left (min_le_left _ _) _))

private theorem pinnedSlice_last_torus_envelope (hchart : PinnedSliceChartBound)
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ A+C ≤ (61899/50000)*(polydiskNorm p).toReal ∧
      ∀ (z : Torus 3) (w : ℂ),
        ‖eval (Function.update z.val (2 : Fin 3) w) p‖ ≤ A+C*‖w‖^2 := by
  let K : ℝ := 61899/50000
  let S : ℝ := (polydiskNorm p).toReal
  have hK : 0 < K := by norm_num [K]
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  apply exactEnvelope_of_relaxed
    (fun (z : Torus 3) (w : ℂ) => ‖eval (Function.update z.val (2 : Fin 3) w) p‖)
    (fun w => ‖w‖^2) (K*S)
  intro e he
  let S' := S + e/K
  have hSS' : S < S' := lt_add_of_pos_right _ (div_pos he hK)
  have hS' : 0 < S' := hS.trans_lt hSS'
  obtain ⟨d,b,a,A,C,hform,hA,hC,_,hAC,hdom⟩ :=
    pinned_chart_envelope_at_budget hchart p hp S' hS' hSS'
  have hKS' : K*S' = K*S+e := by
    dsimp only [S']
    rw [mul_add, mul_div_cancel₀ _ hK.ne']
  refine ⟨A,C,hA,hC,hAC.trans_eq hKS',fun z w => ?_⟩
  have hv : Function.update z.val (2 : Fin 3) w = ![z.val 0,z.val 1,w] := by
    funext j
    fin_cases j <;> simp
  rw [hform,hv,eval_pinned_chart]
  exact hdom _ _ (z.property 0) (z.property 1) w

/-- Exact-budget scalar envelope for any distinguished coordinate.
The other two coordinates are restricted to the torus; the distinguished
coordinate ranges over all complex numbers. -/
theorem quadratic_torus_slice_envelope_of_chart (hchart : PinnedSliceChartBound)
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2) (i : Fin 3) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ A+C ≤ (61899/50000)*(polydiskNorm p).toReal ∧
      ∀ (z : Torus 3) (w : ℂ),
        ‖eval (Function.update z.val i w) p‖ ≤ A+C*‖w‖^2 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap i 2
  have hi : σ i = 2 := Equiv.swap_apply_left _ _
  have hi' : σ.symm 2 = i := (σ.symm_apply_eq).mpr hi.symm
  let q := rename σ p
  have hq : q.totalDegree ≤ 2 := (totalDegree_rename_le σ p).trans hp
  have hNorm (r : Polynomial 3) (τ : Equiv.Perm (Fin 3)) :
      polydiskNorm (rename τ r) ≤ polydiskNorm r := by
    simp only [polydiskNorm_eq_torusNorm]
    refine iSup_le fun z => ?_
    let zz : Torus 3 := ⟨z.val ∘ τ, fun j => z.property (τ j)⟩
    rw [eval_rename]
    exact le_iSup (fun t : Torus 3 => ENNReal.ofReal ‖eval t.val r‖) zz
  have hBack : rename σ.symm q = p := by
    dsimp only [q]
    rw [rename_rename, show (σ.symm ∘ σ : Fin 3 → Fin 3) = id by funext j; simp, rename_id]
    rfl
  have hS : polydiskNorm q = polydiskNorm p := by
    refine le_antisymm (hNorm p σ) ?_
    rw [← hBack]
    exact hNorm q σ.symm
  obtain ⟨A,C,hA,hC,hbudget,hdom⟩ := pinnedSlice_last_torus_envelope hchart q hq
  rw [hS] at hbudget
  refine ⟨A,C,hA,hC,hbudget,fun z w => ?_⟩
  let zz : Torus 3 := ⟨z.val ∘ σ.symm, fun j => z.property (σ.symm j)⟩
  have hu : (Function.update zz.val (2 : Fin 3) w) ∘ σ = Function.update z.val i w := by
    funext j
    by_cases hj : σ j = 2
    · have hj' : j = i := ((σ.eq_symm_apply).mpr hj).trans hi'
      change Function.update zz.val (2 : Fin 3) w (σ j) = _
      rw [hj,Function.update_self,hj',Function.update_self]
    · have hj' : j ≠ i := fun h => hj (by rwa [h])
      simp [zz,Function.comp_apply,Function.update_of_ne hj,Function.update_of_ne hj']
  have h := hdom zz w
  change ‖eval (Function.update zz.val (2 : Fin 3) w) (rename σ p)‖ ≤ _ at h
  rwa [eval_rename,hu] at h

/-- A uniform normalized scalar slice bound implies the unrestricted
operator estimate for every tridisk polynomial of degree at most two. -/
theorem quadratic_schurAgler_le_pinned_constant_of_chart (hchart : PinnedSliceChartBound)
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    schurAglerNorm p ≤ ENNReal.ofReal ((61899/50000)*(polydiskNorm p).toReal) := by
  refine sSup_le ?_
  rintro _ ⟨E,g,h,hc,T,rfl⟩
  letI := g
  letI := h
  letI := hc
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_pos_le_add
  intro e he
  let K : ℝ := 61899/50000
  let R := (polydiskNorm p).toReal
  let S := R + e/K
  have hK : 0 < K := by norm_num [K]
  have hRS : R < S := lt_add_of_pos_right _ (div_pos he hK)
  have hS : 0 < S := lt_of_le_of_lt ENNReal.toReal_nonneg hRS
  have hb : ENNReal.ofReal ‖evaluate p T‖ ≤ ENNReal.ofReal (K*S) :=
    (evaluation_le_schurAglerNorm p T).trans (chart_operator_at_budget hchart p hp S hS hRS)
  have heval := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le hS.le)).mp hb
  have hKS : K*S = K*R+e := by
    dsimp only [S]
    rw [mul_add, mul_div_cancel₀ _ hK.ne']
  rw [hKS] at heval
  exact heval

end
end Tridisk.MixedDegree

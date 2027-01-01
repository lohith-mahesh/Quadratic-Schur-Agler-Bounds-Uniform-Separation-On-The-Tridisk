import Tridisk.MixedDegree.PinnedLargeSquare

/-! Polynomial form of the large-square part of the uniform slice bound. -/

namespace Tridisk.MixedDegree

open scoped ENNReal Matrix
open MvPolynomial

private theorem pinned_large_square_rename_le (p : Polynomial 3) (f : Fin 3 → Fin 3) :
    schurAglerNorm (rename f p) ≤ schurAglerNorm p := by
  refine sSup_le ?_
  rintro _ ⟨E,g,h,hc,T,rfl⟩
  letI := g
  letI := h
  letI := hc
  let T' : ContractionTuple 3 E :=
    ⟨fun i => T.operator (f i), fun i => T.contractive (f i), fun i j => T.commutes (f i) (f j)⟩
  have he : (evaluationHom T).comp (rename f) = evaluationHom T' := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [T']
  have he' := congrArg (fun g : Polynomial 3 →ₐ[ℂ] Operator E => g p) he
  simp only [AlgHom.comp_apply,evaluationHom_eq_evaluate] at he'
  rw [he']
  exact evaluation_le_schurAglerNorm p T'

private theorem pinned_large_square_scalar_rename_le (p : Polynomial 3) (f : Fin 3 → Fin 3) :
    polydiskNorm (rename f p) ≤ polydiskNorm p := by
  simp only [polydiskNorm_eq_torusNorm]
  refine iSup_le fun z => ?_
  let w : Torus 3 := ⟨z.val ∘ f, fun i => z.property (f i)⟩
  rw [eval_rename]
  exact le_iSup (fun t : Torus 3 => ENNReal.ofReal ‖eval t.val p‖) w

private theorem pinned_large_square_chart (p : Polynomial 3) (hp : p.totalDegree ≤ 2) :
    ∃ d b, p = pinnedSlicePolynomial d b (p.coeff (Finsupp.single (2 : Fin 3) 2)) := by
  let m : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let c := p.coeff m
  let q := p - monomial m c
  have hMon : (monomial m c).totalDegree ≤ 2 := by
    have hm : monomial m c = C c * X 0 * X (1 : Fin 3) := by
      rw [C_mul_X_eq_monomial,monomial_add_single,pow_one]
    rw [hm]
    have hCX := totalDegree_mul (C c) (X (0 : Fin 3))
    have h := totalDegree_mul (C c * X 0) (X (1 : Fin 3))
    simp only [totalDegree_C,totalDegree_X,zero_add] at hCX h
    omega
  have hq : q.totalDegree ≤ 2 := (totalDegree_sub _ _).trans (max_le hp hMon)
  have hq0 : q.coeff m = 0 := by simp [q,c]
  have hChart := missingMixed_polynomial_X_chart q hq hq0
  dsimp only at hChart
  let d : Polynomial 2 :=
    C (q.coeff 0)+C (q.coeff (Finsupp.single 0 1))*X 0+
    C (q.coeff (Finsupp.single 1 1))*X 1+C (q.coeff (Finsupp.single 0 2))*X 0^2+
    C (q.coeff (Finsupp.single 1 2))*X 1^2+C c*X 0*X 1
  let b : Polynomial 2 :=
    C (q.coeff (Finsupp.single 2 1))+
    C (q.coeff (Finsupp.single 0 1+Finsupp.single 2 1))*X 0+
    C (q.coeff (Finsupp.single 1 1+Finsupp.single 2 1))*X 1
  have hNe : Finsupp.single (2 : Fin 3) 2 ≠ m := by
    intro h
    have h0 := DFunLike.congr_fun h (0 : Fin 3)
    simp [m] at h0
  have ha : p.coeff (Finsupp.single (2 : Fin 3) 2) =
      q.coeff (Finsupp.single (2 : Fin 3) 2) := by simp [q,coeff_monomial,hNe,hNe.symm]
  have hMon' : monomial m c = C c*X 0*X (1 : Fin 3) := by
    rw [C_mul_X_eq_monomial,monomial_add_single,pow_one]
  refine ⟨d,b,?_⟩
  conv_lhs => rw [show p = q + monomial m c by dsimp [q]; ring, hChart, hMon']
  rw [ha]
  simp [pinnedSlicePolynomial,d,b,Fin.castSucc]
  <;> ring

private theorem quadratic_schurAgler_le_of_large_last_square (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (S : ℝ) (hS : 0 < S)
    (hP : polydiskNorm p ≤ ENNReal.ofReal S)
    (ha : (19/100)*S ≤ ‖p.coeff (Finsupp.single (2 : Fin 3) 2)‖) :
    schurAglerNorm p ≤ ENNReal.ofReal ((61899/50000)*S) := by
  obtain ⟨d,b,hc⟩ := pinned_large_square_chart p hp
  rw [hc]
  apply schurAglerNorm_pinnedSlice_le_of_largeSquare_scaled d b _ S hS ha
  intro z w u hz hw hu
  let t : Torus 3 := ⟨![z,w,u],by intro j; fin_cases j <;> simp [hz,hw,hu]⟩
  have he : eval t.val p = eval ![z,w] d + eval ![z,w] b*u +
      p.coeff (Finsupp.single (2 : Fin 3) 2)*u^2 := by
    conv_lhs => rw [hc]
    have ht : t.val ∘ Fin.castSucc = ![z,w] := by
      funext i
      fin_cases i <;> rfl
    simp [pinnedSlicePolynomial,eval_rename,ht,t]
  rw [← he]
  have hB : ENNReal.ofReal ‖eval t.val p‖ ≤ ENNReal.ofReal S := by
    rw [polydiskNorm_eq_torusNorm] at hP
    exact (le_iSup (fun u : Torus 3 => ENNReal.ofReal ‖eval u.val p‖) t).trans hP
  exact (ENNReal.ofReal_le_ofReal_iff hS.le).mp hB

/-- At any distinguished coordinate with square coefficient of modulus
at least (19/100) of the given positive scalar bound, the improved
(61899/50000) operator estimate holds. -/
theorem quadratic_schurAgler_le_of_large_pinned_square (p : Polynomial 3)
    (hp : p.totalDegree ≤ 2) (S : ℝ) (hS : 0 < S) (hP : polydiskNorm p ≤ ENNReal.ofReal S)
    (i : Fin 3) (ha : (19/100)*S ≤ ‖p.coeff (Finsupp.single i 2)‖) :
    schurAglerNorm p ≤ ENNReal.ofReal ((61899/50000)*S) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap i 2
  let q := rename σ p
  have hσ : σ i = 2 := Equiv.swap_apply_left _ _
  have hq : q.totalDegree ≤ 2 := (totalDegree_rename_le σ p).trans hp
  have hqP : polydiskNorm q ≤ ENNReal.ofReal S :=
    (pinned_large_square_scalar_rename_le p σ).trans hP
  have hcoeff := coeff_rename_mapDomain σ σ.injective p (Finsupp.single i 2)
  rw [Finsupp.mapDomain_single,hσ] at hcoeff
  have hqa : (19/100)*S ≤ ‖q.coeff (Finsupp.single (2 : Fin 3) 2)‖ := by rwa [hcoeff]
  have hbound := quadratic_schurAgler_le_of_large_last_square q hq S hS hqP hqa
  have hback : rename σ.symm q = p := by
    dsimp only [q]
    rw [rename_rename,show (σ.symm ∘ σ : Fin 3 → Fin 3) = id by funext j; simp,rename_id]
    rfl
  rw [← hback]
  exact (pinned_large_square_rename_le q σ.symm).trans hbound

end Tridisk.MixedDegree

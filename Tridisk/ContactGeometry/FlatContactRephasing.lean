import Tridisk.ContactGeometry.FlatContact
import Tridisk.ContactGeometry.ContactNormalization

/-! Restore arbitrary torus phases in the flat-contact bound. The
normalized proof supplies a homogeneous certificate, whose norm is
unchanged by back-rotation before pinning. -/

namespace Tridisk.ContactGeometry

open Complex FiniteMoments MvPolynomial
open scoped ENNReal ComplexConjugate

private theorem conj_mul_of_unit (z : ℂ) (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hz, one_pow, ofReal_one]

private theorem pinLift_coordinateScale {d : ℕ} (r : Fin d → ℂ) (Q : Polynomial (d+1)) :
    pinLift (coordinateScale (Fin.cases 1 r) Q) = coordinateScale r (pinLift Q) := by
  have H : (pinLift (d := d)).comp (coordinateScale (Fin.cases 1 r)) =
      (coordinateScale r).comp pinLift := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,coordinateScale_X,map_mul,← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [coordinateScale_X, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun H Q

private noncomputable def flatContactNormalized (p : Polynomial 3) (z : Torus 3) : Polynomial 3 :=
  C (conj (eval z.val p)) * coordinateScale z.val p

private theorem flatContactNormalized_degree (p : Polynomial 3) (z : Torus 3)
    (hp : p.totalDegree ≤ 2) : (flatContactNormalized p z).totalDegree ≤ 2 := by
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C,zero_add]
    exact (contactNormalization_coordinateScale_degree_le _ _).trans hp)

private theorem flatContactNormalized_value (p : Polynomial 3) (z : Torus 3)
    (hz : ‖eval z.val p‖ = 1) :
    eval (fun _ => 1) (flatContactNormalized p z) = 1 := by
  simpa [flatContactNormalized,eval_coordinateScale] using conj_mul_of_unit _ hz

private theorem flatContactNormalized_closed (p : Polynomial 3) (z : Torus 3)
    (hz : ‖eval z.val p‖ = 1)
    (h : ∀ x : ClosedPolydisk 3, ‖eval x.val p‖ ≤ 1) :
    ∀ x : ClosedPolydisk 3, ‖eval x.val (flatContactNormalized p z)‖ ≤ 1 := by
  intro x
  let w : ClosedPolydisk 3 := ⟨fun i => z.val i*x.val i, fun i => by
    rw [norm_mul,z.property,one_mul]
    exact x.property i⟩
  simpa [flatContactNormalized,eval_coordinateScale,norm_mul,norm_conj,hz,w] using h w

private theorem flatContactNormalized_hessian (p : Polynomial 3) (z : Torus 3)
    (hz : ‖eval z.val p‖ = 1) (v : Fin 3 → ℝ) :
    angularHessianDirections (flatContactNormalized p z) (fun _ => 1) v =
      angularHessianDirections p z.val v := by
  have hcurve :
      (fun t : ℝ => ‖eval (fun j => (1 : ℂ)*exp (((t*v j : ℝ):ℂ)*I))
        (flatContactNormalized p z)‖^2) =
      (fun t : ℝ => ‖eval (fun j => z.val j * exp (((t*v j : ℝ):ℂ)*I)) p‖^2) := by
    funext t
    simp [flatContactNormalized,eval_coordinateScale,norm_mul,norm_conj,hz]
  simp only [angularHessianDirections,hcurve]

private theorem flatContact_unrotate_certificate
    (p : Polynomial 3) (z : Torus 3) (hz : ‖eval z.val p‖ = 1)
    (Q : Polynomial 4) (hQ : Q.IsHomogeneous 2)
    (hpin : pinLift Q = flatContactNormalized p z) :
    ∃ Q' : Polynomial 4, Q'.IsHomogeneous 2 ∧ pinLift Q' = p ∧
      schurAglerNorm Q' = schurAglerNorm Q := by
  let a := eval z.val p
  let r (j : Fin 3) := conj (z.val j)
  let r' : Fin 4 → ℂ := Fin.cases 1 r
  let Q' : Polynomial 4 := C a * coordinateScale r' Q
  have hrotate (i : Fin 4) : ‖r' i‖ = 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [r']
    · simp only [r',r,Fin.cases_succ,norm_conj]
      exact z.property j
  refine ⟨Q',?_,?_,?_⟩
  · exact (isHomogeneous_C (Fin 4) a).mul
      (contactNormalization_coordinateScale_homogeneous r' Q hQ)
  · have hphase : (fun i => r i*z.val i) = (1 : Fin 3 → ℂ) := by
      funext i
      exact conj_mul_of_unit _ (z.property i)
    have ha : a*conj a = 1 := (mul_comm _ _).trans (conj_mul_of_unit _ hz)
    simp only [Q', map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    change C a * pinLift (coordinateScale (Fin.cases 1 r) Q) = p
    rw [pinLift_coordinateScale, hpin, flatContactNormalized, map_mul,
      coordinateScale_comp,hphase,coordinateScale_one]
    simp only [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [← mul_assoc, ← map_mul, ha, map_one, one_mul]
  · simp [Q',schurAglerNorm_const_mul,schurAglerNorm_coordinateRotation _ _ hrotate, a, hz]

theorem pinnedNorm_flatContact
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (h : ∀ x : ClosedPolydisk 3, ‖eval x.val p‖ ≤ 1)
    (z : Torus 3) (hz : ‖eval z.val p‖ = 1)
    (hH : ∀ v, angularHessianDirections p z.val v = 0) :
    pinnedNorm 2 p ≤ 1 := by
  let q := flatContactNormalized p z
  obtain ⟨Q,hQ,hpin,hnorm⟩ := flatContact_freeCertificate_normalized q
    (flatContactNormalized_degree p z hp) (flatContactNormalized_value p z hz)
    (flatContactNormalized_closed p z hz h)
    (fun v => (flatContactNormalized_hessian p z hz v).trans (hH v))
  obtain ⟨Q',hQ',hpin',hrot⟩ := flatContact_unrotate_certificate p z hz Q hQ hpin
  rw [← hpin']
  exact (pinnedNorm_two_le_of_homogeneous_pin Q' hQ').trans (hrot.le.trans hnorm)

theorem pinnedNorm_nearlyFlatContact
    (p : Polynomial 3) (hp : p.totalDegree ≤ 2)
    (h : ∀ x : ClosedPolydisk 3, ‖eval x.val p‖ ≤ 1)
    (z : Torus 3) (hz : ‖eval z.val p‖ = 1)
    (hH : ∀ v, |angularHessianDirections p z.val v| ≤ (4/10^18)*(∑ i, (v i)^2)) :
    pinnedNorm 2 p < ENNReal.ofReal (1155/1000) := by
  let q := flatContactNormalized p z
  obtain ⟨Q,hQ,hpin,hnorm⟩ := nearFlatContact_freeCertificate_normalized q
    (flatContactNormalized_degree p z hp) (flatContactNormalized_value p z hz)
    (flatContactNormalized_closed p z hz h)
    (fun v => by rw [flatContactNormalized_hessian p z hz]; exact hH v)
  obtain ⟨Q',hQ',hpin',hrot⟩ := flatContact_unrotate_certificate p z hz Q hQ hpin
  rw [← hpin']
  exact (pinnedNorm_two_le_of_homogeneous_pin Q' hQ').trans_lt (hrot.le.trans_lt hnorm)

end Tridisk.ContactGeometry


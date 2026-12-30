import Tridisk.FreeCoordinate.FourContactGeometry
import Tridisk.FreeCoordinate.FourContactPeakPath
import Tridisk.FreeCoordinate.FourContactOrbitCurvature
import Tridisk.Certificates.PositiveRayDefect

/-! The exact value and tangent jets, together with the inherited angular
curvature bound, give one strict maximum in each peak box. -/

namespace Tridisk.FreeCoordinate.FourContact

open Complex Certificates
open scoped BigOperators ComplexConjugate

theorem angularJetCurve_d1_zero (c : Fin 20 → ℝ) (p : Fin 3 → ℂ) (v : Fin 3 → ℝ) :
    angularJetCurve c p v 1 0 =
      I * ∑ j, (v j : ℂ) * evalMonomialVariation c p j := by
  simp only [angularJetCurve, angularRate, evalMonomialVariation, Complex.ofReal_zero, mul_zero,
    exp_zero, mul_one, pow_one, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring

theorem exact_angular_first_zero (s : Fin 4) (v : Fin 3 → ℝ) :
    deriv (fun t => normSq (angularJetCurve exactCoefficient (pointValue s) v 0 t)) 0 = 0 := by
  rw [(derivative_normSq (angularJetCurve_derivative exactCoefficient (pointValue s) v 0 0)).deriv,
    angularJetCurve_eval, angularJetCurve_d1_zero]
  have he : angularRotate (pointValue s) v 0 = pointValue s := by
    funext j; simp [angularRotate]
  rw [he, exact_value_at_contact]
  have hsum : (conj (phaseValue s) * (I * ∑ j, (v j : ℂ) *
        evalMonomialVariation exactCoefficient (pointValue s) j)).re =
      ∑ j, v j * angularJet exactCoefficient s j := by
    simp only [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show conj (phaseValue s) * (I * ((v j : ℂ) *
        evalMonomialVariation exactCoefficient (pointValue s) j)) =
      (v j : ℂ) * (I * (conj (phaseValue s) *
        evalMonomialVariation exactCoefficient (pointValue s) j)) by ring]
    simp [angularJet, Complex.mul_re, Complex.mul_im]
  simp [hsum, exact_angular_stationarity]

theorem angularSize_strict (v : Fin 3 → ℝ) (hv : v ≠ 0) : 0 < ∑ j, (v j)^2 := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  exact (sq_pos_of_ne_zero hj).trans_le
    (Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j))

theorem local_strictness_in_orbit_box (k : Fin 4) (u : Fin 3 → ℝ)
    (hu : CanonicalBox u) (hne : orbitAction k (canonicalPoint u) ≠ pointValue k) :
    ‖evalQuadratic exactCoefficient (orbitAction k (canonicalPoint u))‖ < 1 := by
  let w := canonicalCenter k
  let v := angleDifference w u
  let d := orbitDirection k v
  let q (t : ℝ) := angularJetCurve exactCoefficient (pointValue k) d 0 t
  let f (t : ℝ) := Complex.normSq (q t)
  have hwu : w ≠ u := by
    intro he
    apply hne
    rw [exact_center_orbit k]
    exact congrArg (fun r => orbitAction k (canonicalPoint r)) he.symm
  have hv := angleDifference_ne_zero hwu
  have hvpos := angularSize_strict v hv
  have hf0 : f 0 = 1 := by
    have h := exact_unit_contacts_distinct.2 k
    have he : angularRotate (pointValue k) d 0 = pointValue k := by
      funext j
      simp [angularRotate]
    dsimp only [f, q]
    rw [angularJetCurve_eval, he, Complex.normSq_eq_norm_sq, h, one_pow]
  have hg0 : deriv f 0 = 0 := exact_angular_first_zero k d
  have hrotate (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      angularRotate (pointValue k) d t =
        orbitAction k (canonicalPoint (fun j => chartAngularSegment (w j) (u j) t)) := by
    rw [exact_center_orbit k]
    change angularRotate (orbitAction k (canonicalPoint w)) (orbitDirection k v) t = _
    rw [angularRotate_orbit]
    exact congrArg (orbitAction k) (angularRotate_chart_interpolation (peakRotation 2) w u t ht)
  have hq1 : q 1 = evalQuadratic exactCoefficient (orbitAction k (canonicalPoint u)) := by
    dsimp only [q]
    rw [angularJetCurve_eval, hrotate 1 (by simp)]
    simp
  have hpositive (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      0 < - angularSecond exactCoefficient (angularRotate (pointValue k) d t) d := by
    let u' (j : Fin 3) := chartAngularSegment (w j) (u j) t
    have hu' : CanonicalBox u' := by
      intro j
      have hw := (peakEndpoints_contains_iff 2 j (w j)).mp (canonicalCenter_mem k j)
      have hu₁ := (peakEndpoints_contains_iff 2 j (u j)).mp (hu j)
      exact (peakEndpoints_contains_iff 2 j (u' j)).mpr
        (chartAngularSegment_mem hw hu₁ ⟨ht.1.le, ht.2.le⟩)
    rw [hrotate t ⟨ht.1.le, ht.2.le⟩]
    have hb := angularSecond_canonical_orbit_strict k u' v hu'
    linarith only [hb, hvpos]
  have hfinal : 0 < 1 - f 1 := by
    apply positive_ray_defect (fun t => 1 - f t) (fun t => -deriv f t)
      (fun t => - angularSecond exactCoefficient (angularRotate (pointValue k) d t) d)
    · intro t _
      have hF := (derivative_normSq (angularJetCurve_derivative exactCoefficient (pointValue k) d 0 t)).differentiableAt
      simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).sub hF.hasDerivAt
    · intro t _
      exact (angularSquaredNorm_second exactCoefficient (pointValue k) d t).neg
    · rw [hf0, sub_self]
    · rw [hg0, neg_zero]
    · exact hpositive
  dsimp only [f] at hfinal
  rw [hq1, Complex.normSq_eq_norm_sq] at hfinal
  by_contra! h
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h 2
  linarith only [hs, hfinal]

theorem exact_local_strictness_on_orbit (p : Fin 3 → ℂ)
    (hbox : InBaseContactOrbit (p 0) (p 1) (p 2)) (hne : ∀ s, p ≠ pointValue s) :
    ‖evalQuadratic exactCoefficient p‖ < 1 := by
  obtain ⟨k,u,hu,rfl⟩ := inCanonicalOrbitBox p hbox
  exact local_strictness_in_orbit_box k u hu (hne k)

theorem exact_contacts_angular_nondegenerate (k : Fin 4) (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    angularSecond exactCoefficient (pointValue k) v < 0 := by
  let w := orbitDirection k v
  have hw : w ≠ 0 := by
    intro hh
    apply hv
    have he := congrArg (orbitDirection k) hh
    dsimp only [w] at he
    rw [orbitDirection_involutive] at he
    exact he.trans (by funext j; fin_cases k <;> fin_cases j <;> simp [orbitDirection])
  have hb := angularSecond_canonical_orbit_strict k (canonicalCenter k) w (canonicalCenter_mem k)
  rw [← exact_center_orbit, show orbitDirection k w = v from orbitDirection_involutive k v] at hb
  have hp := angularSize_strict w hw
  linarith only [hb, hp]

end Tridisk.FreeCoordinate.FourContact

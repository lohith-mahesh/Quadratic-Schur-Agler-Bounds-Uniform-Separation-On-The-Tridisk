import Tridisk.ContactGeometry.PolynomialContactChart
import Tridisk.ContactGeometry.CommonRotations
import Tridisk.Homogeneous.SupportingFunctional

/-! The 48 contact rows consist of the six norming points, each with the
eight common rotations. This identification keeps the polynomial
normalization and all conjugation phases explicit. -/

namespace Tridisk.ContactGeometry

open Tridisk.Certificates Tridisk.Certificates.ContactMinor
open MvPolynomial Finset

private def packIndex (p : Fin 3 × Bool × Fin 8) : Fin 48 :=
  ⟨16*p.1.val+(if p.2.1 then 8 else 0)+p.2.2.val, by
    split <;> omega⟩

private theorem packIndex_injective : Function.Injective packIndex := by
  rintro ⟨i,e,k⟩ ⟨j,f,l⟩ h
  have h' : 16*i.val+(if e then 8 else 0)+k.val =
      16*j.val+(if f then 8 else 0)+l.val := congrArg Fin.val h
  have hj : i=j := Fin.ext (by cases e <;> cases f <;> simp at h' <;> omega)
  subst j
  have hf : e=f := by cases e <;> cases f <;> simp at h' ⊢ <;> omega
  subst f
  have hl : k=l := Fin.ext (by cases e <;> simp at h' <;> omega)
  subst l
  rfl

private theorem packIndex_surjective : Function.Surjective packIndex := by
  intro r
  let i : Fin 3 := ⟨r.val/16,by omega⟩
  let e := decide (8 ≤ r.val%16)
  let k : Fin 8 := ⟨r.val%8,Nat.mod_lt _ (by decide)⟩
  refine ⟨(i,e,k),Fin.ext ?_⟩
  change 16*(r.val/16)+(if decide (8 ≤ r.val%16) then 8 else 0)+r.val%8 = r.val
  by_cases h : 8 ≤ r.val%16 <;> simp [h] <;> omega

noncomputable def contactIndexEquiv : (Fin 3 × Bool × Fin 8) ≃ Fin 48 :=
  Equiv.ofBijective packIndex ⟨packIndex_injective,packIndex_surjective⟩

theorem contactLocation_orbit (i : Fin 3) (e : Bool) (k : Fin 8) :
    contactLocation (contactIndexEquiv (i,e,k)) =
      fun j => eightPhase k * (orbitPoint i e).val j := by
  let a := contactIndexEquiv (i,e,k)
  have hi : a.val / 16 = i.val := by
    change (16*i.val+(if e then 8 else 0)+k.val)/16 = i.val
    cases e <;> simp <;> omega
  have hk : a.val % 8 = k.val := by
    change (16*i.val+(if e then 8 else 0)+k.val)%8 = k.val
    cases e <;> simp <;> omega
  have hE : (a.val % 16 < 8) ↔ e = false := by
    change (16*i.val+(if e then 8 else 0)+k.val)%16 < 8 ↔ e = false
    cases e <;> simp <;> omega
  funext j
  change evalPair exactParameters (contact a j) = _
  rw [contact, eval_mulPair, hi]
  have hK : (⟨a.val%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = k := Fin.ext hk
  rw [hK]
  rw [eightPhase]
  congr 1
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    cases e <;> apply Complex.ext <;>
      simp [hE, orbitPoint, orbitPhase, equilateralPhase, evalPair, wReal, wImag, sqrt13,
        integer, IntervalExpr.eval, exactParameters, div_eq_mul_inv, sub_eq_add_neg,
        Complex.conj_re, Complex.conj_im]
  · have hne : j.val ≠ i.val := fun g => h (Fin.ext g.symm)
    simp [hne, orbitPoint, h, eval_pair]
    rfl

theorem contactLocation_norm (j : Fin 48) (k : Fin 3) : ‖contactLocation j k‖ = 1 := by
  obtain ⟨⟨i,e,r⟩, rfl⟩ := contactIndexEquiv.surjective j
  rw [contactLocation_orbit, norm_mul, eightPhase_norm, (orbitPoint i e).property k, one_mul]

theorem equilateral_contact_value (r : Fin 48) :
    evalPair exactParameters (qStarValue r) =
      eval (contactLocation r) equilateralPolynomial := by
  rw [eval_qStarValue, equilateralPolynomial, eval_symmetricCoefficients]
  simp [contactLocation, realForm, symmetricQuadratic, exactParameters, alpha]
  ring

end Tridisk.ContactGeometry

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Real character spaces of the swap-negation and conjugation action -/

namespace Tridisk.FreeCoordinate
noncomputable section

abbrev JetPart := Fin 10 → ℝ
abbrev JetCoefficients := JetPart × JetPart

/-- The swap-negation action on monomial coefficients, in contact-jet order. -/
def swapJetCoefficients : JetPart →ₗ[ℝ] JetPart where
  toFun v := ![v 0,v 2,v 1,-v 3,v 5,v 4,v 6,v 7,-v 9,-v 8]
  map_add' v w := by funext j; fin_cases j <;> simp [add_comm]
  map_smul' t v := by funext j; fin_cases j <;> simp [mul_neg]

/-- The real eigenspace for a sign of the swap-negation involution. -/
def jetSignSpace (s : ℝ) : Submodule ℝ JetPart where
  carrier := {v | swapJetCoefficients v = s • v}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change swapJetCoefficients v = s • v at hv
    change swapJetCoefficients w = s • w at hw
    change swapJetCoefficients (v+w) = s • (v+w)
    rw [map_add,hv,hw,smul_add]
  smul_mem' := by
    intro t v hv
    change swapJetCoefficients v = _ at hv
    change swapJetCoefficients (t • v) = _
    rw [map_smul,hv,smul_comm t s]

def evenJetPart : (Fin 6 → ℝ) →ₗ[ℝ] JetPart where
  toFun v := ![v 0,v 1,v 1,0,v 2,v 2,v 3,v 4,v 5,-v 5]
  map_add' v w := by funext j; fin_cases j <;> simp [add_comm]
  map_smul' t v := by funext j; fin_cases j <;> simp [mul_neg]

def oddJetPart : (Fin 4 → ℝ) →ₗ[ℝ] JetPart where
  toFun v := ![0,v 0,-v 0,v 1,v 2,-v 2,0,0,v 3,v 3]
  map_add' v w := by funext j; fin_cases j <;> simp [add_comm]
  map_smul' t v := by funext j; fin_cases j <;> simp [mul_neg]

theorem swap_evenJetPart (v : Fin 6 → ℝ) :
    swapJetCoefficients (evenJetPart v) = evenJetPart v := by
  funext j
  fin_cases j <;> simp [swapJetCoefficients,evenJetPart]

theorem swap_oddJetPart (v : Fin 4 → ℝ) :
    swapJetCoefficients (oddJetPart v) = -oddJetPart v := by
  funext j
  fin_cases j <;> simp [swapJetCoefficients,oddJetPart]

private def projectEven (v : JetPart) : Fin 6 → ℝ := ![v 0,v 1,v 4,v 6,v 7,v 8]
private def projectOdd (v : JetPart) : Fin 4 → ℝ := ![v 1,v 3,v 4,v 8]

/-- The six independent even directions are constant, symmetric linear,
symmetric squares, third square, the first cross term, and the antisymmetric
cross term with the third coordinate. -/
def evenJetEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] jetSignSpace 1 where
  toFun v := ⟨evenJetPart v, by change _ = (1 : ℝ) • _; rw [one_smul,swap_evenJetPart]⟩
  invFun v := projectEven v
  left_inv v := by funext j; fin_cases j <;> rfl
  right_inv v := by
    apply Subtype.ext
    have h : swapJetCoefficients v.val = v.val := by
      simpa only [one_smul] using (show swapJetCoefficients v.val = (1 : ℝ) • v.val from v.property)
    have h2 : v.val 1 = v.val 2 := congr_fun h 2
    have h3 : -v.val 3 = v.val 3 := congr_fun h 3
    have h5 : v.val 4 = v.val 5 := congr_fun h 5
    have h9 : -v.val 8 = v.val 9 := congr_fun h 9
    have hzero : v.val 3 = 0 := by linarith only [h3]
    funext j
    fin_cases j <;> simp [projectEven, evenJetPart, h2, h5, h9, hzero]
  map_add' v w := Subtype.ext (map_add _ _ _)
  map_smul' t v := Subtype.ext (map_smul _ _ _)

/-- The four independent odd directions are antisymmetric linear,
third linear, antisymmetric squares, and the symmetric cross term with
the third coordinate. -/
def oddJetEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] jetSignSpace (-1) where
  toFun v := ⟨oddJetPart v, by change _ = (-1 : ℝ) • _; rw [neg_one_smul,swap_oddJetPart]⟩
  invFun v := projectOdd v
  left_inv v := by funext j; fin_cases j <;> rfl
  right_inv v := by
    apply Subtype.ext
    have h : swapJetCoefficients v.val = -v.val := by
      simpa only [neg_one_smul] using (show swapJetCoefficients v.val = (-1 : ℝ) • v.val from v.property)
    have h0 : v.val 0 = -v.val 0 := congr_fun h 0
    have h1 : v.val 2 = -v.val 1 := congr_fun h 1
    have h4 : v.val 5 = -v.val 4 := congr_fun h 4
    have h6 : v.val 6 = -v.val 6 := congr_fun h 6
    have h7 : v.val 7 = -v.val 7 := congr_fun h 7
    have h9 : -v.val 8 = -v.val 9 := congr_fun h 9
    have hz0 : v.val 0 = 0 := by linarith only [h0]
    have hz6 : v.val 6 = 0 := by linarith only [h6]
    have hz7 : v.val 7 = 0 := by linarith only [h7]
    have he9 : v.val 8 = v.val 9 := neg_injective h9
    funext j
    fin_cases j <;> simp [projectOdd, oddJetPart, h1, h4, he9, hz0, hz6, hz7]
  map_add' v w := Subtype.ext (map_add _ _ _)
  map_smul' t v := Subtype.ext (map_smul _ _ _)

theorem evenJetPart_injective : Function.Injective evenJetPart := by
  intro a b h
  apply evenJetEquiv.injective
  exact Subtype.ext h

/-- Real and imaginary copies of each swap eigenspace give the four
characters, in even-real, odd-real, even-imaginary, odd-imaginary order. -/
def jetCharacterSpace (swapEven conjugationEven : Bool) : Submodule ℝ JetCoefficients :=
  let s := jetSignSpace (if swapEven then 1 else -1)
  if conjugationEven then s.prod ⊥ else Submodule.prod ⊥ s

private def characterSpaceEquiv (swapEven conjugationEven : Bool) :
    jetSignSpace (if swapEven then 1 else -1) ≃ₗ[ℝ] jetCharacterSpace swapEven conjugationEven := by
  cases conjugationEven
  · refine
      { toFun := fun v => ⟨(0,v.val), ?_⟩
        invFun := fun v => ⟨v.val.2, v.property.2⟩
        left_inv := fun v => rfl
        right_inv := fun v => Subtype.ext (Prod.ext ?_ rfl)
        map_add' := fun v w => Subtype.ext (Prod.ext (zero_add _).symm rfl)
        map_smul' := fun t v => Subtype.ext (Prod.ext (smul_zero _).symm rfl) }
    · exact ⟨Submodule.zero_mem _,v.property⟩
    · exact ((Submodule.mem_bot ℝ).mp v.property.1).symm
  · refine
      { toFun := fun v => ⟨(v.val,0), ?_⟩
        invFun := fun v => ⟨v.val.1, v.property.1⟩
        left_inv := fun v => rfl
        right_inv := fun v => Subtype.ext (Prod.ext rfl ?_)
        map_add' := fun v w => Subtype.ext (Prod.ext rfl (zero_add _).symm)
        map_smul' := fun t v => Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
    · exact ⟨v.property,Submodule.zero_mem _⟩
    · exact ((Submodule.mem_bot ℝ).mp v.property.2).symm

theorem jetCharacterSpace_finrank (swapEven conjugationEven : Bool) :
    Module.finrank ℝ (jetCharacterSpace swapEven conjugationEven) =
      if swapEven then 6 else 4 := by
  rw [← (characterSpaceEquiv swapEven conjugationEven).finrank_eq]
  cases swapEven
  · simpa using oddJetEquiv.finrank_eq.symm
  · simpa using evenJetEquiv.finrank_eq.symm

theorem nonzero_jetSlice_kernel (L : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) :
    ∃ v, v ≠ 0 ∧ L v = 0 := by
  by_contra! h
  have h' : LinearMap.ker L = ⊥ := by
    apply bot_unique
    intro v hv
    apply (Submodule.mem_bot ℝ).mpr
    by_contra hn
    exact h v hn (LinearMap.mem_ker.mp hv)
  exact (LinearMap.ker_ne_bot_of_finrank_lt (by simp) : LinearMap.ker L ≠ ⊥) h'

/-- One nonzero kernel direction supported in each coefficient half gives
two independent kernel vectors and drops the rank from twenty to eighteen. -/
theorem jet_rank_le_of_separate_kernels {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : JetCoefficients →ₗ[ℝ] V) (a b : JetPart) (ha : a ≠ 0) (hb : b ≠ 0)
    (hLa : L (a,0) = 0) (hLb : L (0,b) = 0) :
    Module.finrank ℝ (LinearMap.range L) ≤ 18 := by
  let K : (ℝ × ℝ) →ₗ[ℝ] JetCoefficients :=
    { toFun := fun x => (x.1 • a,x.2 • b)
      map_add' := fun x y => Prod.ext (add_smul ..) (add_smul ..)
      map_smul' := fun t x => Prod.ext (mul_smul ..) (mul_smul ..) }
  have hK : ∀ x, K x ∈ LinearMap.ker L := by
    intro x
    rw [LinearMap.mem_ker]
    change L (x.1 • a,x.2 • b) = 0
    rw [show (x.1 • a,x.2 • b) = x.1 • ((a,0) : JetCoefficients) +
        x.2 • ((0,b) : JetCoefficients) by simp]
    simp only [map_add,map_smul,hLa,hLb,smul_zero,add_zero]
  let M := K.codRestrict (LinearMap.ker L) hK
  have hinj : Function.Injective M := by
    intro x y h
    have hKxy : K x = K y := congrArg Subtype.val h
    have e₁ : x.1 • a = y.1 • a := congrArg Prod.fst hKxy
    have e₂ : x.2 • b = y.2 • b := congrArg Prod.snd hKxy
    have h₁ : (x.1-y.1) • a = 0 := by rw [sub_smul,e₁,sub_self]
    have h₂ : (x.2-y.2) • b = 0 := by rw [sub_smul,e₂,sub_self]
    exact Prod.ext (sub_eq_zero.mp ((smul_eq_zero.mp h₁).resolve_right ha))
      (sub_eq_zero.mp ((smul_eq_zero.mp h₂).resolve_right hb))
  have hker : 2 ≤ Module.finrank ℝ (LinearMap.ker L) := by
    simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hinj
  have hr := L.finrank_range_add_finrank_ker
  have ht : Module.finrank ℝ JetCoefficients = 20 := by
    simp [JetCoefficients, JetPart, Module.finrank_prod]
  rw [ht] at hr
  omega

end

end Tridisk.FreeCoordinate

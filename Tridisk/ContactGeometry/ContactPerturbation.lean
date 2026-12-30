import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compactness turns local second-order contact estimates into a uniform
two-sided feasible perturbation. -/

namespace Tridisk.ContactGeometry

open Complex Set Filter
open scoped Topology ComplexConjugate

/-- Local domination at the zeros of a continuous nonnegative slack
function promotes to uniform domination on a compact domain. -/
theorem compact_uniform_contact_domination {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (f g : X → ℝ) (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x,0≤f x) (hg : ∀ x,0≤g x)
    (hlocal : ∀ x, f x=0 → ∃ C : ℝ, 0<C ∧ ∀ᶠ y in 𝓝 x, g y≤C*f y) :
    ∃ C : ℝ, 0<C ∧ ∀ x, g x≤C*f x := by
  classical
  have hN (x : X) : ∃ C : ℝ, 0<C ∧ ∀ᶠ y in 𝓝 x, g y≤C*f y := by
    by_cases hx : f x=0
    · exact hlocal x hx
    have hx : 0<f x := lt_of_le_of_ne (hf x) (Ne.symm hx)
    let C := (g x+1)/f x
    refine ⟨C,div_pos (by linarith [hg x]) hx,?_⟩
    have h0 : g x<C*f x := by
      dsimp [C]
      rw [div_mul_cancel₀ _ hx.ne']
      linarith
    have ho : IsOpen {y | g y<C*f y} := isOpen_lt cg (continuous_const.mul cf)
    have hOn : ∀ᶠ y in 𝓝 x,g y<C*f y := ho.mem_nhds h0
    exact hOn.mono (fun _ hy => hy.le)
  choose C hC hN using hN
  let U (x : X) := interior {y | g y≤C x*f y}
  have hcover : (univ : Set X) ⊆ ⋃ x,U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hN x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior) hcover
  let R := 1+∑ x ∈ s,C x
  refine ⟨R,by
    have hsum : 0≤∑ x∈s,C x := Finset.sum_nonneg (fun x _ => (hC x).le)
    dsimp [R]
    linarith,?_⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have ht : g x≤C y*f x :=
    show x ∈ {z | g z≤C y*f z} from interior_subset hxy
  have hC' : C y≤R := by
    have H := Finset.single_le_sum (fun z (_ : z∈s) => (hC z).le) hy
    dsimp [R]
    linarith only [H]
  exact ht.trans (mul_le_mul_of_nonneg_right hC' (hf x))

noncomputable def contactSlack (p : ℂ) : ℝ := 1-‖p‖^2

noncomputable def contactPerturbationCost (p q : ℂ) : ℝ := 2*|(conj p*q).re|+‖q‖^2

private theorem complex_perturbation_sq (p q : ℂ) (t : ℝ) :
    ‖p+(t:ℂ)*q‖^2 = ‖p‖^2+2*t*(conj p*q).re+t^2*‖q‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im,zero_mul,sub_zero,add_zero]
  ring

/-- Domination by the scalar slack bounds both signs of a perturbation. -/
theorem norm_perturbation_le_one (p q : ℂ) (ε t : ℝ) (hε : 0≤ε) (hε' : ε≤1)
    (ht : |t|≤ε) (h : ε*contactPerturbationCost p q≤contactSlack p) :
    ‖p+(t:ℂ)*q‖≤1 := by
  have hc₁ : t*(conj p*q).re≤ε*|(conj p*q).re| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  have hc₂ : t^2≤ε := by
    have H := (sq_le_sq₀ (abs_nonneg t) hε).mpr ht
    rw [sq_abs] at H
    nlinarith [mul_le_mul_of_nonneg_left hε' hε]
  have hc₃ := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg ‖q‖)
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [complex_perturbation_sq,one_pow]
  change ε*(2*|(conj p*q).re|+‖q‖^2)≤1-‖p‖^2 at h
  nlinarith only [h,hc₁,hc₃]

/-- At every unit contact, a local bound of perturbation cost by slack
suffices to find a single nonzero perturbation size for the whole torus. -/
theorem exists_twoSided_contact_perturbation {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (p q : X → ℂ) (cp : Continuous p) (cq : Continuous q)
    (hp : ∀ x, ‖p x‖≤1)
    (hl : ∀ x, ‖p x‖=1 → ∃ C : ℝ, 0<C ∧
      ∀ᶠ y in 𝓝 x, contactPerturbationCost (p y) (q y)≤C*contactSlack (p y)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ x,
      ‖p x+(ε:ℂ)*q x‖≤1 ∧ ‖p x+((-ε:ℝ):ℂ)*q x‖≤1 := by
  let f (x : X) := contactSlack (p x)
  let g (x : X) := contactPerturbationCost (p x) (q x)
  have cf : Continuous f := by dsimp [f,contactSlack]; fun_prop
  have cg : Continuous g := by dsimp [g,contactPerturbationCost]; fun_prop
  have hf (x : X) : 0≤f x := by
    dsimp [f,contactSlack]
    have H := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (hp x)
    linarith
  have hg (x : X) : 0≤g x :=
    add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg _)
  have hl' (x : X) (hx : f x=0) :
      ∃ C : ℝ,0<C ∧ ∀ᶠ y in 𝓝 x,g y≤C*f y := by
    apply hl
    dsimp [f,contactSlack] at hx
    nlinarith [norm_nonneg (p x)]
  obtain ⟨C,hC,hgC⟩ := compact_uniform_contact_domination f g cf cg hf hg hl'
  let ε := 1/(C+1)
  have hε : 0<ε := div_pos (by norm_num) (by linarith)
  have hε' : ε≤1 := (div_le_one (by linarith : 0<C+1)).mpr (by linarith)
  have hεC : ε*C≤1 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_one (by linarith : 0<C+1)).mpr (by linarith)
  refine ⟨ε,hε,?_⟩
  intro x
  have hbound : ε*g x≤f x := calc
    _ ≤ ε*(C*f x) := mul_le_mul_of_nonneg_left (hgC x) hε.le
    _ = (ε*C)*f x := by ring
    _ ≤ _ := mul_le_of_le_one_left (hf x) hεC
  exact ⟨norm_perturbation_le_one _ _ _ _ hε.le hε' (by simp [abs_of_pos hε]) hbound,
    norm_perturbation_le_one _ _ _ _ hε.le hε' (by simp [abs_of_pos hε]) hbound⟩

end Tridisk.ContactGeometry

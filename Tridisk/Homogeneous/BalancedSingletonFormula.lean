import Tridisk.Homogeneous.BalancedAngularReduction

/-! The singleton evaluations reduce to elementary one-dimensional
distances after dividing by the nuisance coefficient. -/

namespace Tridisk.Certificates.BalancedPlane

open ComplexConjugate Real

def singletonAt (i : Fin 3) (ζ : ℂ) (hζ : ‖ζ‖ = 1) : Torus 3 :=
  ⟨fun j => if j = i then ζ else 1, fun j => by
    by_cases h : j = i <;> simp [h,hζ]⟩

noncomputable def singletonFactor (ζ : ℂ) : ℂ := (1/9 : ℂ)*(ζ+2)^2

noncomputable def singletonCenterOf (ζ : ℂ) : ℂ := 2*((ζ-1)/(ζ+2))^2

private theorem cayley_rotation_factor (g : ℂ) (hg : ‖g‖ = 1) (x y : ℝ)
    (hxy : x^2+y^2 = 1) :
    (x : ℂ)^2 + g^2*(y : ℂ)^2 =
      g*((g.re:ℂ)-((x^2-y^2 : ℝ) : ℂ)*(g.im:ℂ)*Complex.I) := by
  have hn : g * conj g = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hg]; norm_num
  have hc : (g.re:ℂ) = (g+conj g)/2 := by
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring
  have hi : (g.im:ℂ)*Complex.I = (g-conj g)/2 := by
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im] <;> ring
  have h : (x:ℂ)^2+(y:ℂ)^2 = 1 := by exact_mod_cast hxy
  push_cast
  calc
    _ = (g*conj g)*(x:ℂ)^2 + g^2*(y:ℂ)^2 := by rw [hn,one_mul]
    _ = g*((g+conj g)/2 - ((x:ℂ)^2-(y:ℂ)^2)*((g-conj g)/2)) := by
      linear_combination (g*(g+conj g)/2) * h
    _ = g*((g.re:ℂ)-((x:ℂ)^2-(y:ℂ)^2)*((g.im:ℂ)*Complex.I)) := by rw [hc, ← hi]
    _ = _ := by ring

private theorem singletonFactor_mul_center {ζ : ℂ} (h : ζ+2 ≠ 0) :
    singletonFactor ζ * singletonCenterOf ζ = (2/9 : ℂ)*(ζ-1)^2 := by
  unfold singletonFactor singletonCenterOf
  field_simp [h]
  <;> ring

private theorem singleton_basis_zero (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    planeU (singletonAt 0 ζ hζ).val = (Real.sqrt (2/3):ℂ)*(ζ-1) ∧
    planeV (singletonAt 0 ζ hζ).val = 0 := by
  have he : 2*Real.sqrt (1/6) = Real.sqrt (2/3) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/6), Real.sq_sqrt (by norm_num)]
    norm_num
  have hec := congrArg Complex.ofReal he
  push_cast at hec
  constructor
  · unfold planeU
    change (Real.sqrt (1/6):ℂ)*(2*ζ-(1+1)) = (Real.sqrt (2/3):ℂ)*(ζ-1)
    rw [← hec]
    ring
  · unfold planeV
    change (Real.sqrt (1/2):ℂ)*(1-1)=0
    ring

private theorem singleton_basis_one (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    planeU (singletonAt 1 ζ hζ).val = -(1/2 : ℂ)*((Real.sqrt (2/3):ℂ)*(ζ-1)) ∧
    planeV (singletonAt 1 ζ hζ).val = ((Real.sqrt 3 / 2 : ℝ) : ℂ)*((Real.sqrt (2/3):ℂ)*(ζ-1)) := by
  have h₁ : Real.sqrt (1/6) = (1/2)*Real.sqrt (2/3) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/6), Real.sq_sqrt (by norm_num)]
    norm_num
  have h₂ : Real.sqrt (1/2) = (Real.sqrt 3/2)*Real.sqrt (2/3) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sq_sqrt (by norm_num)]
    norm_num
  have h₁c := congrArg Complex.ofReal h₁
  have h₂c := congrArg Complex.ofReal h₂
  push_cast at h₁c h₂c
  constructor
  · unfold planeU
    change (Real.sqrt (1/6):ℂ)*(2*1-(ζ+1)) = _
    rw [h₁c]
    ring
  · unfold planeV
    change (Real.sqrt (1/2):ℂ)*(ζ-1) = _
    rw [h₂c]
    push_cast
    ring

theorem singleton_plane_normed_value
    (θ : ℝ) (g l ζ : ℂ) (hg : ‖g‖ = 1) (hζ : ‖ζ‖ = 1) (hζ' : ζ+2 ≠ 0)
    (i : Fin 2) :
    let ci := if i = 0 then cos (2*θ) else -(1/2)*cos (2*θ)-(Real.sqrt 3/2)*sin (2*θ)
    planeForm θ (g^2) l (singletonAt i.castSucc ζ hζ).val =
      singletonFactor ζ * (l + singletonCenterOf ζ * g *
        ((g.re:ℂ)-(ci:ℂ)*(g.im:ℂ)*Complex.I)) := by
  let X := (Real.sqrt (2/3):ℂ)*(ζ-1)
  have hX : X^2 = (2/3:ℂ)*(ζ-1)^2 := by
    dsimp [X]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast <;> rfl
  have hsc := sin_sq_add_cos_sq θ
  have hS := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  let x₀ := cos θ
  let y₀ := -sin θ
  let x₁ := -(1/2)*cos θ + (Real.sqrt 3/2)*sin θ
  let y₁ := (1/2)*sin θ + (Real.sqrt 3/2)*cos θ
  have h01 : x₀^2+y₀^2=1 := by dsimp [x₀,y₀]; nlinarith only [hsc]
  have h11 : x₁^2+y₁^2=1 := by
    calc
      _ = ((1+Real.sqrt 3^2)/4)*(sin θ^2+cos θ^2) := by dsimp [x₁,y₁]; ring
      _ = 1 := by rw [hS,hsc]; norm_num
  have hc₀ : x₀^2-y₀^2 = cos (2*θ) := by rw [cos_two_mul']; dsimp [x₀,y₀]; ring
  have hc₁ : x₁^2-y₁^2 = -(1/2)*cos (2*θ)-(Real.sqrt 3/2)*sin (2*θ) := by
    rw [cos_two_mul',sin_two_mul]
    dsimp [x₁,y₁]
    nlinarith only [congrArg (fun x : ℝ => x*cos θ^2) hS,
      congrArg (fun x : ℝ => x*sin θ^2) hS]
  have normed {x y : ℝ} (hxy : x^2+y^2=1) :
      (1/3:ℂ)*(((x:ℂ)*X)^2 + g^2*((y:ℂ)*X)^2) =
        singletonFactor ζ * singletonCenterOf ζ * g *
          ((g.re:ℂ)-((x^2-y^2:ℝ):ℂ)*(g.im:ℂ)*Complex.I) := by
    calc
      _ = (1/3:ℂ)*X^2*((x:ℂ)^2 + g^2*(y:ℂ)^2) := by ring
      _ = _ := by rw [cayley_rotation_factor g hg x y hxy, singletonFactor_mul_center hζ', hX]; ring
  fin_cases i
  · let z := singletonAt 0 ζ hζ
    have H : V z.val = singletonFactor ζ := by
      change (1/9:ℂ)*(ζ+(1+1))^2 = (1/9:ℂ)*(ζ+2)^2
      ring
    obtain ⟨hU,hV⟩ := singleton_basis_zero ζ hζ
    change planeForm θ (g^2) l z.val =
      singletonFactor ζ*(l+singletonCenterOf ζ*g*((g.re:ℂ)-(cos (2*θ):ℂ)*(g.im:ℂ)*Complex.I))
    rw [planeForm,hU,hV,H]
    rw [← hc₀]
    have h := normed h01
    dsimp [x₀,y₀] at h ⊢
    push_cast at h ⊢
    linear_combination h
  · let z := singletonAt 1 ζ hζ
    have H : V z.val = singletonFactor ζ := by
      change (1/9:ℂ)*(1+(ζ+1))^2 = (1/9:ℂ)*(ζ+2)^2
      ring
    obtain ⟨hU,hV⟩ := singleton_basis_one ζ hζ
    change planeForm θ (g^2) l z.val =
      singletonFactor ζ*(l+singletonCenterOf ζ*g*
        ((g.re:ℂ)-((-(1/2)*cos (2*θ)-(Real.sqrt 3/2)*sin (2*θ) : ℝ):ℂ)*(g.im:ℂ)*Complex.I))
    rw [planeForm,hU,hV,H,← hc₁]
    have h := normed h11
    dsimp [x₁,y₁] at h ⊢
    push_cast at h ⊢
    linear_combination h

end Tridisk.Certificates.BalancedPlane

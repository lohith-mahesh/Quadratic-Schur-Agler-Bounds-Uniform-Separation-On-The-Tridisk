import Tridisk.MixedDegree.BinarySliceWeights
import Tridisk.Foundations.TorusMaximum

/-! Phase normalization and compact torus facts for the pinned slice chart. -/

namespace Tridisk.MixedDegree

abbrev PinnedSliceBilinear := (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ
abbrev PinnedSliceLinear := (Fin 3 → ℂ) →ₗ[ℂ] ℂ

/-- A unit scalar can make the phase of a square term positive. -/
theorem exists_pinnedSlice_square_rotation (a : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u^2*a = (‖a‖ : ℂ) := by
  obtain ⟨u,hu,hr⟩ := exists_square_phase a
  have hn : ‖u^2*a‖ = ‖a‖ := by simp [norm_mul,norm_pow,hu]
  have hs : ‖u^2*a‖^2 = ‖a‖^2 := congrArg (fun r : ℝ => r^2) hn
  rw [Complex.sq_norm, Complex.normSq_apply, hr] at hs
  exact ⟨u,hu,Complex.ext (by simpa using hr) (by
    change (u^2*a).im = 0
    nlinarith only [hs])⟩

/-- Expand a linear slice coefficient in the coordinate basis. -/
theorem pinnedSlice_linear_basis {n : ℕ} (b : (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (z : Fin n → ℂ) :
    b z = ∑ i, b (Pi.single i 1) * z i := by
  classical
  have h : (∑ i, z i • (Pi.single i 1 : Fin n → ℂ)) = z := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  rw [← h, map_sum]
  simp only [map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hz := congrArg (fun v : Fin n → ℂ => v i) h
  change ((∑ j, z j • (Pi.single j 1 : Fin n → ℂ)) i) = z i at hz
  rw [hz,mul_comm]

/-- The absolute affine-coefficient budget bounds every torus evaluation. -/
theorem pinnedSlice_linear_torus_le_budget {n : ℕ} (b : (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (z : Torus n) : ‖b z.val‖ ≤ ∑ i, ‖b (Pi.single i 1)‖ := by
  rw [pinnedSlice_linear_basis]
  refine (norm_sum_le _ _).trans ?_
  have hz (i : Fin n) : ‖z.val i‖ = 1 := z.property i
  simp_rw [norm_mul,hz,mul_one]
  exact le_rfl

/-- The affine-coefficient budget is attained, by aligning each coordinate. -/
theorem exists_pinnedSlice_linear_budget_point {n : ℕ} (b : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    ∃ z : Torus n, ‖b z.val‖ = ∑ i, ‖b (Pi.single i 1)‖ := by
  classical
  choose u hu he using fun i : Fin n => exists_pinnedSlice_square_rotation (b (Pi.single i 1))
  let z : Torus n := ⟨fun i => u i^2, fun i => by simp [norm_pow,hu i]⟩
  have hz : b z.val = ((∑ i, ‖b (Pi.single i 1)‖ : ℝ) : ℂ) := by
    rw [pinnedSlice_linear_basis]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => by simpa [z,mul_comm] using he i)
  refine ⟨z,?_⟩
  rw [hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]

theorem pinnedSlice_linear_continuous (b : PinnedSliceLinear) : Continuous b := by
  have hb : (fun z => b z) = fun z => ∑ i, b (Pi.single i 1) * z i :=
    funext (pinnedSlice_linear_basis b)
  change Continuous (fun z => b z)
  rw [hb]
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem pinnedSlice_bilinear_diagonal_continuous (d : PinnedSliceBilinear) :
    Continuous (fun z => d z z) := by
  have he (z : Fin 3 → ℂ) : d z z =
      ∑ i, ∑ j, d (Pi.single i 1) (Pi.single j 1) * z i * z j := by
    have h1 := pinnedSlice_linear_basis (d.flip z) z
    change d z z = ∑ i, d (Pi.single i 1) z * z i at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pinnedSlice_linear_basis (d (Pi.single i 1)),Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [he]
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)

/-- The torus of the complementary chart is compact. -/
theorem pinnedSlice_isCompact_torus (n : ℕ) : IsCompact (Torus n) := by
  convert isCompact_univ_pi (fun _ : Fin n => isCompact_sphere (0 : ℂ) 1) using 1
  ext z
  simp [Torus,Metric.mem_sphere,dist_zero_right]

private def pinnedSlice_phase_map (u : Fin 3 → ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun z := fun i => u i*z i
  map_add' z w := by funext i; change u i*(z i+w i)=u i*z i+u i*w i; ring
  map_smul' a z := by funext i; change u i*(a*z i)=a*(u i*z i); ring

private theorem phase_map_mem_torus (u z : Torus 3) :
    pinnedSlice_phase_map u.val z.val ∈ Torus 3 := fun i => by
  change ‖u.val i * z.val i‖ = 1
  rw [norm_mul,u.property i,z.property i,mul_one]

private theorem phase_map_one (u : Fin 3 → ℂ) :
    pinnedSlice_phase_map u (fun _ => (1 : ℂ)) = u := by
  funext i
  change u i*1=u i
  ring

/-- The normalized torus gauge: the distinguished square coefficient
is nonnegative and the complementary constant-term norm is realized
at the all-ones point. -/
def GaugedPinnedSliceBound : Prop :=
  ∀ (d : PinnedSliceBilinear) (b : PinnedSliceLinear) (a D : ℝ),
    0 ≤ a → 0 < 1-a-D →
    d (fun _ => 1) (fun _ => 1) = (D : ℂ) →
    (∀ z : Torus 3, ‖d z.val z.val‖ ≤ D) →
    (∀ z : Torus 3, ∀ w : ℂ, ‖w‖=1 → ‖d z.val z.val+b z.val*w+(a : ℂ)*w^2‖ ≤ 1) →
    ∃ A C : ℝ, 0≤A ∧ 0≤C ∧ a≤C ∧ A+C≤61899/50000 ∧
      ∀ z : Torus 3, ∀ w : ℂ, ‖d z.val z.val+b z.val*w+(a : ℂ)*w^2‖ ≤ A+C*‖w‖^2

/-- A proof in the positive gauge implies the complex chart bound. A
strict scalar budget ensures positive deficit after phase normalization. -/
theorem pinnedSlice_complexChart_of_gauged (hG : GaugedPinnedSliceBound)
    (d : PinnedSliceBilinear) (b : PinnedSliceLinear) (a : ℂ)
    (hS : ∃ t : ℝ, t < 1 ∧ ∀ (z : Torus 3) (w : ℂ), ‖w‖=1 →
        ‖d z.val z.val+b z.val*w+a*w^2‖ ≤ t) :
    ∃ A C : ℝ, 0≤A ∧ 0≤C ∧ ‖a‖≤C ∧ A+C≤61899/50000 ∧
      ∀ z : Torus 3, ∀ w : ℂ, ‖d z.val z.val+b z.val*w+a*w^2‖ ≤ A+C*‖w‖^2 := by
  obtain ⟨t,ht,hT⟩ := hS
  let oneZ : Torus 3 := ⟨fun _ => 1,fun _ => norm_one⟩
  have ht0 : 0≤t := (norm_nonneg _).trans (hT oneZ 1 norm_one)
  obtain ⟨z₀,hz₀,hmax⟩ := (pinnedSlice_isCompact_torus 3).exists_isMaxOn
    ⟨oneZ.val,oneZ.property⟩ (pinnedSlice_bilinear_diagonal_continuous d).norm.continuousOn
  let z0 : Torus 3 := ⟨z₀,hz₀⟩
  let D := ‖d z₀ z₀‖
  obtain ⟨u,hu,huv⟩ := exists_pinnedSlice_square_rotation (d z₀ z₀)
  obtain ⟨w₀,hw₀,hwv⟩ := exists_pinnedSlice_square_rotation a
  let v : Torus 3 := ⟨fun i => u*z0.val i,fun i => by simp [norm_mul,hu,z0.property i]⟩
  let T := pinnedSlice_phase_map v.val
  let d' := d.compl₁₂ T T
  let b' := w₀ • b.comp T
  have hd1 : d' (fun _ => 1) (fun _ => 1) = (D : ℂ) := by
    change d (pinnedSlice_phase_map v.val (fun _ => 1))
      (pinnedSlice_phase_map v.val (fun _ => 1)) = _
    rw [phase_map_one]
    change d (u • z₀) (u • z₀) = _
    rw [(d (u • z₀)).map_smul u z₀,d.map_smul u z₀,LinearMap.smul_apply]
    change u*(u*d z₀ z₀) = _
    rw [← mul_assoc,← pow_two,huv]
  have hbD (z : Torus 3) : ‖d' z.val z.val‖ ≤ D :=
    hmax (phase_map_mem_torus v z)
  have hq (z : Torus 3) (w : ℂ) :
      d' z.val z.val+b' z.val*w+(‖a‖ : ℂ)*w^2 =
        d (T z.val) (T z.val)+b (T z.val)*(w₀*w)+a*(w₀*w)^2 := by
    change d (T z.val) (T z.val)+w₀*b (T z.val)*w+(‖a‖ : ℂ)*w^2 = _
    rw [← hwv]
    ring
  have hT' (z : Torus 3) (w : ℂ) (hw : ‖w‖=1) :
      ‖d' z.val z.val+b' z.val*w+(‖a‖ : ℂ)*w^2‖ ≤ 1 := by
    rw [hq]
    exact (hT ⟨T z.val,phase_map_mem_torus v z⟩ (w₀*w)
      (by simp [norm_mul,hw,hw₀])).trans ht.le
  obtain ⟨l,hl,hld,_⟩ := quadraticSlice_exists_weights (d z₀ z₀) (b z₀) a t ht0 (hT z0)
  have hΔ : 0 < 1-‖a‖-D := by
    change 0 < 1-‖a‖-‖d z₀ z₀‖
    linarith only [hl,hld,ht]
  obtain ⟨A,C,hA,hC,hac,hcost,henv⟩ :=
    hG d' b' ‖a‖ D (norm_nonneg _) hΔ hd1 hbD hT'
  refine ⟨A,C,hA,hC,hac,hcost,fun z w => ?_⟩
  let z' : Torus 3 := ⟨fun i => z.val i/v.val i,fun i => by simp [norm_div,z.property i,v.property i]⟩
  have hz' : T z'.val = z.val := by
    funext i
    have hv : v.val i ≠ 0 := norm_ne_zero_iff.mp (by simp [v.property i])
    change v.val i*(z.val i/v.val i) = z.val i
    rw [mul_div_cancel₀ _ hv]
  have hwz : w₀*(w/w₀) = w := mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by simp [hw₀]))
  have hh := henv z' (w/w₀)
  rw [hq,hz',hwz,norm_div,hw₀,div_one] at hh
  exact hh

end Tridisk.MixedDegree

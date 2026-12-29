import Tridisk.Certificates.IntervalBoxes
import Tridisk.Foundations.Constants
import Tridisk.Foundations.Norms
import Mathlib.Data.Fin.VecNotation

/-! Exact one- and two-probe exclusion for the balanced leading plane.
The box checker uses rational dyadic endpoints; sample indices serve only as
hints and cannot change acceptance without passing the full-box tests. -/

namespace Tridisk.Certificates.BalancedPlane

set_option maxRecDepth 1200

def scale : ℤ := 2 ^ 42

private theorem scale_pos : 0 < scale := by decide

private abbrev I := Interval
private abbrev Z := ComplexInterval
private def rat (n : ℤ) (d : ℤ := 1) : I := Interval.encloseRational scale n d
private def iadd := Interval.add
private def isub := Interval.sub
private def imul := Interval.mul scale
private def isq := Interval.sq scale
private def iinv := Interval.recip scale
private def zadd := ComplexInterval.add
private def zneg := ComplexInterval.neg
private def zsub (a b : Z) := zadd a (zneg b)
private def zmul := ComplexInterval.mul scale
private def zsq (a : Z) : Z := zmul a a
private def znorm2 := ComplexInterval.normSq scale
private def c (a : I) : Z := ⟨a, rat 0⟩
private def zscale (a : I) (b : Z) : Z := ⟨imul a b.re, imul a b.im⟩

private theorem rat_encloses (n d : ℤ) (hd : 0 < d) : (rat n d).Encloses scale ((n : ℝ) / d) :=
  Interval.encloses_rational scale n d hd

private theorem int_encloses (n : ℤ) : (rat n).Encloses scale (n : ℝ) := by
  simpa using rat_encloses n 1 (by decide)

private theorem c_encloses {a : I} {x : ℝ} (hx : a.Encloses scale x) :
    (c a).Encloses scale (x : ℂ) := ⟨hx, by simpa using int_encloses 0⟩

private theorem zscale_encloses {a : I} {b : Z} {x : ℝ} {z : ℂ}
    (hx : a.Encloses scale x) (hz : b.Encloses scale z) :
    (zscale a b).Encloses scale ((x : ℂ) * z) := by
  constructor
  · simpa only [zscale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      Interval.encloses_mul scale_pos hx hz.1
  · simpa only [zscale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
      Interval.encloses_mul scale_pos hx hz.2

private theorem exact_lt {a b : I} {x y : ℝ} (hx : a.Encloses scale x)
    (hy : b.Encloses scale y) (h : a.upper < b.lower) : x < y := by
  have h' : (a.upper : ℝ) < (b.lower : ℝ) := by exact_mod_cast h
  exact lt_of_mul_lt_mul_left (hx.2.trans_lt (h'.trans_le hy.1))
    (show (0 : ℝ) ≤ scale by exact_mod_cast scale_pos.le)

theorem single_probe {F V w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ 1)
    (h : R + ‖V‖ < ‖F‖) : R < ‖F + w * V‖ := by
  have hm : ‖w * V‖ ≤ ‖V‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hw
  have hb : ‖F‖ ≤ ‖F + w * V‖ + ‖w * V‖ := by
    calc
      _ = ‖(F + w * V) - w * V‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  linarith

theorem two_probe {F F' V V' w : ℂ} {R : ℝ}
    (h : R * (‖V‖ + ‖V'‖) < ‖F * V' - F' * V‖) :
    R < ‖F + w * V‖ ∨ R < ‖F' + w * V'‖ := by
  by_contra! hh
  have h₀ : F * V' - F' * V = (F + w * V) * V' - (F' + w * V') * V := by ring
  have h₁ := norm_sub_le ((F + w * V) * V') ((F' + w * V') * V)
  rw [norm_mul, norm_mul, ← h₀] at h₁
  have hx := mul_le_mul_of_nonneg_right hh.1 (norm_nonneg V')
  have hy := mul_le_mul_of_nonneg_right hh.2 (norm_nonneg V)
  rw [mul_add] at h
  linarith

/-- The rational half-angle parametrization of the unit circle. -/
noncomputable def cayley (t : ℝ) : ℂ := ⟨(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)⟩

theorem norm_cayley (t : ℝ) : ‖cayley t‖ = 1 := by
  have hp : 0 < (1 + t ^ 2) := by positivity
  have he : ‖cayley t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [cayley]
    field_simp
    ring
  nlinarith only [he, norm_nonneg (cayley t)]

private def cayleyBox (a : I) : Z :=
  let b := isq a
  let d := iinv (iadd (rat 1) b)
  ⟨imul (isub (rat 1) b) d, imul (imul (rat 2) a) d⟩

private theorem sq_lower_nonneg (a : I) : 0 ≤ (isq a).lower := by
  unfold isq Interval.sq
  dsimp
  split
  · norm_num [scale]
  · apply Int.ediv_nonneg _ scale_pos.le
    exact le_min (sq_nonneg _) (sq_nonneg _)

private theorem cayleyBox_encloses {a : I} {x : ℝ} (hx : a.Encloses scale x) :
    (cayleyBox a).Encloses scale (cayley x) := by
  have h1 : (rat 1).Encloses scale (1 : ℝ) := by simpa using int_encloses 1
  have h2 : (rat 2).Encloses scale (2 : ℝ) := by simpa using int_encloses 2
  have hs := Interval.encloses_sq scale_pos hx
  have hd := Interval.encloses_add h1 hs
  have hp : 0 < (iadd (rat 1) (isq a)).lower := by
    change (0 : ℤ) < (rat 1).lower + (isq a).lower
    exact add_pos_of_pos_of_nonneg (by decide) (sq_lower_nonneg a)
  have hi := Interval.encloses_recip scale_pos hp hd
  simpa only [cayleyBox, cayley, ComplexInterval.Encloses, div_eq_mul_inv, Int.cast_ofNat] using
    And.intro (Interval.encloses_mul scale_pos (Interval.encloses_sub h1 hs) hi)
      (Interval.encloses_mul scale_pos (Interval.encloses_mul scale_pos h2 hx) hi)

private def rot : ℕ → Z → Z
  | 0, z => z
  | n+1, z => rot n ⟨z.im.neg, z.re⟩

private noncomputable def realRot : ℕ → ℂ → ℂ
  | 0, z => z
  | n+1, z => realRot n (Complex.I * z)

private theorem rot_encloses (n : ℕ) {a : Z} {z : ℂ} (hz : a.Encloses scale z) :
    (rot n a).Encloses scale (realRot n z) := by
  induction n generalizing a z with
  | zero => exact hz
  | succ n ih =>
    apply ih
    constructor
    · simpa [Complex.mul_re] using Interval.encloses_neg hz.2
    · simpa [Complex.mul_im] using hz.1

private theorem norm_realRot (n : ℕ) (z : ℂ) : ‖realRot n z‖ = ‖z‖ := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [realRot, ih, norm_mul]

private def root13 : I := ⟨15857382207660, 15857382207661⟩
private def realW : I := imul (isub root13 (rat 7)) (rat 1 4)
private def imagW : I := ⟨2326634636048, 2326634636052⟩
private def rootU : I := ⟨1795494969537, 1795494969540⟩
private def rootV : I := ⟨3109888511975, 3109888511976⟩

private theorem sqrt_bounds {a b : I} {x : ℝ} (h : a.Encloses scale x) (ha : 0 ≤ a.lower)
    (hb : 0 ≤ b.lower ∧ 0 ≤ b.upper) (hl : b.lower ^ 2 ≤ scale * a.lower)
    (hu : scale * a.upper ≤ b.upper ^ 2) : b.Encloses scale (Real.sqrt x) := by
  have hp : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have ha' : (0 : ℝ) ≤ a.lower := by exact_mod_cast ha
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right (ha'.trans h.1) hp
  have hs : ((scale : ℝ) * Real.sqrt x) ^ 2 = scale * (scale * x) := by
    rw [mul_pow, Real.sq_sqrt hx, pow_two, mul_assoc]
  have h₀ : (0 : ℝ) ≤ b.lower := by exact_mod_cast hb.1
  have h₁ : (0 : ℝ) ≤ b.upper := by exact_mod_cast hb.2
  have hl' : (b.lower : ℝ) ^ 2 ≤ scale * a.lower := by exact_mod_cast hl
  have hu' : (scale : ℝ) * a.upper ≤ b.upper ^ 2 := by exact_mod_cast hu
  constructor
  · apply (sq_le_sq₀ h₀ (by positivity)).mp
    rw [hs]
    exact hl'.trans (mul_le_mul_of_nonneg_left h.1 hp.le)
  · apply (sq_le_sq₀ (by positivity) h₁).mp
    rw [hs]
    exact (mul_le_mul_of_nonneg_left h.2 hp.le).trans hu'

private theorem root13_encloses : root13.Encloses scale (Real.sqrt 13) := by
  apply sqrt_bounds (a := rat 13)
  · simpa using int_encloses 13
  all_goals decide +kernel

private noncomputable def wRe : ℝ := (Real.sqrt 13 - 7) / 4

private theorem realW_encloses : realW.Encloses scale wRe := by
  unfold wRe
  rw [div_eq_mul_inv]
  have h : (rat 1 4).Encloses scale ((4 : ℝ)⁻¹) := by simpa [one_div] using rat_encloses 1 4 (by decide)
  exact Interval.encloses_mul scale_pos (Interval.encloses_sub root13_encloses (int_encloses 7)) h

private theorem imagW_encloses : imagW.Encloses scale (Real.sqrt (1 - wRe ^ 2)) :=
by
  apply sqrt_bounds
    (Interval.encloses_sub (show (rat 1).Encloses scale (1 : ℝ) by simpa using int_encloses 1)
      (Interval.encloses_sq scale_pos realW_encloses))
  all_goals decide +kernel

private theorem rootU_encloses : rootU.Encloses scale (Real.sqrt (1 / 6)) :=
by
  apply sqrt_bounds (a := rat 1 6)
  · simpa using rat_encloses 1 6 (by decide)
  all_goals decide +kernel

private theorem rootV_encloses : rootV.Encloses scale (Real.sqrt (1 / 2)) :=
by
  apply sqrt_bounds (a := rat 1 2)
  · simpa using rat_encloses 1 2 (by decide)
  all_goals decide +kernel

private def root3 : I := ⟨7617640011283, 7617640011284⟩
private def thirdRootImag : I := imul root3 (rat 1 2)

private theorem thirdRootImag_encloses : thirdRootImag.Encloses scale (Real.sqrt 3 / 2) := by
  rw [div_eq_mul_inv]
  have h : (rat 1 2).Encloses scale ((2 : ℝ)⁻¹) := by simpa [one_div] using rat_encloses 1 2 (by decide)
  apply Interval.encloses_mul scale_pos _ h
  apply sqrt_bounds (a := rat 3)
  · simpa using int_encloses 3
  all_goals decide +kernel

private def pointBox (k : ℕ) : Z := rot (k / 4) (cayleyBox (rat (Int.ofNat (k % 4)) 4))
private noncomputable def point (k : ℕ) : ℂ := realRot (k / 4) (cayley ((k % 4 : ℕ) / 4))

private theorem pointBox_encloses (k : ℕ) : (pointBox k).Encloses scale (point k) :=
  rot_encloses _ (cayleyBox_encloses (rat_encloses _ _ (by decide)))

private def probeZ (n : ℕ) (j : Fin 3) : Z :=
  if n = 0 then
    if j = 0 then c (rat 1)
    else ⟨rat (-1) 2, if j = 1 then thirdRootImag else thirdRootImag.neg⟩
  else if n < 7 then
    if j.val = (n - 1) / 2 then ⟨realW, if n % 2 = 1 then imagW.neg else imagW⟩
    else c (rat 1)
  else if j = 0 then c (rat 1)
  else if j = 1 then pointBox ((n - 7) / 16)
  else pointBox ((n - 7) % 16)

/-- Cube-root point, six symmetric norming points, then the product Cayley grid. -/
noncomputable def probe (n : ℕ) (j : Fin 3) : ℂ :=
  if n = 0 then
    if j = 0 then 1
    else ⟨-1 / 2, if j = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)⟩
  else if n < 7 then
    if j.val = (n - 1) / 2 then
      ⟨wRe, if n % 2 = 1 then -(Real.sqrt (1 - wRe ^ 2)) else Real.sqrt (1 - wRe ^ 2)⟩
    else 1
  else if j = 0 then 1
  else if j = 1 then point ((n - 7) / 16)
  else point ((n - 7) % 16)

private theorem probeZ_encloses (n : ℕ) (j : Fin 3) : (probeZ n j).Encloses scale (probe n j) := by
  unfold probeZ probe
  split <;> rename_i h
  · split
    · simpa using c_encloses (int_encloses 1)
    · split
      · exact ⟨by simpa using rat_encloses (-1) 2 (by decide), thirdRootImag_encloses⟩
      · exact ⟨by simpa using rat_encloses (-1) 2 (by decide), Interval.encloses_neg thirdRootImag_encloses⟩
  · split
    · split
      · split
        · exact ⟨realW_encloses, Interval.encloses_neg imagW_encloses⟩
        · exact ⟨realW_encloses, imagW_encloses⟩
      · simpa using c_encloses (int_encloses 1)
    · split
      · simpa using c_encloses (int_encloses 1)
      · split <;> exact pointBox_encloses _

private theorem norm_mk_of_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ‖(⟨x,y⟩ : ℂ)‖ = 1 := by
  have he : ‖(⟨x,y⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa only [pow_two] using h
  nlinarith only [he, norm_nonneg (⟨x,y⟩ : ℂ)]

theorem probe_mem_torus (n : ℕ) : probe n ∈ Torus 3 := by
  intro j
  unfold probe
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw1 : -1 ≤ wRe := by unfold wRe; linarith [sqrtThirteen_bounds.1]
  have hw2 : wRe ≤ 1 := by unfold wRe; linarith [sqrtThirteen_bounds.2]
  have hW : (Real.sqrt (1 - wRe ^ 2)) ^ 2 = 1 - wRe ^ 2 := by
    apply Real.sq_sqrt
    have hab := abs_le.mpr ⟨hw1, hw2⟩
    have hs := (sq_le_sq₀ (abs_nonneg wRe) (by norm_num : (0 : ℝ) ≤ 1)).mpr hab
    rw [sq_abs] at hs
    linarith
  split
  · split
    · exact norm_one
    · split <;> apply norm_mk_of_sq <;> nlinarith only [h3]
  · split
    · split
      · split <;> apply norm_mk_of_sq <;> nlinarith only [hW]
      · exact norm_one
    · split
      · exact norm_one
      · split <;> simp [point, norm_realRot, norm_cayley]

private structure SampleI where
  u : Z
  v : Z
  V : Z
  vNorm : I

private def sampleI (n : ℕ) : SampleI :=
  let z := probeZ n
  let total := zadd (z 0) (zadd (z 1) (z 2))
  ⟨zscale rootU (zsub (zscale (rat 2) (z 0)) (zadd (z 1) (z 2))),
    zscale rootV (zsub (z 1) (z 2)),
    zscale (rat 1 9) (zsq total),
    imul (rat 1 9) (znorm2 total)⟩

private noncomputable def U (z : Fin 3 → ℂ) : ℂ :=
  (Real.sqrt (1 / 6) : ℂ) * (2 * z 0 - (z 1 + z 2))
private noncomputable def V₁ (z : Fin 3 → ℂ) : ℂ :=
  (Real.sqrt (1 / 2) : ℂ) * (z 1 - z 2)
/-- The coefficient multiplying the free balanced-plane parameter. -/
noncomputable def V (z : Fin 3 → ℂ) : ℂ := (1 / 9 : ℂ) * (z 0 + (z 1 + z 2)) ^ 2

/-- The two leading terms, with the two real arguments equal to the tangents of
the half angles. -/
noncomputable def F (r h : ℝ) (z : Fin 3 → ℂ) : ℂ :=
  let a := cayley r
  let x := (a.re : ℂ) * U z + (a.im : ℂ) * V₁ z
  let y := -((a.im : ℂ) * U z) + (a.re : ℂ) * V₁ z
  (1 / 3 : ℂ) * (x ^ 2 + (cayley h) ^ 2 * y ^ 2)

private def fBox (b : Box 2) (s : SampleI) : Z :=
  let a := cayleyBox (b 0)
  let w := zsq (cayleyBox (b 1))
  let x := zadd (zscale a.re s.u) (zscale a.im s.v)
  let y := zadd (zneg (zscale a.im s.u)) (zscale a.re s.v)
  zscale (rat 1 3) (zadd (zsq x) (zmul w (zsq y)))

private theorem zsub_encloses {a b : Z} {x y : ℂ} (hx : a.Encloses scale x)
    (hy : b.Encloses scale y) : (zsub a b).Encloses scale (x - y) := by
  simpa only [zsub, sub_eq_add_neg] using
    ComplexInterval.encloses_add hx (ComplexInterval.encloses_neg hy)

private theorem zsq_encloses {a : Z} {x : ℂ} (hx : a.Encloses scale x) :
    (zsq a).Encloses scale (x ^ 2) := by
  simpa only [pow_two] using ComplexInterval.encloses_mul scale_pos hx hx

private theorem sampleI_encloses (n : ℕ) :
    (sampleI n).u.Encloses scale (U (probe n)) ∧
    (sampleI n).v.Encloses scale (V₁ (probe n)) ∧
    (sampleI n).V.Encloses scale (V (probe n)) ∧
    (sampleI n).vNorm.Encloses scale ‖V (probe n)‖ := by
  have q := probeZ_encloses n
  exact ⟨zscale_encloses rootU_encloses
      (zsub_encloses (by simpa using zscale_encloses (int_encloses 2) (q 0))
        (ComplexInterval.encloses_add (q 1) (q 2))),
    zscale_encloses rootV_encloses (zsub_encloses (q 1) (q 2)),
    by
      simpa [V] using zscale_encloses (rat_encloses 1 9 (by decide))
        (zsq_encloses (ComplexInterval.encloses_add (q 0) (ComplexInterval.encloses_add (q 1) (q 2)))),
    by
      have h : ‖(1 / 9 : ℂ)‖ = 1 / 9 := by norm_num [norm_div]
      rw [V, norm_mul, h, norm_pow, Complex.sq_norm]
      exact Interval.encloses_mul scale_pos (by simpa using rat_encloses 1 9 (by decide))
        (ComplexInterval.encloses_normSq scale_pos
          (ComplexInterval.encloses_add (q 0) (ComplexInterval.encloses_add (q 1) (q 2))))⟩

private theorem fBox_encloses {b : Box 2} {x : Fin 2 → ℝ} (hx : b.Encloses scale x) (n : ℕ) :
    (fBox b (sampleI n)).Encloses scale (F (x 0) (x 1) (probe n)) := by
  obtain ⟨hu,hv,_⟩ := sampleI_encloses n
  have ha := cayleyBox_encloses (hx 0)
  have hw := zsq_encloses (cayleyBox_encloses (hx 1))
  have hX := ComplexInterval.encloses_add (zscale_encloses ha.1 hu) (zscale_encloses ha.2 hv)
  have hY := ComplexInterval.encloses_add (ComplexInterval.encloses_neg (zscale_encloses ha.2 hu))
    (zscale_encloses ha.1 hv)
  simpa [F] using zscale_encloses (rat_encloses 1 3 (by decide))
    (ComplexInterval.encloses_add (zsq_encloses hX)
      (ComplexInterval.encloses_mul scale_pos hw (zsq_encloses hY)))

private def rhoI : I := ⟨3571811705184, 3571811705219⟩

private theorem rhoI_encloses : rhoI.Encloses scale rho := by
  have ha := Interval.encloses_add (int_encloses 35)
    (Interval.encloses_mul scale_pos (int_encloses 13) root13_encloses)
  have hp : 0 < (iadd (rat 35) (imul (rat 13) root13)).lower := by decide +kernel
  have hb := Interval.encloses_recip scale_pos hp ha
  have hc' : rhoI.Encloses scale (Real.sqrt (54 * (35 + 13 * Real.sqrt 13)⁻¹)) := by
    apply sqrt_bounds (a := imul (rat 54) (iinv (iadd (rat 35) (imul (rat 13) root13))))
    · simpa using Interval.encloses_mul scale_pos (int_encloses 54) hb
    all_goals decide +kernel
  have hd : (54 : ℝ) * (35 + 13 * Real.sqrt 13)⁻¹ = ((35 + 13 * Real.sqrt 13) / 54)⁻¹ := by
    simp [div_eq_mul_inv]
  rw [hd, Real.sqrt_inv] at hc'
  simpa [rho, gamma, one_div] using hc'

/-- A hint is either a singleton probe or a pair of probe indices. -/
inductive Hint where
  | single (i : ℕ)
  | pair (i j : ℕ)

def acceptable (b : Box 2) : Hint → Bool
  | .single i =>
    let s := sampleI i
    decide ((isq (iadd rhoI s.vNorm)).upper < (znorm2 (fBox b s)).lower)
  | .pair i j =>
    let s := sampleI i
    let t := sampleI j
    let L := znorm2 (zsub (zmul (fBox b s) t.V) (zmul (fBox b t) s.V))
    let R := isq (imul rhoI (iadd s.vNorm t.vNorm))
    decide (R.upper < L.lower)

/-- The affine balanced-plane norm exceeds the threshold at a torus point. -/
def Excluded (x : Fin 2 → ℝ) : Prop :=
  ∀ w : ℂ, ‖w‖ ≤ 1 →
    ∃ z : Torus 3, rho < ‖F (x 0) (x 1) z.val + w * V z.val‖

theorem acceptable_sound {b : Box 2} {u : Hint} (h : acceptable b u = true)
    {x : Fin 2 → ℝ} (hx : b.Encloses scale x) : Excluded x := by
  intro w hw
  cases u with
  | single i =>
    have h' := of_decide_eq_true h
    have hi := fBox_encloses hx i
    have hv := (sampleI_encloses i).2.2.2
    have hR := Interval.encloses_sq scale_pos (Interval.encloses_add rhoI_encloses hv)
    have hL := ComplexInterval.encloses_normSq scale_pos hi
    have hb := exact_lt hR hL h'
    rw [← Complex.sq_norm] at hb
    have hrho : 0 ≤ rho := by linarith only [rho_bounds.1]
    have hp := (sq_lt_sq₀ (add_nonneg hrho (norm_nonneg _)) (norm_nonneg _)).mp hb
    exact ⟨⟨probe i, probe_mem_torus i⟩, single_probe hw hp⟩
  | pair i j =>
    have h' := of_decide_eq_true h
    have hi := fBox_encloses hx i
    have hj := fBox_encloses hx j
    have hVi := (sampleI_encloses i).2.2.1
    have hVj := (sampleI_encloses j).2.2.1
    have hL := ComplexInterval.encloses_normSq scale_pos
      (zsub_encloses (ComplexInterval.encloses_mul scale_pos hi hVj)
        (ComplexInterval.encloses_mul scale_pos hj hVi))
    have hR := Interval.encloses_sq scale_pos (Interval.encloses_mul scale_pos rhoI_encloses
      (Interval.encloses_add (sampleI_encloses i).2.2.2 (sampleI_encloses j).2.2.2))
    have hb := exact_lt hR hL h'
    rw [← Complex.sq_norm] at hb
    have hrho : 0 ≤ rho := by linarith only [rho_bounds.1]
    have hp := (sq_lt_sq₀ (mul_nonneg hrho (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (norm_nonneg _)).mp hb
    rcases two_probe (w := w) hp with h | h
    · exact ⟨⟨probe i, probe_mem_torus i⟩, h⟩
    · exact ⟨⟨probe j, probe_mem_torus j⟩, h⟩

def initialBox : Box 2 :=
  ![⟨0, 9 * (scale / 32)⟩, ⟨scale / 16, 9 * (scale / 16)⟩]

def initialBox_encloses {x : Fin 2 → ℝ}
    (h0 : 0 ≤ x 0) (h1 : x 0 ≤ 9 / 32) (h2 : 1 / 16 ≤ x 1) (h3 : x 1 ≤ 9 / 16) :
    initialBox.Encloses scale x := by
  intro i
  fin_cases i
  · constructor <;> norm_num [initialBox, scale, Interval.Encloses] <;> linarith
  · constructor <;> norm_num [initialBox, scale, Interval.Encloses] <;> linarith

def axis (depth : ℕ) : Fin 2 := if depth % 2 = 0 then 0 else 1

def child (depth : ℕ) (b : Box 2) (right : Bool) : Box 2 :=
  let i := axis depth
  let e := b i
  let m := (e.lower + e.upper) / 2
  Function.update b i (if right then ⟨m, e.upper⟩ else ⟨e.lower, m⟩)

theorem children_cover (depth : ℕ) {b : Box 2} {x : Fin 2 → ℝ} (hx : b.Encloses scale x) :
    (child depth b false).Encloses scale x ∨ (child depth b true).Encloses scale x := by
  let i := axis depth
  let m := ((b i).lower + (b i).upper) / 2
  rcases Interval.encloses_split m (hx i) with hl | hr
  · left
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa [child, ← show i = axis depth from rfl, m] using hl
    · simpa [child, ← show i = axis depth from rfl, Function.update_of_ne hj] using hx j
  · right
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa [child, ← show i = axis depth from rfl, m] using hr
    · simpa [child, ← show i = axis depth from rfl, Function.update_of_ne hj] using hx j

inductive Tree where
  | leaf (u : Hint)
  | split (l r : Tree)

def Tree.check : Tree → ℕ → Box 2 → Bool
  | .leaf u, _, b => acceptable b u
  | .split l r, d, b => l.check (d + 1) (child d b false) && r.check (d + 1) (child d b true)

theorem Tree.sound (t : Tree) {depth : ℕ} {b : Box 2} (h : t.check depth b = true)
    {x : Fin 2 → ℝ} (hx : b.Encloses scale x) : Excluded x := by
  induction t generalizing depth b with
  | leaf u => exact acceptable_sound h hx
  | split l r ihₗ ihᵣ =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    rcases children_cover depth hx with hxl | hxr
    · exact ihₗ hl hxl
    · exact ihᵣ hr hxr

/-- Follow the least significant bit first for the uniform pre-split. -/
def prefixBox : ℕ → ℕ → ℕ → Box 2 → Box 2
  | 0, _, _, b => b
  | n + 1, d, i, b => prefixBox n (d + 1) (i / 2) (child d b (i % 2 = 1))

theorem prefixes_cover (n d : ℕ) {b : Box 2} {x : Fin 2 → ℝ} (hx : b.Encloses scale x) :
    ∃ i : Fin (2 ^ n), (prefixBox n d i.val b).Encloses scale x := by
  induction n generalizing d b with
  | zero => exact ⟨⟨0, by decide⟩, hx⟩
  | succ n ih =>
    rcases children_cover d hx with hl | hr
    · obtain ⟨i, hi⟩ := ih (d + 1) hl
      refine ⟨⟨2 * i.val, by have h := i.isLt; rw [pow_succ]; omega⟩, ?_⟩
      simpa [prefixBox] using hi
    · obtain ⟨i, hi⟩ := ih (d + 1) hr
      refine ⟨⟨2 * i.val + 1, by have h := i.isLt; rw [pow_succ]; omega⟩, ?_⟩
      have hh : (2 * i.val + 1) / 2 = i.val := by omega
      simpa [prefixBox, hh] using hi

/-- Soundness of the composite certificate with six compulsory subdivisions. -/
theorem check_all (t : Fin 64 → Tree)
    (ht : ∀ i, (t i).check 6 (prefixBox 6 0 i.val initialBox) = true)
    {x : Fin 2 → ℝ} (hx : initialBox.Encloses scale x) : Excluded x := by
  obtain ⟨i, hi⟩ := prefixes_cover 6 0 hx
  exact (t i).sound (ht i) hi

end Tridisk.Certificates.BalancedPlane

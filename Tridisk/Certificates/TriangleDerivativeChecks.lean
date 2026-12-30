import Tridisk.Certificates.IntervalJets
import Tridisk.Certificates.IntervalBoxes

/-! Appendix A.2 uses fixed-scale interval jets on dyadic subdivisions.
A box is accepted only after a strict endpoint test. An unsuccessful
division or an exhausted depth returns failure. -/

namespace Tridisk.Certificates.TriangleDerivativeChecks

def scale : ℤ := 2 ^ 45

private def rat (n : ℤ) (d : ℤ := 1) : Interval := Interval.encloseRational scale n d

private def c (n : ℤ) : IntervalJet := IntervalJet.constant (rat n)

private def m := IntervalJet.mul scale

private def add := IntervalJet.add

private def sub (a b : IntervalJet) : IntervalJet := add a (IntervalJet.neg b)

private def quot (a b : IntervalJet) : Option IntervalJet :=
  if 0 < b.value.lower then some (m a (IntervalJet.recip scale b)) else none

private def rootThirteen : Interval := ⟨126859057661287, 126859057661288⟩
private def k : Interval := Interval.mul scale (rootThirteen.sub (rat 3)) (rat 1 4)
private def twoK : Interval := Interval.mul scale (rat 2) k
private def ℓ : Interval := ⟨18613077088396, 18613077088401⟩
private def β : Interval := (rat 4).add (Interval.mul scale (rat 2) rootThirteen)

private theorem scale_pos : 0 < scale := by decide

private theorem sqrt_enclosure {I J : Interval} {x : ℝ}
    (hI : I.Encloses scale x) (hn : 0 ≤ I.lower) (hJ : 0 ≤ J.lower ∧ 0 ≤ J.upper)
    (hlo : J.lower ^ 2 ≤ scale * I.lower) (hhi : scale * I.upper ≤ J.upper ^ 2) :
    J.Encloses scale (Real.sqrt x) := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have h₀ : (0 : ℝ) ≤ I.lower := by exact_mod_cast hn
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right (h₀.trans hI.1) hs
  have he : ((scale : ℝ) * Real.sqrt x) ^ 2 = scale * (scale * x) := by
    rw [mul_pow, Real.sq_sqrt hx, pow_two, mul_assoc]
  have h₁ : (0 : ℝ) ≤ J.lower := by exact_mod_cast hJ.1
  have h₂ : (0 : ℝ) ≤ J.upper := by exact_mod_cast hJ.2
  have hl : ((J.lower : ℝ) ^ 2) ≤ scale * I.lower := by exact_mod_cast hlo
  have hu : (scale : ℝ) * I.upper ≤ (J.upper : ℝ) ^ 2 := by exact_mod_cast hhi
  refine ⟨(sq_le_sq₀ h₁ (by positivity)).mp ?_, (sq_le_sq₀ (by positivity) h₂).mp ?_⟩
  · rw [he]
    exact hl.trans (mul_le_mul_of_nonneg_left hI.1 hs.le)
  · rw [he]
    exact (mul_le_mul_of_nonneg_left hI.2 hs.le).trans hu

private theorem rootThirteen_encloses : rootThirteen.Encloses scale (Real.sqrt 13) := by
  apply sqrt_enclosure (I := rat 13)
  · simpa [rat] using Interval.encloses_rational scale 13 1 (by decide)
  all_goals decide +kernel

private theorem k_encloses : k.Encloses scale ((Real.sqrt 13 - 3) / 4) := by
  rw [div_eq_mul_inv]
  apply Interval.encloses_mul scale_pos (Interval.encloses_sub rootThirteen_encloses ?_) <;>
    norm_num [rat, Interval.encloseRational, Interval.ceilDiv, Interval.Encloses, scale]

private theorem ell_encloses : ℓ.Encloses scale
    (Real.sqrt (2 * ((Real.sqrt 13 - 3) / 4) - ((Real.sqrt 13 - 3) / 4) ^ 2)) := by
  apply sqrt_enclosure (I := twoK.sub (Interval.sq scale k))
  · exact Interval.encloses_sub
      (Interval.encloses_mul scale_pos (by
        simpa [rat] using Interval.encloses_rational scale 2 1 (by decide)) k_encloses)
      (Interval.encloses_sq scale_pos k_encloses)
  all_goals decide +kernel

private def F (h a d : IntervalJet) : Option IntervalJet := do
  let R := sub (c 1) (m h h)
  let j := add d (m a h)
  let v ← quot j R
  let D := add (add (m h h) (m (m (IntervalJet.constant twoK) h) a))
    (m (m (IntervalJet.constant twoK) a) a)
  let B := sub (add h (m (IntervalJet.constant k) a))
    (m (m (IntervalJet.constant k) v) (add h (m (c 2) a)))
  let numerator := m (m (IntervalJet.constant (Interval.mul scale (rat 2) ℓ)) (add a (m h d))) B
  let t ← quot numerator D
  let w ← quot (m j j) R
  return sub t (m (IntervalJet.constant twoK) (sub (sub d (m a a)) w))

private def G (x e : IntervalJet) : Option IntervalJet := do
  let M ← quot (sub (c 1) e) (c 3)
  let δ ← quot e (c 32)
  let d := sub (sub (add (IntervalJet.constant (rat 1 3)) δ) (m (IntervalJet.constant β) x))
    (m (m (c 128) x) x)
  F (sub M (m (c 2) x)) (add M x) d

/-- Interpret the same expression in exact real jets. -/
noncomputable def realF (h a d : TwoJet ℝ) : TwoJet ℝ :=
  let k' := (Real.sqrt 13 - 3) / 4
  let ℓ' := Real.sqrt (2 * k' - k' ^ 2)
  let R := (TwoJet.const ((1 : ℤ) : ℝ)).add ((h.mul h).neg)
  let j := d.add (a.mul h)
  let v := j.mul R.recip
  let b := TwoJet.const (2 * k')
  let D := ((h.mul h).add ((b.mul h).mul a)).add ((b.mul a).mul a)
  let B := (h.add ((TwoJet.const k').mul a)).add
    ((((TwoJet.const k').mul v).mul (h.add ((TwoJet.const ((2 : ℤ) : ℝ)).mul a))).neg)
  let t := (((TwoJet.const (2 * ℓ')).mul (a.add (h.mul d))).mul B).mul D.recip
  let w := (j.mul j).mul R.recip
  t.add ((b.mul ((d.add (a.mul a).neg).add w.neg)).neg)

theorem realF_valid {h a d : ℝ → ℝ → TwoJet ℝ} {x y : ℝ}
    (hh : TwoJet.ValidAt h x y) (ha : TwoJet.ValidAt a x y) (hd : TwoJet.ValidAt d x y)
    (hR : 1 - (h x y).value ^ 2 ≠ 0)
    (hD : let k' := (Real.sqrt 13 - 3) / 4
      (h x y).value ^ 2 + 2 * k' * (h x y).value * (a x y).value +
        2 * k' * (a x y).value ^ 2 ≠ 0) :
    TwoJet.ValidAt (fun u v => realF (h u v) (a u v) (d u v)) x y := by
  let k' := (Real.sqrt 13 - 3) / 4
  let ℓ' := Real.sqrt (2 * k' - k' ^ 2)
  have hc (c : ℝ) := TwoJet.validAt_const c x y
  have hR' := (hc ((1 : ℤ) : ℝ)).add (hh.mul hh).neg
  have hRiv := hR'.recip (by
    simpa [TwoJet.add, TwoJet.const, TwoJet.neg, TwoJet.mul, pow_two, sub_eq_add_neg] using hR)
  have hj := hd.add (ha.mul hh)
  have hv := hj.mul hRiv
  have hb := hc (2 * k')
  have hD' := ((hh.mul hh).add ((hb.mul hh).mul ha)).add ((hb.mul ha).mul ha)
  have hDiv := hD'.recip (by
    simpa [TwoJet.add, TwoJet.const, TwoJet.mul, pow_two, k', ← mul_assoc] using hD)
  have hB := (hh.add ((hc k').mul ha)).add
    ((((hc k').mul hv).mul (hh.add ((hc ((2 : ℤ) : ℝ)).mul ha))).neg)
  have ht := (((hc (2 * ℓ')).mul (ha.add (hh.mul hd))).mul hB).mul hDiv
  have hw := (hj.mul hj).mul hRiv
  exact ht.add ((hb.mul ((hd.add (ha.mul ha).neg).add hw.neg)).neg)

private theorem rat_encloses (n : ℤ) : (rat n).Encloses scale (n : ℝ) := by
  simpa [rat] using Interval.encloses_rational scale n 1 (by decide)

private theorem c_encloses (n : ℤ) : (c n).Encloses scale (TwoJet.const (n : ℝ)) :=
  IntervalJet.encloses_constant (rat_encloses n)

private theorem add_encloses {a b : IntervalJet} {u v : TwoJet ℝ}
    (ha : a.Encloses scale u) (hb : b.Encloses scale v) :
    (add a b).Encloses scale (u.add v) := IntervalJet.encloses_add ha hb

private theorem sub_encloses {a b : IntervalJet} {u v : TwoJet ℝ}
    (ha : a.Encloses scale u) (hb : b.Encloses scale v) :
    (sub a b).Encloses scale (u.add v.neg) :=
  IntervalJet.encloses_add ha (IntervalJet.encloses_neg hb)

private theorem m_encloses {a b : IntervalJet} {u v : TwoJet ℝ}
    (ha : a.Encloses scale u) (hb : b.Encloses scale v) :
    (m a b).Encloses scale (u.mul v) := IntervalJet.encloses_mul scale_pos ha hb

private theorem quot_encloses {a b r : IntervalJet} {u v : TwoJet ℝ}
    (ha : a.Encloses scale u) (hb : b.Encloses scale v) (h : quot a b = some r) :
    r.Encloses scale (u.mul v.recip) ∧ 0 < v.value := by
  by_cases hp : 0 < b.value.lower
  · have he : m a (IntervalJet.recip scale b) = r := by simpa [quot, hp] using h
    subst r
    have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
    have hp' : (0 : ℝ) < b.value.lower := by exact_mod_cast hp
    exact ⟨m_encloses ha (IntervalJet.encloses_recip scale_pos hp hb),
      pos_of_mul_pos_right (hp'.trans_le hb.1.1) hs.le⟩
  · simp [quot, hp] at h

private theorem F_encloses {h a d q : IntervalJet} {H A D : TwoJet ℝ}
    (hh : h.Encloses scale H) (ha : a.Encloses scale A) (hd : d.Encloses scale D)
    (hq : F h a d = some q) : q.Encloses scale (realF H A D) := by
  let R := sub (c 1) (m h h)
  let j := add d (m a h)
  let k' := (Real.sqrt 13 - 3) / 4
  let ℓ' := Real.sqrt (2 * k' - k' ^ 2)
  have hR : R.Encloses scale ((TwoJet.const ((1 : ℤ) : ℝ)).add (H.mul H).neg) :=
    sub_encloses (c_encloses 1) (m_encloses hh hh)
  have hj : j.Encloses scale (D.add (A.mul H)) := add_encloses hd (m_encloses ha hh)
  have hk := IntervalJet.encloses_constant k_encloses
  have hb : (IntervalJet.constant twoK).Encloses scale (TwoJet.const (2 * k')) :=
    IntervalJet.encloses_constant (Interval.encloses_mul scale_pos (rat_encloses 2) k_encloses)
  have hℓ : (IntervalJet.constant (Interval.mul scale (rat 2) ℓ)).Encloses scale
      (TwoJet.const (2 * ℓ')) :=
    IntervalJet.encloses_constant (Interval.encloses_mul scale_pos (rat_encloses 2) ell_encloses)
  cases hv : quot j R with
  | none => simp [F, ← show j = add d (m a h) from rfl, ← show R = sub (c 1) (m h h) from rfl, hv] at hq
  | some v =>
    have hV := (quot_encloses hj hR hv).1
    let b := IntervalJet.constant twoK
    let denom := add (add (m h h) (m (m b h) a)) (m (m b a) a)
    let B := sub (add h (m (IntervalJet.constant k) a))
      (m (m (IntervalJet.constant k) v) (add h (m (c 2) a)))
    let numerator := m (m (IntervalJet.constant (Interval.mul scale (rat 2) ℓ)) (add a (m h d))) B
    have hD := add_encloses (add_encloses (m_encloses hh hh) (m_encloses (m_encloses hb hh) ha))
      (m_encloses (m_encloses hb ha) ha)
    have hB := sub_encloses (add_encloses hh (m_encloses hk ha))
      (m_encloses (m_encloses hk hV) (add_encloses hh (m_encloses (c_encloses 2) ha)))
    have hN := m_encloses (m_encloses hℓ (add_encloses ha (m_encloses hh hd))) hB
    have hform : (do
        let t ← quot numerator denom
        let w ← quot (m j j) R
        return sub t (m b (sub (sub d (m a a)) w))) = some q := by
      unfold F at hq
      change (do
        let v ← quot j R
        let D' := denom
        let B' := sub (add h (m (IntervalJet.constant k) a))
          (m (m (IntervalJet.constant k) v) (add h (m (c 2) a)))
        let t ← quot (m (m (IntervalJet.constant (Interval.mul scale (rat 2) ℓ))
          (add a (m h d))) B') D'
        let w ← quot (m j j) R
        return sub t (m b (sub (sub d (m a a)) w))) = some q at hq
      simpa [hv, numerator, B] using hq
    cases ht : quot numerator denom with
    | none => simp [ht] at hform
    | some t =>
      cases hw : quot (m j j) R with
      | none => simp [ht, hw] at hform
      | some w =>
        have eq : sub t (m b (sub (sub d (m a a)) w)) = q := by simpa [ht, hw] using hform
        subst q
        exact sub_encloses (quot_encloses hN hD ht).1
          (m_encloses hb (sub_encloses (sub_encloses hd (m_encloses ha ha))
            (quot_encloses (m_encloses hj hj) hR hw).1))

noncomputable def realG (x e : TwoJet ℝ) : TwoJet ℝ :=
  let M := ((TwoJet.const ((1 : ℤ) : ℝ)).add e.neg).mul (TwoJet.const ((3 : ℤ) : ℝ)).recip
  let δ := e.mul (TwoJet.const ((32 : ℤ) : ℝ)).recip
  let d := (((TwoJet.const (1 / 3)).add δ).add
    (((TwoJet.const (4 + 2 * Real.sqrt 13)).mul x).neg)).add
      ((((TwoJet.const ((128 : ℤ) : ℝ)).mul x).mul x).neg)
  realF (M.add (((TwoJet.const ((2 : ℤ) : ℝ)).mul x).neg)) (M.add x) d

private theorem G_encloses {x e q : IntervalJet} {X E : TwoJet ℝ}
    (hx : x.Encloses scale X) (he : e.Encloses scale E)
    (hq : G x e = some q) : q.Encloses scale (realG X E) := by
  let b := sub (c 1) e
  let b' := IntervalJet.constant (rat 1 3)
  let B := IntervalJet.constant β
  have hb := sub_encloses (c_encloses 1) he
  have hb' : b'.Encloses scale (TwoJet.const (1 / 3)) :=
    IntervalJet.encloses_constant (by simpa [rat] using (Interval.encloses_rational scale 1 3 (by decide)))
  have hB : B.Encloses scale (TwoJet.const (4 + 2 * Real.sqrt 13)) :=
    IntervalJet.encloses_constant (Interval.encloses_add (rat_encloses 4)
      (Interval.encloses_mul scale_pos (rat_encloses 2) rootThirteen_encloses))
  change (do
    let M ← quot b (c 3)
    let δ ← quot e (c 32)
    let d := sub (sub (add b' δ) (m B x)) (m (m (c 128) x) x)
    F (sub M (m (c 2) x)) (add M x) d) = some q at hq
  cases hM : quot b (c 3) with
  | none => simp [hM] at hq
  | some M =>
    cases hδ : quot e (c 32) with
    | none => simp [hM, hδ] at hq
    | some δ =>
      have hM' := (quot_encloses hb (c_encloses 3) hM).1
      have hδ' := (quot_encloses he (c_encloses 32) hδ).1
      exact F_encloses (sub_encloses hM' (m_encloses (c_encloses 2) hx)) (add_encloses hM' hx)
        (sub_encloses (sub_encloses (add_encloses hb' hδ') (m_encloses hB hx))
          (m_encloses (m_encloses (c_encloses 128) hx) hx))
        (by simpa [hM, hδ] using hq)

inductive Test
  | monotonicity
  | broadCurvature
  | innerCurvature
  | epsilonSlope
  | mixedCurvature
  deriving DecidableEq

private def testedJet (t : Test) (B : Box 3) : Option IntervalJet :=
  let x := IntervalJet.variableX scale (B 0)
  match t with
  | .monotonicity => F x (IntervalJet.constant (B 1)) (IntervalJet.variableY scale (B 2))
  | _ => G x (IntervalJet.variableY scale (B 1))

private def passes (t : Test) (j : IntervalJet) : Bool :=
  match t with
  | .monotonicity => decide (j.dx.upper < 0 ∧ 0 < j.dy.lower)
  | .broadCurvature => decide (18 * scale < j.dxx.lower)
  | .innerCurvature => decide (50 * scale < j.dxx.lower)
  | .epsilonSlope => decide ((rat 3 1000).upper < j.dy.lower)
  | .mixedCurvature => decide (-2 * scale < j.dxy.lower ∧ j.dxy.upper < 2 * scale)

def accept (t : Test) (B : Box 3) : Bool :=
  (testedJet t B).any (passes t)

/-- Exact real jet associated to the inputs of each of the five tests. -/
noncomputable def realJet (t : Test) (x : Fin 3 → ℝ) : TwoJet ℝ :=
  let xJet : TwoJet ℝ := ⟨x 0, 1, 0, 0, 0, 0⟩
  match t with
  | .monotonicity => realF xJet (TwoJet.const (x 1)) ⟨x 2, 0, 1, 0, 0, 0⟩
  | _ => realG xJet ⟨x 1, 0, 1, 0, 0, 0⟩

/-- The exact real inequalities encoded by the strict endpoint tests. -/
def JetBounds (t : Test) (j : TwoJet ℝ) : Prop :=
  match t with
  | .monotonicity => j.dx < 0 ∧ 0 < j.dy
  | .broadCurvature => 18 < j.dxx
  | .innerCurvature => 50 < j.dxx
  | .epsilonSlope => 3 / 1000 < j.dy
  | .mixedCurvature => -2 < j.dxy ∧ j.dxy < 2

private theorem lower_positive {I : Interval} {x : ℝ}
    (h : I.Encloses scale x) (hp : 0 < I.lower) : 0 < x := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hp' : (0 : ℝ) < I.lower := by exact_mod_cast hp
  exact pos_of_mul_pos_right (hp'.trans_le h.1) hs.le

private theorem upper_negative {I : Interval} {x : ℝ}
    (h : I.Encloses scale x) (hp : I.upper < 0) : x < 0 := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hp' : (I.upper : ℝ) < 0 := by exact_mod_cast hp
  exact lt_of_mul_lt_mul_left (by simpa using h.2.trans_lt hp') hs.le

private theorem exact_lower {I J : Interval} {x y : ℝ}
    (h : I.Encloses scale x) (g : J.Encloses scale y) (hp : J.upper < I.lower) : y < x := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hp' : (J.upper : ℝ) < I.lower := by exact_mod_cast hp
  exact lt_of_mul_lt_mul_left (g.2.trans_lt (hp'.trans_le h.1)) hs.le

private theorem exact_upper {I J : Interval} {x y : ℝ}
    (h : I.Encloses scale x) (g : J.Encloses scale y) (hp : I.upper < J.lower) : x < y :=
  exact_lower g h hp

set_option maxHeartbeats 1000000 in
private theorem testedJet_encloses (t : Test) {B : Box 3} {x : Fin 3 → ℝ} {j : IntervalJet}
    (h : testedJet t B = some j) (hx : B.Encloses scale x) : j.Encloses scale (realJet t x) := by
  have hx' := IntervalJet.encloses_variableX (s := scale) (hx 0)
  have hy' := IntervalJet.encloses_variableY (s := scale) (hx 1)
  cases t
  case monotonicity =>
    exact F_encloses hx' (IntervalJet.encloses_constant (hx 1))
      (IntervalJet.encloses_variableY (hx 2)) h
  all_goals exact G_encloses hx' hy' h

set_option maxHeartbeats 1000000 in
private theorem passes_sound (t : Test) {j : IntervalJet} {z : TwoJet ℝ}
    (h : passes t j = true) (hj : j.Encloses scale z) : JetBounds t z := by
  have natR (n : ℤ) : (⟨n * scale, n * scale⟩ : Interval).Encloses scale (n : ℝ) := by
    simp [Interval.Encloses, mul_comm]
  cases t
  · have hb : j.dx.upper < 0 ∧ 0 < j.dy.lower := by simpa [passes] using h
    exact ⟨upper_negative hj.2.1 hb.1, lower_positive hj.2.2.1 hb.2⟩
  · have hb : 18 * scale < j.dxx.lower := by simpa [passes] using h
    simpa [JetBounds] using exact_lower hj.2.2.2.1 (natR 18) hb
  · have hb : 50 * scale < j.dxx.lower := by simpa [passes] using h
    simpa [JetBounds] using exact_lower hj.2.2.2.1 (natR 50) hb
  · have hb : (rat 3 1000).upper < j.dy.lower := by simpa [passes] using h
    exact exact_lower hj.2.2.1 (Interval.encloses_rational scale 3 1000 (by decide)) hb
  · have hb : -2 * scale < j.dxy.lower ∧ j.dxy.upper < 2 * scale := by simpa [passes] using h
    exact ⟨by simpa using exact_lower hj.2.2.2.2.1 (natR (-2)) hb.1,
      by simpa using exact_upper hj.2.2.2.2.1 (natR 2) hb.2⟩

theorem accept_sound (t : Test) {B : Box 3} {x : Fin 3 → ℝ}
    (h : accept t B = true) (hx : B.Encloses scale x) : JetBounds t (realJet t x) := by
  cases he : testedJet t B with
  | none => simp [accept, he] at h
  | some j => exact passes_sound t (by simpa [accept, he] using h) (testedJet_encloses t he hx)

private def input (l u d : ℤ) : Interval := ⟨(rat l d).lower, (rat u d).upper⟩

def initialBox : Test → Box 3
  | .monotonicity => ![input 321 358 1000, input 321 340 1000, input 221 468 1000]
  | .broadCurvature => ![input (-12) 6 1000, input 0 35 1000, rat 0]
  | .innerCurvature => ![input (-4) 4 1000, input 0 35 1000, rat 0]
  | .epsilonSlope | .mixedCurvature => ![rat 0, input 0 35 1000, rat 0]

private theorem input_encloses {l u b : ℤ} {x : ℝ} (hb : 0 < b)
    (hx : (l : ℝ) / b ≤ x ∧ x ≤ (u : ℝ) / b) :
    (input l u b).Encloses scale x := by
  have hs : (0 : ℝ) ≤ scale := by exact_mod_cast scale_pos.le
  exact ⟨(Interval.encloses_rational scale l b hb).1.trans (mul_le_mul_of_nonneg_left hx.1 hs),
    (mul_le_mul_of_nonneg_left hx.2 hs).trans (Interval.encloses_rational scale u b hb).2⟩

theorem initial_monotonicity_encloses {h a d : ℝ}
    (hh : h ∈ Set.Icc (321/1000 : ℝ) (358/1000))
    (ha : a ∈ Set.Icc (321/1000 : ℝ) (340/1000))
    (hd : d ∈ Set.Icc (221/1000 : ℝ) (468/1000)) :
    Box.Encloses (initialBox .monotonicity) scale ![h, a, d] := by
  intro i
  fin_cases i
  · exact input_encloses (by decide : 0 < (1000 : ℤ)) (by simpa using hh)
  · exact input_encloses (by decide : 0 < (1000 : ℤ)) (by simpa using ha)
  · exact input_encloses (by decide : 0 < (1000 : ℤ)) (by simpa using hd)

private theorem zero_input_encloses : (rat 0).Encloses scale (0 : ℝ) := by
  simpa [rat] using Interval.encloses_rational scale 0 1 (by decide)

theorem initial_broadCurvature_encloses {x ε : ℝ}
    (hx : x ∈ Set.Icc (-12/1000 : ℝ) (6/1000))
    (hε : ε ∈ Set.Icc (0 : ℝ) (35/1000)) :
    Box.Encloses (initialBox .broadCurvature) scale ![x, ε, 0] := by
  intro i
  fin_cases i
  · exact input_encloses (by decide : 0 < (1000 : ℤ)) (by simpa using hx)
  · exact input_encloses (by decide : 0 < (1000 : ℤ)) (by simpa using hε)
  · exact zero_input_encloses

theorem initial_innerCurvature_encloses {x ε : ℝ}
    (hx : x ∈ Set.Icc (-4/1000 : ℝ) (4/1000))
    (hε : ε ∈ Set.Icc (0 : ℝ) (35/1000)) :
    Box.Encloses (initialBox .innerCurvature) scale ![x, ε, 0] := by
  intro i
  fin_cases i
  · exact input_encloses (by decide : 0 < (1000 : ℤ)) (by simpa using hx)
  · exact input_encloses (by decide : 0 < (1000 : ℤ)) (by simpa using hε)
  · exact zero_input_encloses

theorem initial_epsilonSlope_encloses {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) (35/1000)) :
    Box.Encloses (initialBox .epsilonSlope) scale ![0, ε, 0] := by
  intro i
  fin_cases i
  · exact zero_input_encloses
  · exact input_encloses (by decide : 0 < (1000 : ℤ)) (by simpa using hε)
  · exact zero_input_encloses

theorem initial_mixedCurvature_encloses {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) (35/1000)) :
    Box.Encloses (initialBox .mixedCurvature) scale ![0, ε, 0] :=
  initial_epsilonSlope_encloses hε

def splitAxis (B : Box 3) : Fin 3 :=
  let width (i : Fin 3) := (B i).upper - (B i).lower
  if width 1 ≤ width 0 then
    if width 2 ≤ width 0 then 0 else 2
  else if width 2 ≤ width 1 then 1 else 2

def acceptedLeaves (t : Test) : ℕ → Box 3 → Option ℕ
  | 0, B => if accept t B then some 1 else none
  | n + 1, B => if accept t B then some 1 else do
    let i := splitAxis B
    let b := B i
    let midpoint := (b.lower + b.upper) / 2
    let l ← acceptedLeaves t n (Function.update B i ⟨b.lower, midpoint⟩)
    let r ← acceptedLeaves t n (Function.update B i ⟨midpoint, b.upper⟩)
    return l + r

/-- An exact traversal of a fixed Appendix A.2 test. -/
def check (t : Test) : Option ℕ := acceptedLeaves t 32 (initialBox t)


private theorem acceptedLeaves_sound (t : Test) (depth : ℕ) {B : Box 3} {n : ℕ}
    (hn : acceptedLeaves t depth B = some n) (P : (Fin 3 → ℝ) → Prop)
    (haccept : ∀ C, accept t C = true → ∀ x, C.Encloses scale x → P x) :
    ∀ x, B.Encloses scale x → P x := by
  induction depth generalizing B n with
  | zero =>
    by_cases h : accept t B = true
    · exact haccept B h
    · simp [acceptedLeaves, h] at hn
  | succ depth ih =>
    by_cases h : accept t B = true
    · exact haccept B h
    · let i := splitAxis B
      let b := B i
      let midpoint := (b.lower + b.upper) / 2
      let L := Function.update B i ⟨b.lower, midpoint⟩
      let R := Function.update B i ⟨midpoint, b.upper⟩
      have ha : (do
          let l ← acceptedLeaves t depth L
          let r ← acceptedLeaves t depth R
          return l + r) = some n := by
        simpa only [acceptedLeaves, h, if_false] using hn
      cases hL : acceptedLeaves t depth L with
      | none => simp [hL] at ha
      | some nL =>
        cases hR : acceptedLeaves t depth R with
        | none => simp [hL, hR] at ha
        | some nR =>
          intro x hx
          rcases Interval.encloses_split midpoint (hx i) with hl | hr
          · apply ih hL
            intro j
            rcases eq_or_ne j i with rfl | hj
            · simpa [L] using hl
            · simpa [L, Function.update_of_ne hj] using hx j
          · apply ih hR
            intro j
            rcases eq_or_ne j i with rfl | hj
            · simpa [R] using hr
            · simpa [R, Function.update_of_ne hj] using hx j

/-- Reduction from a checked traversal to the soundness of its local test.
This statement does not replace the separate derivative identification. -/
private theorem check_sound (t : Test) {n : ℕ} (h : check t = some n) (P : (Fin 3 → ℝ) → Prop)
    (haccept : ∀ C, accept t C = true → ∀ x, C.Encloses scale x → P x) :
    ∀ x, (initialBox t).Encloses scale x → P x :=
  acceptedLeaves_sound t 32 h P haccept

/-- A checked traversal implies the exact inequalities on the full input box. -/
theorem check_implies_jetBounds (t : Test) {n : ℕ} (h : check t = some n) :
    ∀ x, (initialBox t).Encloses scale x → JetBounds t (realJet t x) :=
  check_sound t h _ (fun _ ha _ hx => accept_sound t ha hx)


section StrictReplay

private def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | n+1 => k (n+1)

private theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    forceNat n k = k n := by cases n <;> rfl

private def forceInt {α : Type} (n : Int) (k : Int → α) : α :=
  match n with
  | .ofNat n => forceNat n (fun m => k (.ofNat m))
  | .negSucc n => forceNat n (fun m => k (.negSucc m))

private theorem forceInt_eq {α : Type} (n : Int) (k : Int → α) :
    forceInt n k = k n := by cases n <;> simp [forceInt, forceNat_eq]

private def forceInterval {α : Type} (i : Interval) (k : Interval → α) : α :=
  forceInt i.lower fun l => forceInt i.upper fun u => k ⟨l, u⟩

private theorem forceInterval_eq {α : Type} (i : Interval) (k : Interval → α) :
    forceInterval i k = k i := by cases i <;> simp [forceInterval, forceInt_eq]

private def shareJet {α : Type} (t : Test) (j : IntervalJet) (k : IntervalJet → α) : α :=
  forceInterval j.value fun v =>
  match t with
  | .monotonicity =>
    forceInterval j.dx fun x => forceInterval j.dy fun y =>
    k { j with value := v, dx := x, dy := y }
  | .broadCurvature | .innerCurvature =>
    forceInterval j.dx fun x => forceInterval j.dxx fun xx =>
    k { j with value := v, dx := x, dxx := xx }
  | .epsilonSlope =>
    forceInterval j.dy fun y => k { j with value := v, dy := y }
  | .mixedCurvature =>
    forceInterval j.dx fun x => forceInterval j.dy fun y => forceInterval j.dxy fun xy =>
    k { j with value := v, dx := x, dy := y, dxy := xy }

private theorem shareJet_eq {α : Type} (t : Test) (j : IntervalJet) (k : IntervalJet → α) :
    shareJet t j k = k j := by
  cases t <;> cases j <;> simp only [shareJet, forceInterval_eq]

private def forceQuot {α : Type} (t : Test) (a b : IntervalJet)
    (k : IntervalJet → Option α) : Option α :=
  if 0 < b.value.lower then
    shareJet t (IntervalJet.recip scale b) fun b' => shareJet t (m a b') k
  else none

private theorem forceQuot_eq {α : Type} (t : Test) (a b : IntervalJet)
    (k : IntervalJet → Option α) : forceQuot t a b k = (quot a b).bind k := by
  unfold forceQuot quot
  split <;> simp [shareJet_eq, *]

private def fastF {α : Type} (t : Test) (h a d : IntervalJet)
    (done : IntervalJet → Option α) : Option α :=
  shareJet t (m h h) fun hh =>
  shareJet t (sub (c 1) hh) fun R =>
  shareJet t (m a h) fun ah =>
  shareJet t (add d ah) fun j =>
  forceQuot t j R fun v =>
  shareJet t (m (IntervalJet.constant twoK) h) fun twoKh =>
  shareJet t (m twoKh a) fun twoKha =>
  shareJet t (m (IntervalJet.constant twoK) a) fun twoKa =>
  shareJet t (m twoKa a) fun twoKaa =>
  shareJet t (add hh twoKha) fun tmpD =>
  shareJet t (add tmpD twoKaa) fun D =>
  shareJet t (m (IntervalJet.constant k) a) fun ka =>
  shareJet t (add h ka) fun hka =>
  shareJet t (m (IntervalJet.constant k) v) fun kv =>
  shareJet t (m (c 2) a) fun twoA =>
  shareJet t (add h twoA) fun hTwoA =>
  shareJet t (m kv hTwoA) fun kvhTwoA =>
  shareJet t (sub hka kvhTwoA) fun B =>
  shareJet t (m h d) fun hd =>
  shareJet t (add a hd) fun ahd =>
  shareJet t (m (IntervalJet.constant (Interval.mul scale (rat 2) ℓ)) ahd) fun tmpN =>
  shareJet t (m tmpN B) fun N =>
  forceQuot t N D fun res =>
  shareJet t (m j j) fun jj =>
  forceQuot t jj R fun w =>
  shareJet t (m a a) fun aa =>
  shareJet t (sub d aa) fun daa =>
  shareJet t (sub daa w) fun daaw =>
  shareJet t (m (IntervalJet.constant twoK) daaw) fun tmp =>
  shareJet t (sub res tmp) done

private theorem fastF_eq {α : Type} (t : Test) (h a d : IntervalJet)
    (done : IntervalJet → Option α) :
    fastF t h a d done = (F h a d).bind done := by
  simp only [fastF, shareJet_eq, forceQuot_eq, F, Option.bind_assoc, pure,
    Option.pure_def, Option.bind_eq_bind, Option.some_bind]

private def fastG {α : Type} (t : Test) (x e : IntervalJet)
    (done : IntervalJet → Option α) : Option α :=
  shareJet t (sub (c 1) e) fun oneE =>
  forceQuot t oneE (c 3) fun M =>
  forceQuot t e (c 32) fun δ =>
  shareJet t (add (IntervalJet.constant (rat 1 3)) δ) fun thirdδ =>
  shareJet t (m (IntervalJet.constant β) x) fun βx =>
  shareJet t (sub thirdδ βx) fun tmpD =>
  shareJet t (m (c 128) x) fun bigX =>
  shareJet t (m bigX x) fun bigXX =>
  shareJet t (sub tmpD bigXX) fun d =>
  shareJet t (m (c 2) x) fun twoX =>
  shareJet t (sub M twoX) fun h =>
  shareJet t (add M x) fun a =>
  fastF t h a d done

private theorem fastG_eq {α : Type} (t : Test) (x e : IntervalJet)
    (done : IntervalJet → Option α) :
    fastG t x e done = (G x e).bind done := by
  simp only [fastG, G, shareJet_eq, forceQuot_eq, fastF_eq, Option.bind_eq_bind, Option.bind_assoc]

private def fastTestedJet (t : Test) (B : Box 3) : Option IntervalJet :=
  shareJet t (IntervalJet.variableX scale (B 0)) fun x =>
    match t with
    | .monotonicity =>
      shareJet t (IntervalJet.constant (B 1)) fun a =>
      shareJet t (IntervalJet.variableY scale (B 2)) fun d =>
      fastF t x a d some
    | _ =>
      shareJet t (IntervalJet.variableY scale (B 1)) fun e =>
      fastG t x e some

private theorem fastTestedJet_eq (t : Test) (B : Box 3) :
    fastTestedJet t B = testedJet t B := by
  cases t
  case monotonicity =>
    change (shareJet .monotonicity (IntervalJet.variableX scale (B 0)) fun x =>
      shareJet .monotonicity (IntervalJet.constant (B 1)) fun a =>
      shareJet .monotonicity (IntervalJet.variableY scale (B 2)) fun d => fastF .monotonicity x a d some) = _
    rw [shareJet_eq, shareJet_eq, shareJet_eq, fastF_eq, Option.bind_some]
    rfl
  case broadCurvature =>
    change (shareJet .broadCurvature (IntervalJet.variableX scale (B 0)) fun x =>
      shareJet .broadCurvature (IntervalJet.variableY scale (B 1)) fun e => fastG .broadCurvature x e some) = _
    rw [shareJet_eq, shareJet_eq, fastG_eq, Option.bind_some]
    rfl
  case innerCurvature =>
    change (shareJet .innerCurvature (IntervalJet.variableX scale (B 0)) fun x =>
      shareJet .innerCurvature (IntervalJet.variableY scale (B 1)) fun e => fastG .innerCurvature x e some) = _
    rw [shareJet_eq, shareJet_eq, fastG_eq, Option.bind_some]
    rfl
  case epsilonSlope =>
    change (shareJet .epsilonSlope (IntervalJet.variableX scale (B 0)) fun x =>
      shareJet .epsilonSlope (IntervalJet.variableY scale (B 1)) fun e => fastG .epsilonSlope x e some) = _
    rw [shareJet_eq, shareJet_eq, fastG_eq, Option.bind_some]
    rfl
  case mixedCurvature =>
    change (shareJet .mixedCurvature (IntervalJet.variableX scale (B 0)) fun x =>
      shareJet .mixedCurvature (IntervalJet.variableY scale (B 1)) fun e => fastG .mixedCurvature x e some) = _
    rw [shareJet_eq, shareJet_eq, fastG_eq, Option.bind_some]
    rfl

private def fastAccept (t : Test) (B : Box 3) : Bool :=
  (fastTestedJet t B).any (passes t)

theorem fastAccept_eq (t : Test) (B : Box 3) :
    fastAccept t B = accept t B :=
  congrArg (Option.any (passes t)) (fastTestedJet_eq t B)

end StrictReplay

private def forceBox {α : Type} (B : Box 3) (k : Box 3 → α) : α :=
  forceInterval (B 0) fun x => forceInterval (B 1) fun y =>
  forceInterval (B 2) fun z => k ![x,y,z]

private theorem forceBox_eq {α : Type} (B : Box 3) (k : Box 3 → α) :
    forceBox B k = k B := by
  simp only [forceBox, forceInterval_eq]
  congr 1
  funext i
  fin_cases i <;> rfl


private def fastLeaves (t : Test) : ℕ → Box 3 → Option ℕ
  | 0, B => forceBox B fun B => if fastAccept t B then some 1 else none
  | n + 1, B => forceBox B fun B => if fastAccept t B then some 1 else do
    let i := splitAxis B
    let b := B i
    let midpoint := (b.lower + b.upper) / 2
    let l ← fastLeaves t n (Function.update B i ⟨b.lower, midpoint⟩)
    let r ← fastLeaves t n (Function.update B i ⟨midpoint, b.upper⟩)
    return l + r

theorem fastLeaves_eq (t : Test) (n : ℕ) (B : Box 3) :
    fastLeaves t n B = acceptedLeaves t n B := by
  induction n generalizing B with
  | zero => simp only [fastLeaves, acceptedLeaves, forceBox_eq, fastAccept_eq]
  | succ n ih => simp only [fastLeaves, acceptedLeaves, forceBox_eq, fastAccept_eq, ih]

/-- A strict evaluator for the original traversal. Integer endpoints are forced before reuse. -/
def strictCheck (t : Test) : Option ℕ := fastLeaves t 32 (initialBox t)

theorem strictCheck_eq (t : Test) : strictCheck t = check t :=
  fastLeaves_eq t 32 (initialBox t)

end Tridisk.Certificates.TriangleDerivativeChecks

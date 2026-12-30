import Tridisk.FreeCoordinate.PeakAngularMatrix

/-! The rational center residual is computed with 70 decimal places,
with every rounding step enclosed by the interval soundness lemmas. -/

namespace Tridisk.FreeCoordinate

open Certificates
open scoped ComplexConjugate

def centerScale : ℤ := 10^70
private theorem centerScale_pos : 0 < centerScale := by decide

noncomputable def peakRationalCenter : Fin 3 → ℝ :=
  ![(16949722928806365309030737592946209396546430059362793492849031544649702151 : ℝ)/125000000000000000000000000000000000000000000000000000000000000000000000000,
    (59982027098968130100737742658007152836813819726737677871979844628909313507 : ℝ)/2500000000000000000000000000000000000000000000000000000000000000000000000000,
    (25453519914109354301273275531498461873727973669173377890598817909865757637 : ℝ)/100000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def peakCenterPoint (i : Fin 3) : ℂ :=
  chart (peakRotation 2 i) (peakRationalCenter i)

private def centerComponents : Fin 3 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![
    ((-15337706892636695769681705578116567970103066943292070258051274664359627360240067046340814645092089951919719582344069192897947338238770584826985973199, 15912293107363304230318294421883432029896933056707929741948725335640372639759932953659185354907910048080280417655930807102052661761229415173014026801), (-4237430732201591327257684398236552349136607514840698373212257886162425537750000000000000000000000000000000000000000000000000000000000000000000000000, 15912293107363304230318294421883432029896933056707929741948725335640372639759932953659185354907910048080280417655930807102052661761229415173014026801)),
    ((-6246402156425098652886521381224300174351981726060757184148674076341218181276301171771479850727093062929321571877860281011459366962511169568153987360951, 6253597843574901347113478618775699825648018273939242815851325923658781818723698828228520149272906937070678428122139718988540633037488830431846012639049), (-299910135494840650503688713290035764184069098633688389359899223144546567535000000000000000000000000000000000000000000000000000000000000000000000000000, 6253597843574901347113478618775699825648018273939242815851325923658781818723698828228520149272906937070678428122139718988540633037488830431846012639049)),
    ((9352118323982038528833706293042782966562861022507986443408812631771118436716900793685780054038872313990629582357284626320115113502472221647976176231, 10647881676017961471166293706957217033437138977492013556591187368228881563283099206314219945961127686009370417642715373679884886497527778352023823769), (5090703982821870860254655106299692374745594733834675578119763581973151527400000000000000000000000000000000000000000000000000000000000000000000000000, 10647881676017961471166293706957217033437138977492013556591187368228881563283099206314219945961127686009370417642715373679884886497527778352023823769))]

private noncomputable def centerCartesian (i : Fin 3) : ℂ :=
  let w := centerComponents i
  ⟨(w.1.1 : ℝ)/w.1.2,(w.2.1 : ℝ)/w.2.2⟩

private def peakCenterPointBox (i : Fin 3) : ComplexInterval :=
  let w := centerComponents i
  ⟨Interval.encloseRational centerScale w.1.1 w.1.2,
    Interval.encloseRational centerScale w.2.1 w.2.2⟩

@[simp] private theorem vectorThreeLast {A : Type*} (a b c : A) :
    (![a,b,c] : Fin 3 → A) 2 = c := rfl

@[simp] private theorem vectorFourThird {A : Type*} (a b c d : A) :
    (![a,b,c,d] : Fin 4 → A) 2 = c := rfl

private theorem peakCenterPoint_eq (i : Fin 3) :
    peakCenterPoint i = centerCartesian i := by
  have h₀ : peakCenterPoint 0 = centerCartesian 0 := by
    rw [peakCenterPoint,show peakRotation 2 0 = 2 from rfl,chart_cartesian]
    apply Complex.ext <;>
      norm_num [peakRotation,peakRationalCenter,turn,GaussianInt.toComplex_def',Complex.mul_re,
        Complex.mul_im,pow_two,centerCartesian,centerComponents]
  have h₁ : peakCenterPoint 1 = centerCartesian 1 := by
    rw [peakCenterPoint,show peakRotation 2 1 = 2 from rfl,chart_cartesian]
    apply Complex.ext <;>
      norm_num [peakRotation,peakRationalCenter,turn,GaussianInt.toComplex_def',Complex.mul_re,
        Complex.mul_im,pow_two,centerCartesian,centerComponents]
  have h₂ : peakCenterPoint 2 = centerCartesian 2 := by
    rw [peakCenterPoint,show peakRotation 2 2 = 0 from rfl,chart_cartesian]
    apply Complex.ext <;>
      norm_num [peakRotation,peakRationalCenter,turn,GaussianInt.toComplex_def',Complex.mul_re,
        Complex.mul_im,pow_two,centerCartesian,centerComponents]
  fin_cases i <;> assumption

private theorem peakCenterPointBox_sound (i : Fin 3) :
    (peakCenterPointBox i).Encloses centerScale (peakCenterPoint i) := by
  rw [peakCenterPoint_eq]
  have h : 0 < (centerComponents i).1.2 ∧ 0 < (centerComponents i).2.2 := by
    fin_cases i <;> decide
  exact ⟨Interval.encloses_rational _ _ _ h.1,Interval.encloses_rational _ _ _ h.2⟩

private def centerReal (n d : ℤ) : ComplexInterval :=
  ⟨Interval.encloseRational centerScale n d,⟨0,0⟩⟩

private theorem centerReal_sound (n d : ℤ) (hd : 0 < d) :
    (centerReal n d).Encloses centerScale (((n : ℝ)/d : ℝ) : ℂ) := by
  exact ⟨Interval.encloses_rational _ _ _ hd,by simp [centerReal,Interval.Encloses]⟩

private def centerPower (i k : Fin 3) : ComplexInterval :=
  match k.val with
  | 0 => centerReal 1 1
  | 1 => peakCenterPointBox i
  | _ => ComplexInterval.mul centerScale (peakCenterPointBox i) (peakCenterPointBox i)

private theorem centerPower_sound (i k : Fin 3) :
    (centerPower i k).Encloses centerScale (peakCenterPoint i ^ k.val) := by
  fin_cases k
  · simpa using centerReal_sound 1 1 (by decide)
  · simpa using peakCenterPointBox_sound i
  · simpa [pow_two] using ComplexInterval.encloses_mul centerScale_pos
      (peakCenterPointBox_sound i) (peakCenterPointBox_sound i)

private theorem centerEncloses_sum {n : ℕ} {a : Fin n → ComplexInterval} {z : Fin n → ℂ}
    (h : ∀ i, (a i).Encloses centerScale (z i)) :
    (((List.finRange n).map a).foldr ComplexInterval.add (centerReal 0 1)).Encloses
      centerScale (∑ i, z i) := by
  induction n with
  | zero => simpa using centerReal_sound 0 1 (by decide)
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map, Fin.sum_univ_succ]
    exact ComplexInterval.encloses_add (h 0) (ih (fun i => h i.succ))

private def centerMoment (w : Fin 9 → ℤ) : ComplexInterval :=
  ((List.finRange 9).map fun m =>
    let mprod := fun i => centerPower i (monomialDegree m i)
    ComplexInterval.mul centerScale (centerReal (w m*manuscriptCoefficients 22 m) 1000)
      (ComplexInterval.mul centerScale (ComplexInterval.mul centerScale (mprod 0) (mprod 1))
        (mprod 2))).foldr ComplexInterval.add (centerReal 0 1)

private theorem centerMoment_sound (w : Fin 9 → ℤ) :
    (centerMoment w).Encloses centerScale (normalizedMoment peakCenterPoint w) := by
  apply centerEncloses_sum
  intro m
  apply ComplexInterval.encloses_mul centerScale_pos (centerReal_sound _ _ (by decide))
  exact ComplexInterval.encloses_mul centerScale_pos
    (ComplexInterval.encloses_mul centerScale_pos (centerPower_sound _ _) (centerPower_sound _ _))
    (centerPower_sound _ _)

/-- The first angular moment, equal to the real first directional
coefficient in a coordinate-angle line. -/
noncomputable def peakAngularGradient (z : Fin 3 → ℂ) (i : Fin 3) : ℝ :=
  -2*(conj (normalizedMoment z (fun _ => 1))*normalizedMoment z (momentWeight i)).im

private def gradBox (i : Fin 3) : Interval :=
  let p := centerMoment (fun _ => 1)
  let q := centerMoment (momentWeight i)
  let w := (ComplexInterval.mul centerScale ⟨p.re,p.im.neg⟩ q).im
  (w.add w).neg

private theorem gradBox_sound (i : Fin 3) :
    (gradBox i).Encloses centerScale (peakAngularGradient peakCenterPoint i) := by
  have hp := centerMoment_sound (fun _ => 1)
  have hconj : (⟨(centerMoment (fun _ => 1)).re,(centerMoment (fun _ => 1)).im.neg⟩ :
      ComplexInterval).Encloses centerScale (conj (normalizedMoment peakCenterPoint (fun _ => 1))) :=
    ⟨hp.1,Interval.encloses_neg hp.2⟩
  have h := (ComplexInterval.encloses_mul centerScale_pos hconj (centerMoment_sound (momentWeight i))).2
  simpa only [gradBox,peakAngularGradient,neg_mul,two_mul] using
    Interval.encloses_neg (Interval.encloses_add h h)

private theorem residual_data (i : Fin 3) :
    -(10^10 : ℤ) < (gradBox i).lower ∧ (gradBox i).upper < 10^10 := by
  fin_cases i <;> decide +kernel

theorem peakAngularGradient_center_small (i : Fin 3) :
    |peakAngularGradient peakCenterPoint i| < 1/(10^60 : ℝ) := by
  have him := gradBox_sound i
  have hl : -(10^10 : ℝ) < (gradBox i).lower := by exact_mod_cast (residual_data i).1
  have hu : ((gradBox i).upper : ℝ) < 10^10 := by exact_mod_cast (residual_data i).2
  have hs : (0 : ℝ) < centerScale := by exact_mod_cast centerScale_pos
  apply abs_lt.mpr
  constructor
  · apply (mul_lt_mul_left hs).mp
    rw [show (centerScale : ℝ)*(-(1/(10^60 : ℝ))) = -(10^10 : ℝ) by norm_num [centerScale]]
    exact hl.trans_le him.1
  · apply (mul_lt_mul_left hs).mp
    rw [show (centerScale : ℝ)*(1/(10^60 : ℝ)) = (10^10 : ℝ) by norm_num [centerScale]]
    exact him.2.trans_lt hu

end Tridisk.FreeCoordinate

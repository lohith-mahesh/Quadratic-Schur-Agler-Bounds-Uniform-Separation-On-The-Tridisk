import Tridisk.MixedDegree.PinnedSliceRadial

/-! A compact exact radial certificate for the tightest polygon cell.
One degree-six polynomial, checked in nine positive Bernstein pieces,
suffices for the exterior shift in this cell. -/

namespace Tridisk.Certificates

open Tridisk.MixedDegree

private noncomputable def tightG : ℝ := 11899/50000
private noncomputable def tightB : ℝ := 573825/74719216
private noncomputable def tightA : ℝ := 201/2000
private noncomputable def tightH : ℝ := 33/200
private noncomputable def tightV : ℝ := tightH^2/(1-tightH^2)

private noncomputable def tightL (x : ℝ) : ℝ :=
  (x^2+tightG+tightB*(1-x^2))*(1+tightH*x)+2*tightH*tightA*x*(1-x^2)

private noncomputable def tightP (x : ℝ) : ℝ :=
  tightL x ^ 2 - x^2*(1+tightH*x)^2*(1+tightV*(1-x^2))

private noncomputable def tightQ (x : ℝ) : ℝ :=
  1511327758073962527332178744375*x^6 +
  22773217698738363319209656250000*x^5 +
  85193587703258637464013310080400*x^4 +
  -10931465674889574772584256740000*x^3 +
  -45400248951612713775866507071296*x^2 +
  3072711651387120188539530835200*x^1 +
  5121121213898920907187065440000*x^0

private theorem tightQ_eq (x : ℝ) :
    tightQ x = 84858829998516531100000000000000*tightP x := by
  norm_num [tightQ,tightP,tightL,tightG,tightB,tightA,tightH,tightV]
  <;> ring

private noncomputable def bernsteinSix (w : ℝ) (c0 c1 c2 c3 c4 c5 c6 : ℝ) : ℝ :=
  c0*(1-w)^6 + 6*c1*w*(1-w)^5 + 15*c2*w^2*(1-w)^4 +
    20*c3*w^3*(1-w)^3 + 15*c4*w^4*(1-w)^2 + 6*c5*w^5*(1-w) + c6*w^6

private theorem bernsteinSix_nonneg (w c0 c1 c2 c3 c4 c5 c6 : ℝ)
    (hw : 0 ≤ w) (hw' : w ≤ 1)
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3)
    (h4 : 0 ≤ c4) (h5 : 0 ≤ c5) (h6 : 0 ≤ c6) :
    0 ≤ bernsteinSix w c0 c1 c2 c3 c4 c5 c6 := by
  unfold bernsteinSix
  have hW : 0 ≤ 1-w := sub_nonneg.mpr hw'
  positivity

private theorem tightQ_nonneg (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ tightQ x := by
  by_cases h0 : x ≤ (1/2 : ℝ)
  · let w := (x - (0)) / ((1/2) - (0))
    have hw : 0 ≤ w := by dsimp [w]; norm_num <;> linarith
    have hw' : w ≤ 1 := by dsimp [w]; norm_num <;> linarith
    have he : 960*tightQ x = bernsteinSix w
      4916276365342964070899582822400000
      5162093297453933685982745289216000
      4681506246339099880652043642891264
      3408926417949125206271972342985792
      1619539369047706764063079089381184
      43171095705268021698013103530640
      824038163760067807556090874585 := by
      norm_num [bernsteinSix,tightQ,w]
      <;> ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 960)
    rw [he]
    exact bernsteinSix_nonneg _ _ _ _ _ _ _ _ hw hw' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : x ≤ (129/256 : ℝ)
  · let w := (x - (1/2)) / ((129/256) - (1/2))
    have hw : 0 ≤ w := by dsimp [w]; norm_num <;> linarith
    have hw' : w ≤ 1 := by dsimp [w]; norm_num <;> linarith
    have he : 4222124650659840*tightQ x = bernsteinSix w
      3624158171141512831176531959753331273891840
      2169124353360658235309421272940416702873600
      1125876220157000900870931790268656563257344
      497184114440099116070487732853178653212672
      285828064954372475426055099851728417603584
      494597803755710502458702245236632137188480
      1126292783710751188758269892476742798985785 := by
      norm_num [bernsteinSix,tightQ,w]
      <;> ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 4222124650659840)
    rw [he]
    exact bernsteinSix_nonneg _ _ _ _ _ _ _ _ hw hw' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : x ≤ (65/128 : ℝ)
  · let w := (x - (129/256)) / ((65/128) - (129/256))
    have hw : 0 ≤ w := by dsimp [w]; norm_num <;> linarith
    have hw' : w ≤ 1 := by dsimp [w]; norm_num <;> linarith
    have he : 4222124650659840*tightQ x = bernsteinSix w
      1126292783710751188758269892476742798985785
      1757987763665791875057837539716853460783090
      2812607984774535220624325688812171064792804
      4292952899903619217047575063231548598033352
      6201831682730430323986198755940365753783184
      8542063245242382008233252244082474801946400
      11316476255258863199153012841572129140584000 := by
      norm_num [bernsteinSix,tightQ,w]
      <;> ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 4222124650659840)
    rw [he]
    exact bernsteinSix_nonneg _ _ _ _ _ _ _ _ hw hw' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : x ≤ (33/64 : ℝ)
  · let w := (x - (65/128)) / ((33/64) - (65/128))
    have hw : 0 ≤ w := by dsimp [w]; norm_num <;> linarith
    have hw' : w ≤ 1 := by dsimp [w]; norm_num <;> linarith
    have he : 65970697666560*tightQ x = bernsteinSix w
      176819941488419737486765825649564517821625
      263520348051434774703008344321116215904050
      377357095083482906086295057326889494641124
      518683766061987747807160628906166028790472
      687856383422366781678945182490827775148944
      885233417319005582876184027001321248318240
      1111175794408901964024106821052604477636160 := by
      norm_num [bernsteinSix,tightQ,w]
      <;> ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 65970697666560)
    rw [he]
    exact bernsteinSix_nonneg _ _ _ _ _ _ _ _ hw hw' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : x ≤ (17/32 : ℝ)
  · let w := (x - (33/64)) / ((17/32) - (33/64))
    have hw : 0 ≤ w := by dsimp [w]; norm_num <;> linarith
    have hw' : w ≤ 1 := by dsimp [w]; norm_num <;> linarith
    have he : 1030792151040*tightQ x = bernsteinSix w
      17362121787639093187876669078946944963065
      24422821071698355098749256393049545879250
      33268854305336215756539590553451506554724
      43945337320677401739401378887022580656712
      56498000075499698988161916144260400536464
      70973191045056024851071666602263955694880
      87417881636566416499663284077689752413760 := by
      norm_num [bernsteinSix,tightQ,w]
      <;> ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 1030792151040)
    rw [he]
    exact bernsteinSix_nonneg _ _ _ _ _ _ _ _ hw hw' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : x ≤ (9/16 : ℝ)
  · let w := (x - (17/32)) / ((9/16) - (17/32))
    have hw : 0 ≤ w := by dsimp [w]; norm_num <;> linarith
    have hw' : w ≤ 1 := by dsimp [w]; norm_num <;> linarith
    have he : 16106127360*tightQ x = bernsteinSix w
      1365904400571350257807238813713902381465
      1879800981556049996825726859820958528930
      2516791288912878847449331594516904773924
      3282746748544341456119634744883804401672
      4183694519344722425098765422893099892624
      5225819700446080520398910131883692738080
      6415467561134159250821260683022704421440 := by
      norm_num [bernsteinSix,tightQ,w]
      <;> ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 16106127360)
    rw [he]
    exact bernsteinSix_nonneg _ _ _ _ _ _ _ _ hw hw' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : x ≤ (5/8 : ℝ)
  · let w := (x - (9/16)) / ((5/8) - (9/16))
    have hw : 0 ≤ w := by dsimp [w]; norm_num <;> linarith
    have hw' : w ≤ 1 := by dsimp [w]; norm_num <;> linarith
    have he : 251658240*tightQ x = bernsteinSix w
      100241680642721238294082198172229756585
      137418176289223698619780652895323871690
      183814839409896198640616972752694164164
      240224828665456676956740134140230819432
      307481345255044257865550440410879020944
      386458747874174540881173480105019440800
      478073690342611261363371995163529896000 := by
      norm_num [bernsteinSix,tightQ,w]
      <;> ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 251658240)
    rw [he]
    exact bernsteinSix_nonneg _ _ _ _ _ _ _ _ hw hw' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : x ≤ (3/4 : ℝ)
  · let w := (x - (5/8)) / ((3/4) - (5/8))
    have hw : 0 ≤ w := by dsimp [w]; norm_num <;> linarith
    have hw' : w ≤ 1 := by dsimp [w]; norm_num <;> linarith
    have he : 3932160*tightQ x = bernsteinSix w
      7469901411603300958802687424430154625
      10332868363741948473871391020008606350
      13985681556462248330601061825860185284
      18542922717234667448962042584594618552
      24129747354591706710333964388945919504
      30882453572063731271961680788303215840
      38949073552031171990849111877922743360 := by
      norm_num [bernsteinSix,tightQ,w]
      <;> ring
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 3932160)
    rw [he]
    exact bernsteinSix_nonneg _ _ _ _ _ _ _ _ hw hw' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let w := (x - (3/4)) / ((1) - (3/4))
  have hw : 0 ≤ w := by dsimp [w]; norm_num <;> linarith
  have hw' : w ≤ 1 := by dsimp [w]; norm_num <;> linarith
  have he : 61440*tightQ x = bernsteinSix w
    608579274250487062357017373092542865
    860661148624469584822249594643153100
    1194862633154415617116213984335152784
    1629687750637879016364400554075571392
    2186574043584930064632065952238215424
    2890188316144256180871155508269665280
    3768745045945633742305135259976437760 := by
    norm_num [bernsteinSix,tightQ,w]
    <;> ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 61440)
  rw [he]
  exact bernsteinSix_nonneg _ _ _ _ _ _ _ _ hw hw' (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The exact radial cap required for the tightest polygon row. The
bound is uniform in the other two coefficients and every phase (the
coefficients may be rephased before applying this real-radius statement). -/
theorem pinnedSliceTightRadialGain_le (a : ℝ) (b d : ℂ) (x : ℝ)
    (ha : 201/2000 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖(a : ℂ)+b*z+d*z^2‖ ≤ 1) :
    pinnedSliceRadialGain a b d x ≤ 11899/50000+(573825/74719216)*(1-x^2) := by
  change pinnedSliceRadialGain a b d x ≤ tightG+tightB*(1-x^2)
  by_cases h1 : x = 1
  · subst x
    have hh := h 1 (by simp)
    have hg : 0 ≤ tightG := by norm_num [tightG]
    unfold pinnedSliceRadialGain
    norm_num at hh ⊢
    linarith only [hh,hg]
  have hx1 : x < 1 := lt_of_le_of_ne hx' h1
  have ht : 0 ≤ 1-x^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 1+x by positivity)]
  have hh : 0 < tightH := by norm_num [tightH]
  have hh' : tightH < 1 := by norm_num [tightH]
  have hv : 0 ≤ tightV := by norm_num [tightV,tightH]
  have hden : 0 < 1+tightH*x := by positivity
  have hK : 0 ≤ Real.sqrt (1+tightV*(1-x^2)) := Real.sqrt_nonneg _
  let K := Real.sqrt (1+tightV*(1-x^2))
  have hKs : K^2 = 1+tightV*(1-x^2) := Real.sq_sqrt (by positivity)
  have hP0 := tightQ_nonneg x hx hx'
  rw [tightQ_eq] at hP0
  have hP := nonneg_of_mul_nonneg_right hP0 (by norm_num : (0:ℝ) < 84858829998516531100000000000000)
  have hLs : 0 ≤ tightL x := by
    unfold tightL
    have : 0 ≤ tightA := by norm_num [tightA]
    have : 0 ≤ tightG := by norm_num [tightG]
    have : 0 ≤ tightB := by norm_num [tightB]
    positivity
  have hKcap : x*(1+tightH*x)*K ≤ tightL x := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ x*(1+tightH*x)*K) hLs).1
    rw [mul_pow,mul_pow,hKs]
    unfold tightP at hP
    linarith only [hP]
  have hCap : x*K ≤ x^2+tightG+tightB*(1-x^2)+2*tightH*tightA*x*(1-x^2)/(1+tightH*x) := by
    have hK' : x*K ≤ tightL x/(1+tightH*x) := (le_div_iff₀ hden).2
      (by convert hKcap using 1 <;> ring)
    convert hK' using 1
    unfold tightL
    field_simp [hden.ne']
    <;> ring
  have hKdiff : K-1 = tightV*(1-x^2)/(1+K) := by
    apply (eq_div_iff (by positivity : 1+K ≠ 0)).2
    nlinarith only [hKs]
  have hI := pinnedSliceRadialGain_le_interpolation a x tightH b d
    (by linarith only [ha]) hx hx1 hh hh' h
  change pinnedSliceRadialGain a b d x ≤
    x*(1-x)*(1-2*tightH*a*(1+x)/(1+tightH*x)+(1+x)*tightV/(1+K)) at hI
  have hFactor : x*(1-x)*(1-2*tightH*a*(1+x)/(1+tightH*x)+(1+x)*tightV/(1+K)) =
      x*K-x^2-2*tightH*a*x*(1-x^2)/(1+tightH*x) := by
    rw [show x*(1-x)*(1-2*tightH*a*(1+x)/(1+tightH*x)+(1+x)*tightV/(1+K)) =
      x-x^2-2*tightH*a*x*(1-x^2)/(1+tightH*x)+x*(tightV*(1-x^2)/(1+K)) by ring,
      ← hKdiff]
    ring
  rw [hFactor] at hI
  have hmono :
      2*tightH*tightA*x*(1-x^2)/(1+tightH*x) ≤ 2*tightH*a*x*(1-x^2)/(1+tightH*x) := by
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by positivity)) hx) ht
  linarith only [hCap,hI,hmono]

end Tridisk.Certificates

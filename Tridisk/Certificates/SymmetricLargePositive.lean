import Tridisk.Certificates.SymmetricLargeBoxes
import Mathlib.Tactic.FinCases

/-! Exact rational certificates for the Cayley branch. The rational sample
points are checked for unit modulus, and the inequalities are proved by
kernel evaluation of the outward dual residual. -/

namespace Tridisk.SymmetricLarge

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def phase : Fin 16 → QC :=
  ![(1,0), ((15/17),(8/17)), ((3/5),(4/5)), ((7/25),(24/25)), (0,1), ((-8/17),(15/17)), ((-4/5),(3/5)), ((-24/25),(7/25)), ((-1),0), ((-15/17),(-8/17)), ((-3/5),(-4/5)), ((-7/25),(-24/25)), (0,(-1)), ((8/17),(-15/17)), ((4/5),(-3/5)), ((24/25),(-7/25))]

private def weighted (z w r : Fin 16) (m : ℚ) : WeightedAtom :=
  ⟨phase z, phase w, phase r, m⟩

private def witnesses0 : Fin 3 → Fin 3 → List WeightedAtom :=
  ![![[weighted 0 8 0 (27313969/50000000), weighted 2 6 13 (1041117/20000000), weighted 7 9 0 (5577851/25000000), weighted 7 10 14 (7405021/100000000), weighted 8 5 3 (14474441/100000000), weighted 10 6 13 (885253/12500000), weighted 15 7 2 (1736947/100000000), weighted 15 9 0 (250369/4000000)],
      [weighted 0 9 15 (3410621/25000000), weighted 1 6 0 (14291759/50000000), weighted 1 7 15 (38207/100000000), weighted 2 8 12 (10933069/100000000), weighted 8 9 15 (10129271/50000000), weighted 9 6 0 (2036677/10000000), weighted 14 9 2 (13242343/50000000), weighted 15 10 15 (1342311/50000000)],
      [weighted 0 8 1 (22258723/50000000), weighted 0 10 14 (17520053/100000000), weighted 1 7 0 (3358981/50000000), weighted 2 6 14 (3014921/25000000), weighted 8 8 1 (8114409/50000000), weighted 8 10 14 (41529/3125000), weighted 9 9 13 (2276023/20000000), weighted 10 5 0 (4800057/50000000)]],
    ![[weighted 0 8 0 (22358253/25000000), weighted 1 5 1 (242403/10000000), weighted 2 6 13 (5702773/100000000), weighted 3 5 13 (34713/12500000), weighted 8 11 12 (64717/100000000), weighted 12 10 5 (148867/25000000), weighted 13 10 2 (574293/12500000), weighted 15 9 0 (3137409/100000000)],
      [weighted 0 7 1 (397233/12500000), weighted 0 8 0 (5750521/25000000), weighted 0 8 1 (4511881/50000000), weighted 0 9 15 (22256111/100000000), weighted 1 7 15 (32329189/100000000), weighted 1 8 14 (1067749/20000000), weighted 8 6 2 (1932391/100000000), weighted 14 9 2 (2799819/20000000)],
      [weighted 0 8 1 (11819801/50000000), weighted 0 9 0 (47806823/100000000), weighted 1 7 0 (5391823/100000000), weighted 1 7 15 (21541117/100000000), weighted 2 6 14 (114991/50000000), weighted 2 7 13 (6707899/100000000), weighted 9 5 2 (1204647/100000000), weighted 10 5 0 (1199977/100000000)]],
    ![[weighted 0 0 0 (23773987/100000000), weighted 0 8 0 (71688219/100000000), weighted 3 0 13 (1597981/50000000), weighted 3 5 12 (2513129/100000000), weighted 13 0 2 (1482169/50000000), weighted 13 10 3 (339251/12500000), weighted 13 11 3 (113517/100000000), weighted 14 0 1 (262651/50000000)],
      [weighted 0 0 0 (1144821/5000000), weighted 0 8 0 (717437/5000000), weighted 0 9 0 (1606249/100000000), weighted 1 7 14 (21380909/100000000), weighted 1 7 15 (5038137/50000000), weighted 2 0 14 (2611467/100000000), weighted 14 0 1 (1665911/100000000), weighted 15 9 1 (4364969/12500000)],
      [weighted 0 0 0 (25908097/100000000), weighted 0 9 0 (17321981/100000000), weighted 1 7 15 (21156607/100000000), weighted 1 8 15 (6961973/50000000), weighted 2 7 13 (198319/10000000), weighted 3 0 13 (1070563/50000000), weighted 14 10 2 (454319/10000000), weighted 15 9 1 (10441299/50000000)]]]
private theorem box0 : CoverBound 1 (1/7) (4/7) 0 (1/4) := by
  apply of_controls witnesses0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private def witnesses1 : Fin 3 → Fin 3 → List WeightedAtom :=
  ![![[weighted 0 8 1 (22258723/50000000), weighted 0 10 14 (17520053/100000000), weighted 1 7 0 (3358981/50000000), weighted 2 6 14 (3014921/25000000), weighted 8 8 1 (8114409/50000000), weighted 8 10 14 (41529/3125000), weighted 9 9 13 (2276023/20000000), weighted 10 5 0 (4800057/50000000)],
      [weighted 1 8 15 (33855691/100000000), weighted 2 6 15 (5685051/50000000), weighted 3 6 13 (1019799/12500000), weighted 7 8 3 (476889/5000000), weighted 8 9 0 (15009509/100000000), weighted 9 8 15 (9453793/100000000), weighted 10 6 15 (13652837/100000000), weighted 14 10 2 (21469239/100000000)],
      [weighted 0 8 2 (32201077/100000000), weighted 0 10 15 (13206479/100000000), weighted 1 8 0 (3568163/12500000), weighted 1 9 14 (1163513/25000000), weighted 2 7 14 (285071/12500000), weighted 9 9 14 (16913599/100000000), weighted 10 7 14 (4938409/100000000), weighted 11 5 15 (17110967/100000000)]],
    ![[weighted 0 8 1 (11819801/50000000), weighted 0 9 0 (47806823/100000000), weighted 1 7 0 (5391823/100000000), weighted 1 7 15 (21541117/100000000), weighted 2 6 14 (114991/50000000), weighted 2 7 13 (6707899/100000000), weighted 9 5 2 (1204647/100000000), weighted 10 5 0 (1199977/100000000)],
      [weighted 0 9 0 (4383777/50000000), weighted 0 10 15 (18807/4000000), weighted 1 8 0 (5591633/50000000), weighted 1 8 15 (64072203/100000000), weighted 8 8 2 (2659929/100000000), weighted 9 6 1 (2268309/100000000), weighted 9 8 0 (104179/3125000), weighted 14 10 2 (4648901/25000000)],
      [weighted 0 10 15 (2676289/50000000), weighted 1 8 0 (66362237/100000000), weighted 1 9 14 (3437643/20000000), weighted 8 6 4 (2455201/100000000), weighted 8 7 3 (183857/10000000), weighted 9 6 1 (206337/50000000), weighted 10 5 1 (704031/100000000), weighted 15 10 1 (15015067/100000000)]],
    ![[weighted 0 0 0 (25908097/100000000), weighted 0 9 0 (17321981/100000000), weighted 1 7 15 (21156607/100000000), weighted 1 8 15 (6961973/50000000), weighted 2 7 13 (198319/10000000), weighted 3 0 13 (1070563/50000000), weighted 14 10 2 (454319/10000000), weighted 15 9 1 (10441299/50000000)],
      [weighted 0 0 0 (18860543/100000000), weighted 1 0 14 (3427527/100000000), weighted 1 0 15 (623589/20000000), weighted 1 8 15 (12745841/25000000), weighted 14 10 2 (154911/6250000), weighted 15 9 1 (1606069/25000000), weighted 15 9 2 (396473/10000000), weighted 15 10 1 (239781/1250000)],
      [weighted 0 0 0 (8909639/50000000), weighted 0 9 1 (9101927/50000000), weighted 1 0 15 (2983761/50000000), weighted 1 8 15 (11426257/50000000), weighted 1 9 15 (19318531/100000000), weighted 2 7 14 (5555819/100000000), weighted 15 10 1 (3580023/25000000), weighted 15 11 1 (320217/10000000)]]]
private theorem box1 : CoverBound 1 (1/7) (4/7) (1/4) (1/2) := by
  apply of_controls witnesses1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem node_box0_box1 : CoverBound 1 (1/7) (4/7) 0 (1/2) := combine_u box0 box1

private def witnesses2 : Fin 3 → Fin 3 → List WeightedAtom :=
  ![![[weighted 0 0 0 (23773987/100000000), weighted 0 8 0 (71688219/100000000), weighted 3 0 13 (1597981/50000000), weighted 3 5 12 (2513129/100000000), weighted 13 0 2 (1482169/50000000), weighted 13 10 3 (339251/12500000), weighted 13 11 3 (113517/100000000), weighted 14 0 1 (262651/50000000)],
      [weighted 0 0 0 (11566499/50000000), weighted 0 8 1 (4177573/100000000), weighted 1 0 15 (2266239/100000000), weighted 1 7 15 (48443/625000), weighted 1 8 14 (10529531/100000000), weighted 1 8 15 (7333509/50000000), weighted 2 7 13 (4692167/50000000), weighted 15 9 1 (10382567/25000000)],
      [weighted 0 0 0 (8909639/50000000), weighted 0 9 1 (9101927/50000000), weighted 1 0 15 (2983761/50000000), weighted 1 8 15 (11426257/50000000), weighted 1 9 15 (19318531/100000000), weighted 2 7 14 (5555819/100000000), weighted 15 10 1 (3580023/25000000), weighted 15 11 1 (320217/10000000)]],
    ![[weighted 0 0 0 (2045629/4000000), weighted 0 8 0 (10626591/25000000), weighted 3 0 13 (2237173/50000000), weighted 3 5 12 (3518381/100000000), weighted 13 0 2 (2075037/50000000), weighted 13 10 3 (3799611/100000000), weighted 13 11 3 (39731/25000000), weighted 14 0 1 (735423/100000000)],
      [weighted 0 0 0 (53161397/100000000), weighted 0 9 0 (3224973/50000000), weighted 1 7 15 (16054007/100000000), weighted 2 6 13 (869/6250000), weighted 2 7 13 (2060501/20000000), weighted 3 0 13 (2657591/100000000), weighted 14 10 2 (12245879/100000000), weighted 15 9 1 (3265097/25000000)],
      [weighted 0 0 0 (1839221/4000000), weighted 0 9 1 (1015037/25000000), weighted 1 0 15 (8732653/100000000), weighted 1 9 15 (6238013/100000000), weighted 2 7 14 (14262617/100000000), weighted 4 6 12 (165891/6250000), weighted 14 11 2 (357907/50000000), weighted 15 10 1 (27455647/100000000)]],
    ![[weighted 0 0 0 1],
      [weighted 0 0 0 1],
      [weighted 0 0 0 1]]]
private theorem box2 : CoverBound 1 (4/7) 1 0 (1/2) := by
  apply of_controls witnesses2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem node_box0_box2 : CoverBound 1 (1/7) 1 0 (1/2) := combine_t node_box0_box1 box2

private def witnesses3 : Fin 3 → Fin 3 → List WeightedAtom :=
  ![![[weighted 0 8 2 (32201077/100000000), weighted 0 10 15 (13206479/100000000), weighted 1 8 0 (3568163/12500000), weighted 1 9 14 (1163513/25000000), weighted 2 7 14 (285071/12500000), weighted 9 9 14 (16913599/100000000), weighted 10 7 14 (4938409/100000000), weighted 11 5 15 (17110967/100000000)],
      [weighted 0 9 1 (27023373/50000000), weighted 3 6 14 (20312467/100000000), weighted 3 7 13 (322241/10000000), weighted 8 9 1 (1916583/12500000), weighted 8 10 0 (190313/100000000), weighted 10 7 15 (11797/390625), weighted 11 6 14 (1120433/5000000), weighted 12 7 12 (665509/20000000)],
      [weighted 0 8 3 (431653/3125000), weighted 1 9 15 (26818687/50000000), weighted 3 5 0 (3528117/20000000), weighted 8 8 3 (4882927/50000000), weighted 9 9 15 (4088213/100000000), weighted 10 7 15 (1525403/12500000), weighted 11 6 15 (1726009/20000000), weighted 12 6 13 (724337/100000000)]],
    ![[weighted 0 10 15 (2676289/50000000), weighted 1 8 0 (66362237/100000000), weighted 1 9 14 (3437643/20000000), weighted 8 6 4 (2455201/100000000), weighted 8 7 3 (183857/10000000), weighted 9 6 1 (206337/50000000), weighted 10 5 1 (704031/100000000), weighted 15 10 1 (15015067/100000000)],
      [weighted 0 9 1 (7929583/20000000), weighted 0 10 0 (14452973/100000000), weighted 1 9 15 (3873241/100000000), weighted 2 7 15 (2822831/20000000), weighted 2 8 14 (14635609/50000000), weighted 9 7 1 (8375389/100000000), weighted 10 6 0 (1806923/100000000), weighted 11 5 0 (340863/50000000)],
      [weighted 0 8 3 (159027/4000000), weighted 1 8 1 (22331057/100000000), weighted 1 9 15 (6841139/10000000), weighted 2 7 15 (3859741/100000000), weighted 3 5 0 (365059/20000000), weighted 10 5 2 (5505433/100000000), weighted 11 5 0 (529349/12500000), weighted 15 9 3 (392237/25000000)]],
    ![[weighted 0 0 0 (8909639/50000000), weighted 0 9 1 (9101927/50000000), weighted 1 0 15 (2983761/50000000), weighted 1 8 15 (11426257/50000000), weighted 1 9 15 (19318531/100000000), weighted 2 7 14 (5555819/100000000), weighted 15 10 1 (3580023/25000000), weighted 15 11 1 (320217/10000000)],
      [weighted 0 0 0 (7639643/100000000), weighted 0 9 1 (4780077/25000000), weighted 1 0 15 (257/3125), weighted 1 8 0 (1701927/25000000), weighted 1 9 15 (8674229/20000000), weighted 2 7 14 (928193/20000000), weighted 15 0 1 (1225763/20000000), weighted 15 11 1 (11367219/100000000)],
      [weighted 0 0 0 (622487/5000000), weighted 0 10 1 (26322027/100000000), weighted 1 0 15 (3418787/100000000), weighted 1 8 0 (3950579/100000000), weighted 1 9 0 (6863657/50000000), weighted 1 9 15 (2564103/6250000), weighted 3 0 14 (2011627/100000000), weighted 15 0 1 (671809/25000000)]]]
private theorem box3 : CoverBound 1 (1/7) (4/7) (1/2) (3/4) := by
  apply of_controls witnesses3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private def witnesses4 : Fin 3 → Fin 3 → List WeightedAtom :=
  ![![[weighted 0 8 3 (431653/3125000), weighted 1 9 15 (26818687/50000000), weighted 3 5 0 (3528117/20000000), weighted 8 8 3 (4882927/50000000), weighted 9 9 15 (4088213/100000000), weighted 10 7 15 (1525403/12500000), weighted 11 6 15 (1726009/20000000), weighted 12 6 13 (724337/100000000)],
      [weighted 1 8 1 (819821/2000000), weighted 1 9 15 (19394749/100000000), weighted 2 9 13 (4560537/100000000), weighted 3 6 15 (699077/100000000), weighted 9 10 14 (10266589/100000000), weighted 10 9 13 (3094177/100000000), weighted 11 6 15 (34089441/100000000), weighted 14 10 4 (4397761/50000000)],
      [weighted 1 9 0 (22980387/50000000), weighted 2 6 1 (6576577/50000000), weighted 3 9 12 (1876071/20000000), weighted 4 5 15 (344681/10000000), weighted 4 6 14 (7207681/100000000), weighted 9 9 0 (17457761/100000000), weighted 10 6 1 (21097223/100000000), weighted 14 6 9 (1538239/50000000)]],
    ![[weighted 0 8 3 (159027/4000000), weighted 1 8 1 (22331057/100000000), weighted 1 9 15 (6841139/10000000), weighted 2 7 15 (3859741/100000000), weighted 3 5 0 (365059/20000000), weighted 10 5 2 (5505433/100000000), weighted 11 5 0 (529349/12500000), weighted 15 9 3 (392237/25000000)],
      [weighted 1 8 1 (6244399/20000000), weighted 1 9 0 (24734603/100000000), weighted 1 9 15 (6823539/50000000), weighted 1 10 14 (2119883/10000000), weighted 2 7 0 (7545747/100000000), weighted 3 8 13 (664351/12500000), weighted 10 5 2 (5164417/100000000), weighted 10 6 1 (5112281/100000000)],
      [weighted 0 10 1 (3954403/100000000), weighted 1 9 0 (77269529/100000000), weighted 4 6 14 (10609759/100000000), weighted 7 9 4 (1487167/100000000), weighted 9 6 4 (7773039/100000000), weighted 9 9 0 (1114339/100000000), weighted 11 6 0 (1649409/50000000), weighted 12 6 14 (7925409/100000000)]],
    ![[weighted 0 0 0 (622487/5000000), weighted 0 10 1 (26322027/100000000), weighted 1 0 15 (3418787/100000000), weighted 1 8 0 (3950579/100000000), weighted 1 9 0 (6863657/50000000), weighted 1 9 15 (2564103/6250000), weighted 3 0 14 (2011627/100000000), weighted 15 0 1 (671809/25000000)],
      [weighted 0 0 0 (8327669/50000000), weighted 0 10 1 (311793/1562500), weighted 1 9 0 (44256473/100000000), weighted 1 9 15 (1998223/20000000), weighted 1 10 15 (4439521/50000000), weighted 2 8 14 (2925921/100000000), weighted 3 0 13 (435611/20000000), weighted 5 0 12 (214731/50000000)],
      [weighted 0 0 0 (1550051/20000000), weighted 0 11 1 (19148563/100000000), weighted 1 0 15 (22993/400000), weighted 1 9 0 (47683441/100000000), weighted 1 10 0 (784477/25000000), weighted 1 10 15 (8069173/50000000), weighted 2 9 14 (4133247/100000000), weighted 4 0 13 (456613/100000000)]]]
private theorem box4 : CoverBound 1 (1/7) (4/7) (3/4) 1 := by
  apply of_controls witnesses4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem node_box3_box4 : CoverBound 1 (1/7) (4/7) (1/2) 1 := combine_u box3 box4

private def witnesses5 : Fin 3 → Fin 3 → List WeightedAtom :=
  ![![[weighted 0 0 0 (8909639/50000000), weighted 0 9 1 (9101927/50000000), weighted 1 0 15 (2983761/50000000), weighted 1 8 15 (11426257/50000000), weighted 1 9 15 (19318531/100000000), weighted 2 7 14 (5555819/100000000), weighted 15 10 1 (3580023/25000000), weighted 15 11 1 (320217/10000000)],
      [weighted 0 9 1 (1093011/100000000), weighted 0 10 1 (29783913/100000000), weighted 1 0 15 (1082687/12500000), weighted 1 8 0 (300569/12500000), weighted 1 9 0 (350947/50000000), weighted 1 9 15 (2611463/5000000), weighted 2 8 14 (672289/20000000), weighted 15 0 1 (4819459/50000000)],
      [weighted 0 0 0 (1550051/20000000), weighted 0 11 1 (19148563/100000000), weighted 1 0 15 (22993/400000), weighted 1 9 0 (47683441/100000000), weighted 1 10 0 (784477/25000000), weighted 1 10 15 (8069173/50000000), weighted 2 9 14 (4133247/100000000), weighted 4 0 13 (456613/100000000)]],
    ![[weighted 0 0 0 (1839221/4000000), weighted 0 9 1 (1015037/25000000), weighted 1 0 15 (8732653/100000000), weighted 1 9 15 (6238013/100000000), weighted 2 7 14 (14262617/100000000), weighted 4 6 12 (165891/6250000), weighted 14 11 2 (357907/50000000), weighted 15 10 1 (27455647/100000000)],
      [weighted 0 0 0 (40199353/100000000), weighted 0 10 1 (5902557/25000000), weighted 1 0 15 (9121111/100000000), weighted 1 9 15 (857097/3125000), weighted 3 6 13 (915141/50000000), weighted 4 6 12 (2817053/100000000), weighted 5 0 12 (472517/100000000), weighted 14 12 2 (5034161/100000000)],
      [weighted 0 0 0 (42802579/100000000), weighted 0 10 1 (5309373/100000000), weighted 0 11 1 (18051781/100000000), weighted 1 9 0 (21191809/100000000), weighted 1 10 15 (12424341/100000000), weighted 3 0 13 (441641/10000000), weighted 3 8 13 (1473847/50000000), weighted 5 0 12 (101693/10000000)]],
    ![[weighted 0 0 0 1],
      [weighted 0 0 0 1],
      [weighted 0 0 0 1]]]
private theorem box5 : CoverBound 1 (4/7) 1 (1/2) 1 := by
  apply of_controls witnesses5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem node_box3_box5 : CoverBound 1 (1/7) 1 (1/2) 1 := combine_t node_box3_box4 box5

private theorem node_box0_box5 : CoverBound 1 (1/7) 1 0 1 := combine_u node_box0_box2 node_box3_box5

theorem largePositive : CoverBound 1 (1/7) 1 0 1 := node_box0_box5

end Tridisk.SymmetricLarge

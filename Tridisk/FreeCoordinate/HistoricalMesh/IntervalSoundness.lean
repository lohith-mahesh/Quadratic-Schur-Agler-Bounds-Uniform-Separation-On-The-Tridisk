import Tridisk.FreeCoordinate.HistoricalMesh.IntervalChecker
import Mathlib.Tactic

/-! Soundness of the integer checker and equality between cached points and the specified rational rounding formula. -/
namespace Tridisk.FreeCoordinate.HistoricalMesh.Nodes
set_option maxHeartbeats 0
private theorem e0 : quarter 0 = (1000,0) := by norm_num [quarter, rounded]
private theorem c0 : cached 0 = quarter 0 := Eq.trans rfl e0.symm
private theorem e1 : quarter 1 = (1000,18) := by norm_num [quarter, rounded]
private theorem c1 : cached 1 = quarter 1 := Eq.trans rfl e1.symm
private theorem e2 : quarter 2 = (999,36) := by norm_num [quarter, rounded]
private theorem c2 : cached 2 = quarter 2 := Eq.trans rfl e2.symm
private theorem e3 : quarter 3 = (999,54) := by norm_num [quarter, rounded]
private theorem c3 : cached 3 = quarter 3 := Eq.trans rfl e3.symm
private theorem e4 : quarter 4 = (997,71) := by norm_num [quarter, rounded]
private theorem c4 : cached 4 = quarter 4 := Eq.trans rfl e4.symm
private theorem e5 : quarter 5 = (996,89) := by norm_num [quarter, rounded]
private theorem c5 : cached 5 = quarter 5 := Eq.trans rfl e5.symm
private theorem e6 : quarter 6 = (994,107) := by norm_num [quarter, rounded]
private theorem c6 : cached 6 = quarter 6 := Eq.trans rfl e6.symm
private theorem e7 : quarter 7 = (992,125) := by norm_num [quarter, rounded]
private theorem c7 : cached 7 = quarter 7 := Eq.trans rfl e7.symm
private theorem e8 : quarter 8 = (990,142) := by norm_num [quarter, rounded]
private theorem c8 : cached 8 = quarter 8 := Eq.trans rfl e8.symm
private theorem e9 : quarter 9 = (987,160) := by norm_num [quarter, rounded]
private theorem c9 : cached 9 = quarter 9 := Eq.trans rfl e9.symm
private theorem e10 : quarter 10 = (984,177) := by norm_num [quarter, rounded]
private theorem c10 : cached 10 = quarter 10 := Eq.trans rfl e10.symm
private theorem e11 : quarter 11 = (981,195) := by norm_num [quarter, rounded]
private theorem c11 : cached 11 = quarter 11 := Eq.trans rfl e11.symm
private theorem e12 : quarter 12 = (977,212) := by norm_num [quarter, rounded]
private theorem c12 : cached 12 = quarter 12 := Eq.trans rfl e12.symm
private theorem e13 : quarter 13 = (973,229) := by norm_num [quarter, rounded]
private theorem c13 : cached 13 = quarter 13 := Eq.trans rfl e13.symm
private theorem e14 : quarter 14 = (969,246) := by norm_num [quarter, rounded]
private theorem c14 : cached 14 = quarter 14 := Eq.trans rfl e14.symm
private theorem e15 : quarter 15 = (965,263) := by norm_num [quarter, rounded]
private theorem c15 : cached 15 = quarter 15 := Eq.trans rfl e15.symm
private theorem e16 : quarter 16 = (960,280) := by norm_num [quarter, rounded]
private theorem c16 : cached 16 = quarter 16 := Eq.trans rfl e16.symm
private theorem e17 : quarter 17 = (955,297) := by norm_num [quarter, rounded]
private theorem c17 : cached 17 = quarter 17 := Eq.trans rfl e17.symm
private theorem e18 : quarter 18 = (950,313) := by norm_num [quarter, rounded]
private theorem c18 : cached 18 = quarter 18 := Eq.trans rfl e18.symm
private theorem e19 : quarter 19 = (944,330) := by norm_num [quarter, rounded]
private theorem c19 : cached 19 = quarter 19 := Eq.trans rfl e19.symm
private theorem e20 : quarter 20 = (938,346) := by norm_num [quarter, rounded]
private theorem c20 : cached 20 = quarter 20 := Eq.trans rfl e20.symm
private theorem e21 : quarter 21 = (932,362) := by norm_num [quarter, rounded]
private theorem c21 : cached 21 = quarter 21 := Eq.trans rfl e21.symm
private theorem e22 : quarter 22 = (926,378) := by norm_num [quarter, rounded]
private theorem c22 : cached 22 = quarter 22 := Eq.trans rfl e22.symm
private theorem e23 : quarter 23 = (919,394) := by norm_num [quarter, rounded]
private theorem c23 : cached 23 = quarter 23 := Eq.trans rfl e23.symm
private theorem e24 : quarter 24 = (912,410) := by norm_num [quarter, rounded]
private theorem c24 : cached 24 = quarter 24 := Eq.trans rfl e24.symm
private theorem e25 : quarter 25 = (905,425) := by norm_num [quarter, rounded]
private theorem c25 : cached 25 = quarter 25 := Eq.trans rfl e25.symm
private theorem e26 : quarter 26 = (898,441) := by norm_num [quarter, rounded]
private theorem c26 : cached 26 = quarter 26 := Eq.trans rfl e26.symm
private theorem e27 : quarter 27 = (890,456) := by norm_num [quarter, rounded]
private theorem c27 : cached 27 = quarter 27 := Eq.trans rfl e27.symm
private theorem e28 : quarter 28 = (882,471) := by norm_num [quarter, rounded]
private theorem c28 : cached 28 = quarter 28 := Eq.trans rfl e28.symm
private theorem e29 : quarter 29 = (874,485) := by norm_num [quarter, rounded]
private theorem c29 : cached 29 = quarter 29 := Eq.trans rfl e29.symm
private theorem e30 : quarter 30 = (866,500) := by norm_num [quarter, rounded]
private theorem c30 : cached 30 = quarter 30 := Eq.trans rfl e30.symm
private theorem e31 : quarter 31 = (858,514) := by norm_num [quarter, rounded]
private theorem c31 : cached 31 = quarter 31 := Eq.trans rfl e31.symm
private theorem e32 : quarter 32 = (849,528) := by norm_num [quarter, rounded]
private theorem c32 : cached 32 = quarter 32 := Eq.trans rfl e32.symm
private theorem e33 : quarter 33 = (840,542) := by norm_num [quarter, rounded]
private theorem c33 : cached 33 = quarter 33 := Eq.trans rfl e33.symm
private theorem e34 : quarter 34 = (831,556) := by norm_num [quarter, rounded]
private theorem c34 : cached 34 = quarter 34 := Eq.trans rfl e34.symm
private theorem e35 : quarter 35 = (822,569) := by norm_num [quarter, rounded]
private theorem c35 : cached 35 = quarter 35 := Eq.trans rfl e35.symm
private theorem e36 : quarter 36 = (813,583) := by norm_num [quarter, rounded]
private theorem c36 : cached 36 = quarter 36 := Eq.trans rfl e36.symm
private theorem e37 : quarter 37 = (803,596) := by norm_num [quarter, rounded]
private theorem c37 : cached 37 = quarter 37 := Eq.trans rfl e37.symm
private theorem e38 : quarter 38 = (794,609) := by norm_num [quarter, rounded]
private theorem c38 : cached 38 = quarter 38 := Eq.trans rfl e38.symm
private theorem e39 : quarter 39 = (784,621) := by norm_num [quarter, rounded]
private theorem c39 : cached 39 = quarter 39 := Eq.trans rfl e39.symm
private theorem e40 : quarter 40 = (774,633) := by norm_num [quarter, rounded]
private theorem c40 : cached 40 = quarter 40 := Eq.trans rfl e40.symm
private theorem e41 : quarter 41 = (764,646) := by norm_num [quarter, rounded]
private theorem c41 : cached 41 = quarter 41 := Eq.trans rfl e41.symm
private theorem e42 : quarter 42 = (753,658) := by norm_num [quarter, rounded]
private theorem c42 : cached 42 = quarter 42 := Eq.trans rfl e42.symm
private theorem e43 : quarter 43 = (743,669) := by norm_num [quarter, rounded]
private theorem c43 : cached 43 = quarter 43 := Eq.trans rfl e43.symm
private theorem e44 : quarter 44 = (733,681) := by norm_num [quarter, rounded]
private theorem c44 : cached 44 = quarter 44 := Eq.trans rfl e44.symm
private theorem e45 : quarter 45 = (722,692) := by norm_num [quarter, rounded]
private theorem c45 : cached 45 = quarter 45 := Eq.trans rfl e45.symm
private theorem e46 : quarter 46 = (711,703) := by norm_num [quarter, rounded]
private theorem c46 : cached 46 = quarter 46 := Eq.trans rfl e46.symm
private theorem e47 : quarter 47 = (701,714) := by norm_num [quarter, rounded]
private theorem c47 : cached 47 = quarter 47 := Eq.trans rfl e47.symm
private theorem e48 : quarter 48 = (690,724) := by norm_num [quarter, rounded]
private theorem c48 : cached 48 = quarter 48 := Eq.trans rfl e48.symm
private theorem e49 : quarter 49 = (679,734) := by norm_num [quarter, rounded]
private theorem c49 : cached 49 = quarter 49 := Eq.trans rfl e49.symm
private theorem e50 : quarter 50 = (668,744) := by norm_num [quarter, rounded]
private theorem c50 : cached 50 = quarter 50 := Eq.trans rfl e50.symm
private theorem e51 : quarter 51 = (657,754) := by norm_num [quarter, rounded]
private theorem c51 : cached 51 = quarter 51 := Eq.trans rfl e51.symm
private theorem e52 : quarter 52 = (645,764) := by norm_num [quarter, rounded]
private theorem c52 : cached 52 = quarter 52 := Eq.trans rfl e52.symm
private theorem e53 : quarter 53 = (634,773) := by norm_num [quarter, rounded]
private theorem c53 : cached 53 = quarter 53 := Eq.trans rfl e53.symm
private theorem e54 : quarter 54 = (623,782) := by norm_num [quarter, rounded]
private theorem c54 : cached 54 = quarter 54 := Eq.trans rfl e54.symm
private theorem e55 : quarter 55 = (611,791) := by norm_num [quarter, rounded]
private theorem c55 : cached 55 = quarter 55 := Eq.trans rfl e55.symm
private theorem e56 : quarter 56 = (600,800) := by norm_num [quarter, rounded]
private theorem c56 : cached 56 = quarter 56 := Eq.trans rfl e56.symm
private theorem e57 : quarter 57 = (589,808) := by norm_num [quarter, rounded]
private theorem c57 : cached 57 = quarter 57 := Eq.trans rfl e57.symm
private theorem e58 : quarter 58 = (577,817) := by norm_num [quarter, rounded]
private theorem c58 : cached 58 = quarter 58 := Eq.trans rfl e58.symm
private theorem e59 : quarter 59 = (566,825) := by norm_num [quarter, rounded]
private theorem c59 : cached 59 = quarter 59 := Eq.trans rfl e59.symm
private theorem e60 : quarter 60 = (554,833) := by norm_num [quarter, rounded]
private theorem c60 : cached 60 = quarter 60 := Eq.trans rfl e60.symm
private theorem e61 : quarter 61 = (542,840) := by norm_num [quarter, rounded]
private theorem c61 : cached 61 = quarter 61 := Eq.trans rfl e61.symm
private theorem e62 : quarter 62 = (531,847) := by norm_num [quarter, rounded]
private theorem c62 : cached 62 = quarter 62 := Eq.trans rfl e62.symm
private theorem e63 : quarter 63 = (519,855) := by norm_num [quarter, rounded]
private theorem c63 : cached 63 = quarter 63 := Eq.trans rfl e63.symm
private theorem e64 : quarter 64 = (508,862) := by norm_num [quarter, rounded]
private theorem c64 : cached 64 = quarter 64 := Eq.trans rfl e64.symm
private theorem e65 : quarter 65 = (496,868) := by norm_num [quarter, rounded]
private theorem c65 : cached 65 = quarter 65 := Eq.trans rfl e65.symm
private theorem e66 : quarter 66 = (484,875) := by norm_num [quarter, rounded]
private theorem c66 : cached 66 = quarter 66 := Eq.trans rfl e66.symm
private theorem e67 : quarter 67 = (473,881) := by norm_num [quarter, rounded]
private theorem c67 : cached 67 = quarter 67 := Eq.trans rfl e67.symm
private theorem e68 : quarter 68 = (461,887) := by norm_num [quarter, rounded]
private theorem c68 : cached 68 = quarter 68 := Eq.trans rfl e68.symm
private theorem e69 : quarter 69 = (450,893) := by norm_num [quarter, rounded]
private theorem c69 : cached 69 = quarter 69 := Eq.trans rfl e69.symm
private theorem e70 : quarter 70 = (438,899) := by norm_num [quarter, rounded]
private theorem c70 : cached 70 = quarter 70 := Eq.trans rfl e70.symm
private theorem e71 : quarter 71 = (427,904) := by norm_num [quarter, rounded]
private theorem c71 : cached 71 = quarter 71 := Eq.trans rfl e71.symm
private theorem e72 : quarter 72 = (415,910) := by norm_num [quarter, rounded]
private theorem c72 : cached 72 = quarter 72 := Eq.trans rfl e72.symm
private theorem e73 : quarter 73 = (404,915) := by norm_num [quarter, rounded]
private theorem c73 : cached 73 = quarter 73 := Eq.trans rfl e73.symm
private theorem e74 : quarter 74 = (392,920) := by norm_num [quarter, rounded]
private theorem c74 : cached 74 = quarter 74 := Eq.trans rfl e74.symm
private theorem e75 : quarter 75 = (381,925) := by norm_num [quarter, rounded]
private theorem c75 : cached 75 = quarter 75 := Eq.trans rfl e75.symm
private theorem e76 : quarter 76 = (369,929) := by norm_num [quarter, rounded]
private theorem c76 : cached 76 = quarter 76 := Eq.trans rfl e76.symm
private theorem e77 : quarter 77 = (358,934) := by norm_num [quarter, rounded]
private theorem c77 : cached 77 = quarter 77 := Eq.trans rfl e77.symm
private theorem e78 : quarter 78 = (347,938) := by norm_num [quarter, rounded]
private theorem c78 : cached 78 = quarter 78 := Eq.trans rfl e78.symm
private theorem e79 : quarter 79 = (336,942) := by norm_num [quarter, rounded]
private theorem c79 : cached 79 = quarter 79 := Eq.trans rfl e79.symm
private theorem e80 : quarter 80 = (324,946) := by norm_num [quarter, rounded]
private theorem c80 : cached 80 = quarter 80 := Eq.trans rfl e80.symm
private theorem e81 : quarter 81 = (313,950) := by norm_num [quarter, rounded]
private theorem c81 : cached 81 = quarter 81 := Eq.trans rfl e81.symm
private theorem e82 : quarter 82 = (302,953) := by norm_num [quarter, rounded]
private theorem c82 : cached 82 = quarter 82 := Eq.trans rfl e82.symm
private theorem e83 : quarter 83 = (291,957) := by norm_num [quarter, rounded]
private theorem c83 : cached 83 = quarter 83 := Eq.trans rfl e83.symm
private theorem e84 : quarter 84 = (280,960) := by norm_num [quarter, rounded]
private theorem c84 : cached 84 = quarter 84 := Eq.trans rfl e84.symm
private theorem e85 : quarter 85 = (269,963) := by norm_num [quarter, rounded]
private theorem c85 : cached 85 = quarter 85 := Eq.trans rfl e85.symm
private theorem e86 : quarter 86 = (258,966) := by norm_num [quarter, rounded]
private theorem c86 : cached 86 = quarter 86 := Eq.trans rfl e86.symm
private theorem e87 : quarter 87 = (247,969) := by norm_num [quarter, rounded]
private theorem c87 : cached 87 = quarter 87 := Eq.trans rfl e87.symm
private theorem e88 : quarter 88 = (237,972) := by norm_num [quarter, rounded]
private theorem c88 : cached 88 = quarter 88 := Eq.trans rfl e88.symm
private theorem e89 : quarter 89 = (226,974) := by norm_num [quarter, rounded]
private theorem c89 : cached 89 = quarter 89 := Eq.trans rfl e89.symm
private theorem e90 : quarter 90 = (215,977) := by norm_num [quarter, rounded]
private theorem c90 : cached 90 = quarter 90 := Eq.trans rfl e90.symm
private theorem e91 : quarter 91 = (205,979) := by norm_num [quarter, rounded]
private theorem c91 : cached 91 = quarter 91 := Eq.trans rfl e91.symm
private theorem e92 : quarter 92 = (194,981) := by norm_num [quarter, rounded]
private theorem c92 : cached 92 = quarter 92 := Eq.trans rfl e92.symm
private theorem e93 : quarter 93 = (184,983) := by norm_num [quarter, rounded]
private theorem c93 : cached 93 = quarter 93 := Eq.trans rfl e93.symm
private theorem e94 : quarter 94 = (173,985) := by norm_num [quarter, rounded]
private theorem c94 : cached 94 = quarter 94 := Eq.trans rfl e94.symm
private theorem e95 : quarter 95 = (163,987) := by norm_num [quarter, rounded]
private theorem c95 : cached 95 = quarter 95 := Eq.trans rfl e95.symm
private theorem e96 : quarter 96 = (153,988) := by norm_num [quarter, rounded]
private theorem c96 : cached 96 = quarter 96 := Eq.trans rfl e96.symm
private theorem e97 : quarter 97 = (143,990) := by norm_num [quarter, rounded]
private theorem c97 : cached 97 = quarter 97 := Eq.trans rfl e97.symm
private theorem e98 : quarter 98 = (133,991) := by norm_num [quarter, rounded]
private theorem c98 : cached 98 = quarter 98 := Eq.trans rfl e98.symm
private theorem e99 : quarter 99 = (123,992) := by norm_num [quarter, rounded]
private theorem c99 : cached 99 = quarter 99 := Eq.trans rfl e99.symm
private theorem e100 : quarter 100 = (113,994) := by norm_num [quarter, rounded]
private theorem c100 : cached 100 = quarter 100 := Eq.trans rfl e100.symm
private theorem e101 : quarter 101 = (103,995) := by norm_num [quarter, rounded]
private theorem c101 : cached 101 = quarter 101 := Eq.trans rfl e101.symm
private theorem e102 : quarter 102 = (93,996) := by norm_num [quarter, rounded]
private theorem c102 : cached 102 = quarter 102 := Eq.trans rfl e102.symm
private theorem e103 : quarter 103 = (84,997) := by norm_num [quarter, rounded]
private theorem c103 : cached 103 = quarter 103 := Eq.trans rfl e103.symm
private theorem e104 : quarter 104 = (74,997) := by norm_num [quarter, rounded]
private theorem c104 : cached 104 = quarter 104 := Eq.trans rfl e104.symm
private theorem e105 : quarter 105 = (64,998) := by norm_num [quarter, rounded]
private theorem c105 : cached 105 = quarter 105 := Eq.trans rfl e105.symm
private theorem e106 : quarter 106 = (55,998) := by norm_num [quarter, rounded]
private theorem c106 : cached 106 = quarter 106 := Eq.trans rfl e106.symm
private theorem e107 : quarter 107 = (46,999) := by norm_num [quarter, rounded]
private theorem c107 : cached 107 = quarter 107 := Eq.trans rfl e107.symm
private theorem e108 : quarter 108 = (36,999) := by norm_num [quarter, rounded]
private theorem c108 : cached 108 = quarter 108 := Eq.trans rfl e108.symm
private theorem e109 : quarter 109 = (27,1000) := by norm_num [quarter, rounded]
private theorem c109 : cached 109 = quarter 109 := Eq.trans rfl e109.symm
private theorem e110 : quarter 110 = (18,1000) := by norm_num [quarter, rounded]
private theorem c110 : cached 110 = quarter 110 := Eq.trans rfl e110.symm
private theorem e111 : quarter 111 = (9,1000) := by norm_num [quarter, rounded]
private theorem c111 : cached 111 = quarter 111 := Eq.trans rfl e111.symm
theorem cache_exact (j : Nat) (h : j < 112) : cached j = quarter j := by
  interval_cases j
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89
  · exact c90
  · exact c91
  · exact c92
  · exact c93
  · exact c94
  · exact c95
  · exact c96
  · exact c97
  · exact c98
  · exact c99
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
end Tridisk.FreeCoordinate.HistoricalMesh.Nodes

namespace Tridisk.FreeCoordinate.HistoricalMesh
theorem expand (a b c u v w : G) :
    out (gadd a u) (gadd b v) (gadd c w) = gadd (out a b c)
      (gadd (gadd (diagTerm (la a b c) 111 u)
        (gadd (diagTerm (lb a b c) 111 v) (diagTerm (lc a b c) 22 w)))
        (gadd (gscale (-225) (gmul u v))
          (gadd (gscale 180 (gmul u w)) (gscale (-180) (gmul v w))))) := by
  apply Prod.ext <;> simp only [out, la, lb, lc, diagTerm, gadd, gmul, gscale] <;> ring

theorem add_dif (a b : G) : gadd a (dif b a) = b := by
  apply Prod.ext <;> simp only [dif, gadd, gscale] <;> ring

theorem within_add {a b : I} {x y : Int} (h : within a x) (h' : within b y) :
    within (iadd a b) (x+y) := ⟨add_le_add h.1 h'.1,add_le_add h.2 h'.2⟩

theorem within_neg {a : I} {x : Int} (h : within a x) : within (ineg a) (-x) :=
  ⟨neg_le_neg h.2,neg_le_neg h.1⟩

theorem within_scale {a : I} {x s : Int} (h : within a x) : within (iscale s a) (s*x) := by
  unfold iscale
  split
  · rename_i hs
    exact ⟨mul_le_mul_of_nonneg_left h.1 hs,mul_le_mul_of_nonneg_left h.2 hs⟩
  · rename_i hs
    have hn : s ≤ 0 := by omega
    exact ⟨mul_le_mul_of_nonpos_left h.2 hn,mul_le_mul_of_nonpos_left h.1 hn⟩

theorem within_mod {a b : I} {x y : Int} (h : within a x) (h' : within b y) :
    within (imod a b) (x*y) := by
  let l := (imod a b).1
  let u := (imod a b).2
  have low (s t : Int) (h₁ : l ≤ s*b.1) (h₂ : l ≤ s*b.2) : l ≤ s*y := by
    by_cases hs : 0 ≤ s
    · exact h₁.trans (mul_le_mul_of_nonneg_left h'.1 hs)
    · exact h₂.trans (mul_le_mul_of_nonpos_left h'.2 (by omega))
  have high (s t : Int) (h₁ : s*b.1 ≤ u) (h₂ : s*b.2 ≤ u) : s*y ≤ u := by
    by_cases hs : 0 ≤ s
    · exact (mul_le_mul_of_nonneg_left h'.2 hs).trans h₂
    · exact (mul_le_mul_of_nonpos_left h'.1 (by omega)).trans h₁
  have l₁ : l ≤ a.1*y := low a.1 0 (by unfold l imod; exact (min_le_left _ _).trans (min_le_left _ _))
    (by unfold l imod; exact (min_le_left _ _).trans (min_le_right _ _))
  have l₂ : l ≤ a.2*y := low a.2 0 (by unfold l imod; exact (min_le_right _ _).trans (min_le_left _ _))
    (by unfold l imod; exact (min_le_right _ _).trans (min_le_right _ _))
  have u₁ : a.1*y ≤ u := high a.1 0 (by unfold u imod; exact (le_max_left _ _).trans (le_max_left _ _))
    (by unfold u imod; exact (le_max_right _ _).trans (le_max_left _ _))
  have u₂ : a.2*y ≤ u := high a.2 0 (by unfold u imod; exact (le_max_left _ _).trans (le_max_right _ _))
    (by unfold u imod; exact (le_max_right _ _).trans (le_max_right _ _))
  by_cases hy : 0 ≤ y
  · exact ⟨l₁.trans (mul_le_mul_of_nonneg_right h.1 hy),(mul_le_mul_of_nonneg_right h.2 hy).trans u₂⟩
  · have hn : y ≤ 0 := by omega
    exact ⟨l₂.trans (mul_le_mul_of_nonpos_right h.2 hn),(mul_le_mul_of_nonpos_right h.1 hn).trans u₁⟩

theorem rectProd_sound {a b : Rect} {u v : G} (h : rectHas a u) (k : rectHas b v) :
    rectHas (rectProd a b) (gmul u v) := by
  exact ⟨within_add (within_mod h.1 k.1) (within_neg (within_mod h.2 k.2)),
    within_add (within_mod h.1 k.2) (within_mod h.2 k.1)⟩

theorem bAdd_sound {a b : B} {p u v : G} (h : bHas a p u) (k : bHas b p v) :
    bHas (bAdd a b) p (gadd u v) := by
  refine ⟨within_add h.1 k.1,within_add h.2.1 k.2.1,?_⟩
  have he : dot p (gadd u v) = dot p u + dot p v := by simp only [dot,gadd]; ring
  rw [he]
  exact within_add h.2.2 k.2.2

theorem crossB_sound {a b : Rect} {s : Int} {p u v : G} (h : rectHas a u) (k : rectHas b v) :
    bHas (crossB s a b p) p (gscale s (gmul u v)) := by
  have e := rectProd_sound h k
  exact ⟨within_scale e.1,within_scale e.2,within_add (within_scale (within_scale e.1)) (within_scale (within_scale e.2))⟩

theorem sqBound {i : I} {x : Int} (h : within i x) : x*x ≤ absB i * absB i := by
  have a : -x ≤ absB i := (neg_le_neg h.1).trans (le_max_left _ _)
  have b : x ≤ absB i := h.2.trans (le_max_right _ _)
  by_cases hx : 0 ≤ x
  · exact mul_le_mul b b hx (hx.trans b)
  · have hn : 0 ≤ -x := by omega
    simpa only [neg_mul_neg] using mul_le_mul a a hn (hn.trans a)

theorem score_bound {p z : G} {b : B} (h : bHas b p z) :
    dot (gadd p z) (gadd p z) ≤ upperScore p b := by
  have := sqBound h.1
  have := sqBound h.2.1
  have := h.2.2.2
  simp only [upperScore, dot, gadd] at *
  nlinarith

theorem cut_covers {a : ABox} {i : Nat} (h : a.He i) :
    (cut a).1.He i ∨ (cut a).2.He i := by
  simp only [ABox.He, cut] at *
  rcases h with ⟨h1,h2⟩
  by_cases hc : i ≤ a.lo+a.len/2
  · exact Or.inl ⟨h1,hc⟩
  · exact Or.inr ⟨by omega,by omega⟩

theorem cover (b : Box) (a i j k : Nat) (h : b.He i j k) :
    (left b a).He i j k ∨ (right b a).He i j k := by
  rcases h with ⟨hi,hj,hk⟩
  rcases a with _|_|a
  · exact (cut_covers hi).imp (fun h => ⟨h,hj,hk⟩) (fun h => ⟨h,hj,hk⟩)
  · exact (cut_covers hj).imp (fun h => ⟨hi,h,hk⟩) (fun h => ⟨hi,h,hk⟩)
  · exact (cut_covers hk).imp (fun h => ⟨hi,hj,h⟩) (fun h => ⟨hi,hj,h⟩)

theorem pass_winner {b : Box} (h : b.winner = true) : b.Pass := by
  intro i j k h'
  rcases h' with ⟨hi,hj,hk⟩
  unfold Box.winner at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold ABox.He at hi hj hk
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  have hi' : i=239 := by omega
  have hj' : j=227 := by omega
  have hk' : k=26 := by omega
  subst i j k
  exact Or.inr ⟨rfl,rfl,rfl, by decide⟩

theorem allOn_sound (f : Nat → Bool) (l n j : Nat) (h : l≤j) (k : j≤l+n)
    (ha : allOn f l n = true) : f j = true := by
  induction n with
  | zero =>
    have he : j = l := by omega
    subst j
    exact ha
  | succ n ih =>
    simp only [allOn, Bool.and_eq_true] at ha
    by_cases g : j ≤ l+n
    · exact ih g ha.2
    · have he : j = l+n+1 := by omega
      rw [he]
      exact ha.1

theorem withinB_sound {a : I} {x : Int} (h : withinB a x = true) : within a x := by
  simpa only [withinB, Bool.and_eq_true, decide_eq_true_eq, within] using h

theorem checkOffset_sound (a : ABox) (r : Rect) (i : Nat) (h : a.He i)
    (hc : checkOffset a r = true) : rectHas r (off a i) := by
  have hh := allOn_sound _ _ _ _ h.1 h.2 hc
  simp only [Bool.and_eq_true] at hh
  exact ⟨withinB_sound hh.1,withinB_sound hh.2⟩

theorem checkDiag_sound (a : ABox) (s : Int) (l p : G) (r : B) (i : Nat) (h : a.He i)
    (hc : checkDiag a s l p r = true) : bHas r p (diagTerm l s (off a i)) := by
  have hh := allOn_sound _ _ _ _ h.1 h.2 hc
  simp only [Bool.and_eq_true] at hh
  exact ⟨withinB_sound hh.1.1,withinB_sound hh.1.2,withinB_sound hh.2⟩

theorem leaf_sound (box : Box) (rx ry rz : Rect) (tx ty tz : B)
    (h : leafCheck box rx ry rz tx ty tz = true) : box.Pass := by
  rcases box with ⟨a,b,c⟩
  simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hs,hrx⟩,hry⟩,hrz⟩,htx⟩,hty⟩,htz⟩
  intro i j k h
  let x := centered a
  let y := centered b
  let z := centered c
  let p := out x y z
  have dx := checkOffset_sound a rx i h.1 hrx
  have dy := checkOffset_sound b ry j h.2.1 hry
  have dz := checkOffset_sound c rz k h.2.2 hrz
  have ex := checkDiag_sound a 111 (la x y z) p tx i h.1 htx
  have ey := checkDiag_sound b 111 (lb x y z) p ty j h.2.1 hty
  have ez := checkDiag_sound c 22 (lc x y z) p tz k h.2.2 htz
  have t := bAdd_sound (bAdd_sound ex (bAdd_sound ey ez)) (bAdd_sound
    (crossB_sound (s := -225) (p := p) dx dy) (bAdd_sound
      (crossB_sound (s := 180) (p := p) dx dz) (crossB_sound (s := -180) (p := p) dy dz)))
  have he := expand x y z (off a i) (off b j) (off c k)
  simp only [off, x, y, z, add_dif] at he
  left
  unfold eval
  rw [he]
  exact (score_bound t).trans_lt hs

theorem hints_sound (b : Box) (t : Hint) (h : checkHint b t = true) : b.Pass := by
  induction t generalizing b with
  | win => exact pass_winner h
  | box rx ry rz tx ty tz => exact leaf_sound _ rx ry rz tx ty tz h
  | split a lt rt hl hr =>
    simp only [checkHint, Bool.and_eq_true] at h
    intro i j k hh
    rcases cover b a i j k hh with hL|hR
    · exact hl _ h.1 i j k hL
    · exact hr _ h.2 i j k hR
end Tridisk.FreeCoordinate.HistoricalMesh

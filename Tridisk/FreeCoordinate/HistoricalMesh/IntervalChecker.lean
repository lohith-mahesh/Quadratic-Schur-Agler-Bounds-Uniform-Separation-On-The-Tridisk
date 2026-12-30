import Init

/-! Exact integer checker for the historical rounded Cayley mesh. The checker uses only Lean core arithmetic. Proposed intervals are rechecked; the data are not assumptions. -/

namespace Tridisk.FreeCoordinate.HistoricalMesh.Nodes
abbrev G := Int × Int

def rounded (n d : Nat) := (2*n+d)/(2*d)

def quarter (j : Nat) : G :=
  let d := 12544+j*j
  (rounded (1000*(12544-j*j)) d, rounded (224000*j) d)

def cached (j : Nat) : G := (if j < 56 then (if j < 28 then (if j < 14 then (if j < 7 then (if j < 4 then (if j < 2 then (if j < 1 then (1000,0) else (1000,18)) else (if j < 3 then (999,36) else (999,54))) else (if j < 6 then (if j < 5 then (997,71) else (996,89)) else (994,107))) else (if j < 11 then (if j < 9 then (if j < 8 then (992,125) else (990,142)) else (if j < 10 then (987,160) else (984,177))) else (if j < 13 then (if j < 12 then (981,195) else (977,212)) else (973,229)))) else (if j < 21 then (if j < 18 then (if j < 16 then (if j < 15 then (969,246) else (965,263)) else (if j < 17 then (960,280) else (955,297))) else (if j < 20 then (if j < 19 then (950,313) else (944,330)) else (938,346))) else (if j < 25 then (if j < 23 then (if j < 22 then (932,362) else (926,378)) else (if j < 24 then (919,394) else (912,410))) else (if j < 27 then (if j < 26 then (905,425) else (898,441)) else (890,456))))) else (if j < 42 then (if j < 35 then (if j < 32 then (if j < 30 then (if j < 29 then (882,471) else (874,485)) else (if j < 31 then (866,500) else (858,514))) else (if j < 34 then (if j < 33 then (849,528) else (840,542)) else (831,556))) else (if j < 39 then (if j < 37 then (if j < 36 then (822,569) else (813,583)) else (if j < 38 then (803,596) else (794,609))) else (if j < 41 then (if j < 40 then (784,621) else (774,633)) else (764,646)))) else (if j < 49 then (if j < 46 then (if j < 44 then (if j < 43 then (753,658) else (743,669)) else (if j < 45 then (733,681) else (722,692))) else (if j < 48 then (if j < 47 then (711,703) else (701,714)) else (690,724))) else (if j < 53 then (if j < 51 then (if j < 50 then (679,734) else (668,744)) else (if j < 52 then (657,754) else (645,764))) else (if j < 55 then (if j < 54 then (634,773) else (623,782)) else (611,791)))))) else (if j < 84 then (if j < 70 then (if j < 63 then (if j < 60 then (if j < 58 then (if j < 57 then (600,800) else (589,808)) else (if j < 59 then (577,817) else (566,825))) else (if j < 62 then (if j < 61 then (554,833) else (542,840)) else (531,847))) else (if j < 67 then (if j < 65 then (if j < 64 then (519,855) else (508,862)) else (if j < 66 then (496,868) else (484,875))) else (if j < 69 then (if j < 68 then (473,881) else (461,887)) else (450,893)))) else (if j < 77 then (if j < 74 then (if j < 72 then (if j < 71 then (438,899) else (427,904)) else (if j < 73 then (415,910) else (404,915))) else (if j < 76 then (if j < 75 then (392,920) else (381,925)) else (369,929))) else (if j < 81 then (if j < 79 then (if j < 78 then (358,934) else (347,938)) else (if j < 80 then (336,942) else (324,946))) else (if j < 83 then (if j < 82 then (313,950) else (302,953)) else (291,957))))) else (if j < 98 then (if j < 91 then (if j < 88 then (if j < 86 then (if j < 85 then (280,960) else (269,963)) else (if j < 87 then (258,966) else (247,969))) else (if j < 90 then (if j < 89 then (237,972) else (226,974)) else (215,977))) else (if j < 95 then (if j < 93 then (if j < 92 then (205,979) else (194,981)) else (if j < 94 then (184,983) else (173,985))) else (if j < 97 then (if j < 96 then (163,987) else (153,988)) else (143,990)))) else (if j < 105 then (if j < 102 then (if j < 100 then (if j < 99 then (133,991) else (123,992)) else (if j < 101 then (113,994) else (103,995))) else (if j < 104 then (if j < 103 then (93,996) else (84,997)) else (74,997))) else (if j < 109 then (if j < 107 then (if j < 106 then (64,998) else (55,998)) else (if j < 108 then (46,999) else (36,999))) else (if j < 111 then (if j < 110 then (27,1000) else (18,1000)) else (9,1000)))))))
end Tridisk.FreeCoordinate.HistoricalMesh.Nodes

namespace Tridisk.FreeCoordinate.HistoricalMesh
abbrev G := Int × Int

def gadd (a b : G) : G := (a.1+b.1,a.2+b.2)

def gscale (s : Int) (a : G) : G := (s*a.1,s*a.2)

def gmul (a b : G) : G := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

def dot (a b : G) : Int := a.1*b.1+a.2*b.2

def out (a b c : G) : G :=
  gadd (167000000,0) (gadd (gscale (-407000) (gadd a b))
    (gadd (gscale 111 (gadd (gmul a a) (gmul b b)))
      (gadd (gscale 22 (gmul c c))
        (gadd (gscale (-225) (gmul a b)) (gscale 180 (gmul (gadd a (gscale (-1) b)) c))))))

def la (a b c : G) : G := gadd (-407000,0) (gadd (gscale 222 a) (gadd (gscale (-225) b) (gscale 180 c)))

def lb (a b c : G) : G := gadd (-407000,0) (gadd (gscale 222 b) (gadd (gscale (-225) a) (gscale (-180) c)))

def lc (a b c : G) : G := gadd (gscale 44 c) (gadd (gscale 180 a) (gscale (-180) b))

def diagTerm (l : G) (s : Int) (u : G) : G := gadd (gmul l u) (gscale s (gmul u u))

def dif (a b : G) : G := gadd a (gscale (-1) b)

def node (i : Nat) : G :=
  let g := Tridisk.FreeCoordinate.HistoricalMesh.Nodes.cached (i % 112)
  match i / 112 with
  | 0 => g
  | 1 => (-g.2,g.1)
  | 2 => (-g.1,-g.2)
  | _ => (g.2,-g.1)

abbrev I := Int × Int

def within (i : I) (x : Int) := i.1 ≤ x ∧ x ≤ i.2

def iadd (a b : I) : I := (a.1+b.1,a.2+b.2)

def ineg (a : I) : I := (-a.2,-a.1)

def iscale (s : Int) (a : I) : I := if 0 ≤ s then (s*a.1,s*a.2) else (s*a.2,s*a.1)

def imod (a b : I) : I :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))

abbrev Rect := I × I

def rectHas (r : Rect) (z : G) := within r.1 z.1 ∧ within r.2 z.2

def rectProd (a b : Rect) : Rect :=
  (iadd (imod a.1 b.1) (ineg (imod a.2 b.2)),iadd (imod a.1 b.2) (imod a.2 b.1))

abbrev B := I × I × I

def bHas (b : B) (p z : G) := within b.1 z.1 ∧ within b.2.1 z.2 ∧ within b.2.2 (dot p z)

def bAdd (a b : B) : B := (iadd a.1 b.1,iadd a.2.1 b.2.1,iadd a.2.2 b.2.2)

def crossB (s : Int) (a b : Rect) (p : G) : B :=
  let e := rectProd a b
  let x := iscale s e.1
  let y := iscale s e.2
  (x,y,iadd (iscale p.1 x) (iscale p.2 y))

def absB (i : I) : Int := max (-i.1) i.2

def upperScore (p : G) (b : B) : Int :=
  dot p p + 2*b.2.2.2 + absB b.1 * absB b.1 + absB b.2.1 * absB b.2.1

structure ABox where
  lo : Nat
  len : Nat

def ABox.He (a : ABox) (i : Nat) : Prop := a.lo ≤ i ∧ i ≤ a.lo+a.len

abbrev Box := ABox × ABox × ABox

def Box.He (b : Box) (i j k : Nat) : Prop := b.1.He i ∧ b.2.1.He j ∧ b.2.2.He k

def centered (a : ABox) := node (a.lo+a.len/2)

def off (a : ABox) (i : Nat) := dif (node i) (centered a)

def eval (i j k : Nat) : Int := let p := out (node i) (node j) (node k); dot p p

def maximum : Int := 1001417997133949585

def Box.winner (b : Box) : Bool :=
  b.1.lo == 239 && b.2.1.lo == 227 && b.2.2.lo == 26 &&
  b.1.len == 0 && b.2.1.len == 0 && b.2.2.len == 0

def Box.Pass (b : Box) : Prop := ∀ i j k, b.He i j k →
    eval i j k < maximum ∨ (i=239 ∧ j=227 ∧ k=26 ∧ eval i j k = maximum)

def cut (a : ABox) : ABox × ABox :=
  (⟨a.lo,a.len/2⟩,⟨a.lo+a.len/2+1,a.len-(a.len/2+1)⟩)

def left (b : Box) : Nat → Box
  | 0 => ((cut b.1).1,b.2.1,b.2.2)
  | 1 => (b.1,(cut b.2.1).1,b.2.2)
  | _ => (b.1,b.2.1,(cut b.2.2).1)

def right (b : Box) : Nat → Box
  | 0 => ((cut b.1).2,b.2.1,b.2.2)
  | 1 => (b.1,(cut b.2.1).2,b.2.2)
  | _ => (b.1,b.2.1,(cut b.2.2).2)

def qua (q₁ q₂ q₃ : Nat) : Box := (⟨112*q₁,111⟩,⟨112*q₂,111⟩,⟨112*q₃,111⟩)

def allOn (f : Nat → Bool) (l : Nat) : Nat → Bool
  | 0 => f l
  | n+1 => f (l+n+1) && allOn f l n

def withinB (a : I) (x : Int) : Bool := decide (a.1≤x) && decide (x≤a.2)

def checkOffset (a : ABox) (r : Rect) : Bool :=
  allOn (fun i => let d := off a i; withinB r.1 d.1 && withinB r.2 d.2) a.lo a.len

def checkDiag (a : ABox) (s : Int) (l p : G) (r : B) : Bool :=
  allOn (fun i => let d := diagTerm l s (off a i)
                  withinB r.1 d.1 && withinB r.2.1 d.2 && withinB r.2.2 (dot p d)) a.lo a.len

def leafCheck (box : Box) (rx ry rz : Rect) (tx ty tz : B) : Bool :=
  let (a,b,c) := box
  let (x,y,z) := (centered a,centered b,centered c)
  let p := out x y z
  decide (upperScore p
    (bAdd (bAdd tx (bAdd ty tz)) (bAdd (crossB (-225) rx ry p)
      (bAdd (crossB 180 rx rz p) (crossB (-180) ry rz p)))) < maximum) &&
    checkOffset a rx && checkOffset b ry && checkOffset c rz &&
    checkDiag a 111 (la x y z) p tx && checkDiag b 111 (lb x y z) p ty &&
      checkDiag c 22 (lc x y z) p tz

inductive Hint where
  | win
  | box (rx ry rz : Rect) (tx ty tz : B)
  | split (axis : Nat) (lt rt : Hint)

def checkHint (b : Box) : Hint → Bool
  | .win => b.winner
  | .box rx ry rz tx ty tz => leafCheck b rx ry rz tx ty tz
  | .split a lt rt => checkHint (left b a) lt && checkHint (right b a) rt
end Tridisk.FreeCoordinate.HistoricalMesh

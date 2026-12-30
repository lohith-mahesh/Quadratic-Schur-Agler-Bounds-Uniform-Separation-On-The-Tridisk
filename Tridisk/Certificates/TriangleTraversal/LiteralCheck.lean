import Tridisk.Certificates.TriangleTraversal.Join

/-! Combine the original traversal's verified rejections and child boxes.
The literal boxes are hints: neither the box data nor the counts are assumed. -/

namespace Tridisk.Certificates.TriangleDerivativeChecks

theorem acceptedLeaves_join_boxes {t : Test} {n l r : ℕ} {B L R : Box 3}
    (leftCount : acceptedLeaves t n L = some l)
    (rightCount : acceptedLeaves t n R = some r)
    (reject : accept t B = false)
    (leftBox : child B false = L)
    (rightBox : child B true = R) :
    acceptedLeaves t (n+1) B = some (l+r) :=
  acceptedLeaves_join reject (leftBox.symm ▸ leftCount) (rightBox.symm ▸ rightCount)

macro "check_triangle_leaf" : tactic =>
  `(tactic| (rw [← fastLeaves_eq]; decide +kernel))

macro "join_triangle_counts " l:term ", " r:term : tactic =>
  `(tactic| exact acceptedLeaves_join_boxes $l $r
    (by rw [← fastAccept_eq]; decide +kernel)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl))

end Tridisk.Certificates.TriangleDerivativeChecks

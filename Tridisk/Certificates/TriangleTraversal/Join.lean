import Tridisk.Certificates.TriangleDerivativeChecks

/-! The count bridge preserves the traversal's early acceptance, split
axis, and floor midpoint. -/

namespace Tridisk.Certificates.TriangleDerivativeChecks

def child (B : Box 3) (right : Bool) : Box 3 :=
  let i := splitAxis B
  let I := B i
  let mid := (I.lower + I.upper) / 2
  Function.update B i (if right then ⟨mid, I.upper⟩ else ⟨I.lower, mid⟩)

theorem acceptedLeaves_join {t : Test} {n l r : ℕ} {B : Box 3}
    (h : accept t B = false)
    (hl : acceptedLeaves t n (child B false) = some l)
    (hr : acceptedLeaves t n (child B true) = some r) :
    acceptedLeaves t (n+1) B = some (l+r) := by
  have hf : ¬ accept t B = true := by simp [h]
  simp only [acceptedLeaves, hf, if_false]
  change (do
    let x ← acceptedLeaves t n (child B false)
    let y ← acceptedLeaves t n (child B true)
    return x+y) = some (l+r)
  simp [hl, hr]

end Tridisk.Certificates.TriangleDerivativeChecks

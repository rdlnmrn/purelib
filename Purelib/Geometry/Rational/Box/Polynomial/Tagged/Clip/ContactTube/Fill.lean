module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Mask
public import Purelib.Geometry.Rational.Box.Segment
-- Read the literal original clock and pivot windows of the stored box.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Partition
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.Ring

/-! # Contact chord fillings outside their retained uncertainty ribbons -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth)

/-- Affine interpolation of clock and pivot gives the literal physical chord of the original points. -/
public theorem point_affine (firstTime lastTime firstPivot lastPivot parameter : Rational) :
    point piece (firstTime + parameter * (lastTime - firstTime))
        (firstPivot + parameter * (lastPivot - firstPivot)) =
      Affine.line (point piece firstTime firstPivot) (point piece lastTime lastPivot - point piece firstTime firstPivot)
        parameter := by
  let forward := piece.forwardClock
  let axis := (piece.port false).axis
  change fiberPoint axis (orientedValue forward (firstTime + parameter * (lastTime - firstTime)))
      (firstPivot + parameter * (lastPivot - firstPivot)) =
    Affine.line (fiberPoint axis (orientedValue forward firstTime) firstPivot)
      (fiberPoint axis (orientedValue forward lastTime) lastPivot -
        fiberPoint axis (orientedValue forward firstTime) firstPivot) parameter
  apply Basic.ext <;> cases axis <;> cases forward <;>
    simp only [-eq_self, -iff_self, fiberPoint, Axis.replace, orientedValue, Affine.line,
      Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

namespace Tube

variable {piece} {window : Bounds} {rootDepth : Nat} (tube : Tube piece window rootDepth)

/-- The pivot of an original fiber point in the tube belongs to the same retained pivot ribbon. -/
public theorem pivot_mem {time parameter : Rational}
    (inside : tube.box.Contains (point piece time parameter)) : tube.pivot.Contains parameter := by
  unfold box tubeBox point at inside
  simp only at inside
  cases axis : (piece.port false).axis <;> rw [axis] at inside
  · exact ⟨inside.1, inside.2.1⟩
  · exact ⟨inside.2.2.1, inside.2.2.2⟩

/-- The directed affine chord keeps precisely the original clip side away from the retained ribbon.

Both chord endpoints belong to the same paid tube. A point of the local
filling compares its physical pivot coordinate with the interpolated
pivot at the same original clock. The forbidden band is the original
uncertainty box, whose content is paid by the tube schedule.
-/
public theorem affine_kept_iff (clock : piece.Clock) (windowInside : window.Refines (clock.fullSpan piece))
    {firstTime lastTime firstPivot lastPivot parameter pivot : Rational}
    (firstTimeInside : window.Contains firstTime) (lastTimeInside : window.Contains lastTime)
    (firstInside : tube.box.Contains (point piece firstTime firstPivot))
    (lastInside : tube.box.Contains (point piece lastTime lastPivot))
    (part : 0 ≤ parameter ∧ parameter ≤ 1) (pivotInside : (pivotSpan piece).Contains pivot)
    (outside : pivot < tube.pivot.lower ∨ tube.pivot.upper < pivot) :
    let time := firstTime + parameter * (lastTime - firstTime)
    let crossing := firstPivot + parameter * (lastPivot - firstPivot)
    clipValue model (point piece time pivot) ≤ 0 ↔
      (if (piece.port false).rising then pivot ≤ crossing else crossing ≤ pivot) := by
  let time := firstTime + parameter * (lastTime - firstTime)
  let crossing := firstPivot + parameter * (lastPivot - firstPivot)
  have timeInside : window.Contains time := Box.coordinate_between firstTimeInside lastTimeInside part
  have retained : tube.pivot.Contains crossing := Box.coordinate_between (tube.pivot_mem firstInside)
    (tube.pivot_mem lastInside) part
  have agreement := tube.clipValue_nonpos_iff clock windowInside timeInside pivotInside outside
  refine agreement.trans ?_
  cases rising : (piece.port false).rising
  · rw [ite_eq_right (by decide +kernel : ¬ (false : Bool) = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)]
    refine ⟨fun above => (retained.2.trans_lt above).le, fun kept => ?_⟩
    rcases outside with below | above
    · exact False.elim (((retained.1.trans kept).trans_lt below).false)
    · exact above
  · rw [ite_eq_left (rfl : true = true), ite_eq_left (rfl : true = true)]
    refine ⟨fun below => (below.trans_le retained.1).le, fun kept => ?_⟩
    rcases outside with below | above
    · exact below
    · exact False.elim ((above.trans_le (kept.trans retained.2)).false)

end Tube

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Clock
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber.Motion
-- The signed secant in the original entry port specializes the common fiber proof.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports

/-! # Motion of actual retained points in the original admitted contact leaf -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (piece : ContactPiece cell depth)

/-- The actual entry pivot separates both original residuals from their measured transverse displacement. -/
public def motionBound (first last : Canonical) : Rational :=
  let axis := (piece.port false).axis
  let gap := Fraction.abs (axis.other.read last - axis.other.read first)
  let size := (FiberRanges.ofBox model cell.sample.box axis.other).secants.magnitude
  let residuals := Fraction.abs (clipValue model first) + Fraction.abs (clipValue model last)
  max gap ((residuals + gap * size) / (piece.portDerivativeRange false).lower)

/-- The exact original two Cartesian displacements are paid by the same actual residual and secant readings.

A sweep uses its admitted pivot ranges. A turn uses the actual entry-axis
ranges in its retained corner evidence. Both specialize the same ordered
fiber argument, including exact midpoint observations without rational zero.
-/
public theorem motionBound_paid {first last : Canonical}
    (firstInside : cell.sample.box.Contains first) (lastInside : cell.sample.box.Contains last) :
    max (Fraction.abs (last.re - first.re)) (Fraction.abs (last.im - first.im)) ≤ motionBound piece first last := by
  have pivot :
      let axis := (piece.port false).axis
      let gap := Fraction.abs (axis.other.read last - axis.other.read first)
      Fraction.abs (axis.read last - axis.read first) ≤
        (Fraction.abs (clipValue model first) + Fraction.abs (clipValue model last) +
          gap * (FiberRanges.ofBox model cell.sample.box axis.other).secants.magnitude) /
            (piece.portDerivativeRange false).lower := by
    cases piece with
    | sweep axis arc =>
      exact arc.sweep.ranges.coordinateMotion_le arc.sweep.rising arc.sweep.regular firstInside lastInside
    | turn saved =>
      simp only [-eq_self, -iff_self, ContactPiece.port, ContactPiece.portDerivativeRange,
        ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)]
      cases axis : saved.turn.entryAxis with
      | x =>
        exact saved.turn.horizontal.ranges.coordinateMotion_le saved.turn.horizontal.rising
          saved.turn.horizontal.regular firstInside lastInside
      | y =>
        exact saved.turn.vertical.ranges.coordinateMotion_le saved.turn.vertical.rising
          saved.turn.vertical.regular firstInside lastInside
  unfold motionBound
  dsimp only
  let axis := (piece.port false).axis
  have coordinates : max (Fraction.abs (last.re - first.re)) (Fraction.abs (last.im - first.im)) =
      max (Fraction.abs (axis.other.read last - axis.other.read first))
        (Fraction.abs (axis.read last - axis.read first)) := by
    cases axis with
    | x => exact Basic.max_comm _ _
    | y => rfl
  rw [coordinates]
  exact Basic.max_le (Basic.le_max_left _ _) (pivot.trans (Basic.le_max_right _ _))

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece

module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Original Cartesian face portions in the boundary of a clipped filling -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- One increasing-coordinate portion of an original Cartesian box's oriented boundary. -/
public structure FillingSide (box : Box) where
  /-- The physical axis varying along the original side. -/
  axis : Axis
  /-- The normal coordinate is fixed at this face of the original box. -/
  upper : Bool
  /-- The unchanged increasing physical coordinates of the retained portion. -/
  span : Bounds
  /-- The portion stays on the original box face. -/
  within : span.Refines (axisSpan axis box)

namespace FillingSide

variable {box other : Box} (side : FillingSide box)

/-- The fixed transverse value comes from the exact original Cartesian face. -/
@[expose] public def clock : Rational := faceCoordinate side.axis.other box side.upper

/-- The original physical point at the same increasing coordinate. -/
@[expose] public def point (parameter : Rational) : Canonical := fiberPoint side.axis side.clock parameter

/-- The counterclockwise Cartesian orientation relative to the increasing physical coordinate. -/
@[expose] public def increasing : Bool :=
  match side.axis with
  | .x => !side.upper
  | .y => side.upper

/-- The interval endpoints and all intervening original tags remain on their original face. -/
public theorem point_inside {parameter : Rational} (inside : side.span.Contains parameter) :
    box.Contains (side.point parameter) := by
  have across : (axisSpan side.axis.other box).Contains side.clock := by
    unfold clock faceCoordinate
    cases side.upper
    · exact ⟨le_rfl, (axisSpan side.axis.other box).valid⟩
    · exact ⟨(axisSpan side.axis.other box).valid, le_rfl⟩
  exact fiberPoint_mem across ⟨side.within.1.trans inside.1, inside.2.trans side.within.2⟩

/-- Keep the original face and replace only its retained coordinate support by an exact subinterval. -/
@[expose] public def restrict (span : Bounds) (inside : span.Refines side.span) : FillingSide box :=
  ⟨side.axis, side.upper, span, ⟨side.within.1.trans inside.1, inside.2.trans side.within.2⟩⟩

/-- Read a signed coefficient with the same original increasing Cartesian tags in both orientations. -/
@[expose] public def flux (depth : Nat) (coefficient : Axis → Canonical → Rational) : Rational :=
  orientedValue side.increasing (ClockCell.taggedReading (ClockCell.dyadic side.span depth)
    (fun parameter => coefficient side.axis (side.point parameter)))

/-- Opposite original faces on the same physical line and interval cancel on the same dyadic tags. -/
public theorem flux_cancel (mate : FillingSide other) (axis : side.axis = mate.axis)
    (fixed : side.clock = mate.clock) (opposed : mate.upper = !side.upper)
    (same : side.span = mate.span) (depth : Nat) (coefficient : Axis → Canonical → Rational) :
    side.flux depth coefficient + mate.flux depth coefficient = 0 := by
  let first := ClockCell.taggedReading (ClockCell.dyadic side.span depth)
    (fun parameter => coefficient side.axis (side.point parameter))
  let last := ClockCell.taggedReading (ClockCell.dyadic mate.span depth)
    (fun parameter => coefficient mate.axis (mate.point parameter))
  have readings : first = last := by
    unfold first last point
    rw [axis, fixed, same]
  change orientedValue side.increasing first + orientedValue mate.increasing last = 0
  rw [← readings]
  unfold increasing
  rw [← axis, opposed]
  cases side.axis <;> cases side.upper <;>
    simp only [-eq_self, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- The complete physical face of the original box supplies an unchanged retained side. -/
@[expose] public def ofBoxFace (box : Box) (axis : Axis) (upper : Bool) : FillingSide box :=
  ⟨axis, upper, axisSpan axis box, ⟨le_rfl, le_rfl⟩⟩

end FillingSide

namespace ContactPiece.Clock

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth rootDepth : Nat}
variable (piece : ContactPiece cell contactDepth) (clock : piece.Clock)
variable {window : Bounds}

/-- The original kept Cartesian wall restricted to a window of the original physical clock. -/
@[expose] public def keptWall (inside : window.Refines (clock.fullSpan piece)) :
    FillingSide cell.sample.box := by
  let axis := (piece.port false).axis.other
  let span := orientedRange piece.forwardClock window
  have lowerInside : (clock.fullSpan piece).Contains window.lower := ⟨inside.1, window.valid.trans inside.2⟩
  have upperInside : (clock.fullSpan piece).Contains window.upper := ⟨inside.1.trans window.valid, inside.2⟩
  have first := coordinate_inside piece clock lowerInside
  have last := coordinate_inside piece clock upperInside
  refine ⟨axis, !(piece.port false).rising, span, ?_⟩
  unfold span coordinate at *
  cases h : piece.forwardClock <;> rw [h] at first last
  · exact ⟨last.1, first.2⟩
  · exact ⟨first.1, last.2⟩

/-- The original Cartesian wall orientation is opposite its forward clock. -/
public theorem keptWall_increasing (inside : window.Refines (clock.fullSpan piece)) :
    (keptWall piece clock inside).increasing = !piece.forwardClock := by
  change (match (piece.port false).axis.other with
    | .x => !(!(piece.port false).rising)
    | .y => !(piece.port false).rising) = !piece.forwardClock
  unfold ContactPiece.forwardClock
  dsimp only
  generalize (piece.port false).axis = axis
  generalize (piece.port false).rising = rising
  cases axis <;> cases rising <;> rfl

/-- The original longitudinal wall point is exactly the filled window's constant kept Cartesian pivot. -/
public theorem keptWall_point (inside : window.Refines (clock.fullSpan piece)) (time : Rational) :
    (keptWall piece clock inside).point (coordinate piece time) =
      Clock.point piece time (faceCoordinate (piece.port false).axis cell.sample.box (!(piece.port false).rising)) := by
  let actual := cell.sample.box
  change fiberPoint (piece.port false).axis.other
      (faceCoordinate (piece.port false).axis.other.other actual (!(piece.port false).rising))
      (coordinate piece time) =
    fiberPoint (piece.port false).axis (coordinate piece time)
      (faceCoordinate (piece.port false).axis actual (!(piece.port false).rising))
  generalize (coordinate piece time) = parameter
  generalize (piece.port false).axis = axis
  cases axis <;> rfl

/-- The certain filled window's constant kept wall is a genuine portion of its original Cartesian leaf face. -/
@[expose] public def FilledWindow.longitudinal (_saved : FilledWindow piece window rootDepth)
    (inside : window.Refines (clock.fullSpan piece)) : FillingSide cell.sample.box :=
  keptWall piece clock inside

/-- The original regular filled window uses the kept wall's unchanged physical orientation. -/
public theorem FilledWindow.longitudinal_increasing (saved : FilledWindow piece window rootDepth)
    (inside : window.Refines (clock.fullSpan piece)) :
    (saved.longitudinal piece clock inside).increasing = !piece.forwardClock :=
  keptWall_increasing piece clock inside

/-- The same original filled window reads the literal unchanged point on its kept wall. -/
public theorem FilledWindow.longitudinal_point (saved : FilledWindow piece window rootDepth)
    (inside : window.Refines (clock.fullSpan piece)) (time : Rational) :
    (saved.longitudinal piece clock inside).point (coordinate piece time) =
      Clock.point piece time (faceCoordinate (piece.port false).axis cell.sample.box (!(piece.port false).rising)) :=
  keptWall_point piece clock inside time

end ContactPiece.Clock

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

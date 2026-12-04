module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftWord
-- Retain the original structural turn fold at the same indices in the proof.
-- Reuse the original tangent half-plane's exact axis convention and retained arc comparison.
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentFrameGridCycle
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentHalfPlane

/-! # Exact signed turn readback to the original tangent half-plane -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison (RaySquare)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

namespace ContactChordWord

variable {level height : Sparse Rational 2} {grid : Quadrature} {first last : Canonical} {inside : List Canonical}

attribute [local irreducible] contactFrameJet in
/-- The genuine linked raw scan equals the original direct scan in its actual strict tangent half-plane. -/
public theorem rawTurn_eq (actual : ContactChordWord level height grid last first inside) (axis : Axis)
    (forward : Bool) (initial : 0 < orientedValue forward (axis.read (clipTangent level first)))
    (middle : ∀ tag ∈ inside, 0 < orientedValue forward (axis.read (clipTangent level tag)))
    (terminal : 0 < orientedValue forward (axis.read (clipTangent level last))) :
    rawTurn actual = (portComparison axis forward (clipTangent level first) (clipTangent level last)
      initial terminal).val.traversal.turn := by
  induction inside generalizing first with
  | nil =>
    let direct : Comparison (Comparison.raySegment (contactRawRay level first) (contactRawRay level last)) 1 :=
      (portComparison axis forward (clipTangent level first) (clipTangent level last) initial terminal).val
    let raw : Comparison (Comparison.raySegment (contactRawRay level first) (contactRawRay level last)) 1 := actual.raw
    change raw.traversal.turn = direct.traversal.turn
    exact Comparison.turn_eq raw direct
  | cons next tail retained =>
    let scan := actual.1
    let later := actual.2
    have nextPositive := middle next List.mem_cons_self
    have tailPositive := fun tag member => middle tag (List.Mem.tail next member)
    let direct := (portComparison axis forward (clipTangent level first) (clipTangent level last)
      initial terminal).val
    let head : Comparison (Comparison.raySegment (contactRawRay level first) (contactRawRay level next)) 1 :=
      (portComparison axis forward (clipTangent level first) (clipTangent level next) initial nextPositive).val
    have headTurn := Comparison.turn_eq (RaySquare.raw scan) head
    change Lifted.compose (RaySquare.raw scan).traversal.turn (rawTurn later) = direct.traversal.turn
    rw [retained later nextPositive tailPositive, headTurn]
    exact portComparison_compose axis forward (clipTangent level first) (clipTangent level next)
      (clipTangent level last) initial nextPositive terminal

end ContactChordWord

/-- The same affine path has the same lift under either retained scan. -/
private theorem turn_eq_of_edges {before after : PolynomialEdge} (equal : before = after)
    (first : Comparison before (1 : Rational)) (last : Comparison after (1 : Rational)) :
    first.traversal.turn = last.traversal.turn := by
  cases equal
  exact first.turn_eq last

namespace ContactArcSchedule

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (saved : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)
variable {height : Sparse Rational 2} {grid : Quadrature}

/-- Each completed source word keeps the exact lifted turn of the original native tangent chord. -/
public theorem chordWord_rawTurn (actual : ContactChordWord level height grid
    (piece.port true).tag (piece.port false).tag saved.chordInteriorTags) :
    ContactChordWord.rawTurn actual = (contactTangentComparison piece).val.traversal.turn := by
  let initial := (piece.port false).tag
  let terminal := (piece.port true).tag
  let axis := (piece.port false).axis.other
  have startInside := piece.port_point_inside false (piece.port false).midpoint_inside
  have finishInside := piece.port_point_inside true (piece.port true).midpoint_inside
  have startPos := contactTangent_entry_pos piece initial startInside
  have finishPos := contactTangent_entry_pos piece terminal finishInside
  have same := ContactChordWord.rawTurn_eq actual axis piece.forwardClock startPos
    (fun tag member => contactTangent_entry_pos piece tag (saved.chordInteriorTags_inside member)) finishPos
  let chord : Comparison (Comparison.raySegment (contactRawRay level initial) (contactRawRay level terminal)) 1 :=
    (portComparison axis piece.forwardClock (clipTangent level initial) (clipTangent level terminal)
      startPos finishPos).val
  have sameEdge : Comparison.raySegment (contactRawRay level initial) (contactRawRay level terminal) =
      contactTangentEdge piece :=
    (contactTangentEdge_eq_raySegment piece).symm
  exact same.trans (turn_eq_of_edges sameEdge chord (contactTangentComparison piece).val)

end ContactArcSchedule

end Purelib.Geometry.Surfaces.Implicit.Graph

module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CutSeam
public import Purelib.Geometry.Space.Box.Partition.Segment.Fan

/-! # One enclosure for all rational rays across an original cut seam -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentPiece)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}

set_option genInjectivity false in
/-- The three original cut-plane corners are enclosed by both selected original cells.

The two corresponding banks retain finite original geometry independent
of the point or bracket subsequently read along any ray of the same fan.
-/
public structure CutFan (input : SectionInput box) (axis : Fin 3) (coordinate : Rational)
    (corners : Fin 3 → Fin 3 → Rational) (left right : Index input.partition) where
  /-- Each displayed corner reads the specified original cut coordinate. -/
  onCut : ∀ corner, corners corner axis = coordinate
  /-- The exact three original corner tests in the first cell. -/
  first : ∀ corner, SegmentPiece.FanCornerFits input.partition left corners corner
  /-- The exact three original corner tests in the second cell. -/
  last : ∀ corner, SegmentPiece.FanCornerFits input.partition right corners corner

set_option genInjectivity false in
/-- The original two-sided enclosure check succeeds or identifies a rejected original corner. -/
public inductive CutFanOutcome (input : SectionInput box) (axis : Fin 3) (coordinate : Rational)
    (corners : Fin 3 → Fin 3 → Rational) (left right : Index input.partition) where
  /-- A selected actual fan corner fails the first original cell's geometry. -/
  | leftCorner (corner : Fin 3) (failure : ¬ SegmentPiece.FanCornerFits input.partition left corners corner)
  /-- The first cell accepted all corners and a selected one fails the second original cell. -/
  | rightCorner (first : ∀ corner, SegmentPiece.FanCornerFits input.partition left corners corner)
      (corner : Fin 3) (failure : ¬ SegmentPiece.FanCornerFits input.partition right corners corner)
  /-- Both original tetrahedra enclose every rational ray in the displayed cut fan. -/
  | enclosed (saved : CutFan input axis coordinate corners left right)

/-- Check the two actual tetrahedra at the three displayed cut corners. -/
public def checkCutFan (input : SectionInput box) (axis : Fin 3) (coordinate : Rational)
    (corners : Fin 3 → Fin 3 → Rational) (onCut : ∀ corner, corners corner axis = coordinate)
    (left right : Index input.partition) : CutFanOutcome input axis coordinate corners left right :=
  match SegmentPiece.checkFan input.partition left corners with
  | .invalid corner failure => .leftCorner corner failure
  | .valid first =>
    match SegmentPiece.checkFan input.partition right corners with
    | .invalid corner failure => .rightCorner first corner failure
    | .valid last => .enclosed ⟨onCut, first, last⟩

namespace CutFan

variable {axis : Fin 3} {coordinate : Rational} {corners : Fin 3 → Fin 3 → Rational}
  {left right : Index input.partition}

/-- Read one physical sample independently from both original cells without repeating the enclosure check. -/
public def locate (fan : CutFan input axis coordinate corners left right) (prepared : Prepared input equation)
    (edge time : Rational) (edgeWithin : 0 ≤ edge ∧ edge ≤ 1) (timeWithin : 0 ≤ time ∧ time ≤ 1)
    (covered : ratAbs (equation.eval (SegmentPiece.fanPoint corners edge time)) < prepared.clearance.margin) :
    CutSeam prepared axis coordinate (corners 0) (SegmentPiece.fanEnd corners edge) left right time :=
  let first := SegmentPiece.fanPiece left corners fan.first edge edgeWithin
  let last := SegmentPiece.fanPiece right corners fan.last edge edgeWithin
  prepared.locateCutSeam (fan.onCut 0)
    (SegmentPiece.fanEnd_on_plane corners edge axis coordinate (fan.onCut 1) (fan.onCut 2))
    first last time timeWithin covered

end CutFan
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

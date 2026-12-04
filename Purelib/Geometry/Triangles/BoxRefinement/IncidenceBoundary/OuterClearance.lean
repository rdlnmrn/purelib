module

public import Purelib.Geometry.Rational.Box.Segment.Position
public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Check
import Purelib.Geometry.Rational.Box.Hull
import Purelib.Geometry.Rational.Box.Point

/-! # Exact hull checks for the retained outer edges of an indexed planar source -/

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Hull (hull hull_contains_left hull_contains_right)
open Purelib.Geometry.Rational.Box.Point (pointBox pointBox_contains)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {faces : List CoordinateTriangle} {outer : List (IndexedSide faces)} {target : Box}

/-- The coordinatewise hull of the exact ordered endpoints of one original side. -/
public def IndexedSide.endpointHull (side : IndexedSide faces) : Box :=
  let ends := sourceCoordinates faces side.val
  hull (pointBox ends.1) (pointBox ends.2)

/-- A separated endpoint hull excludes the complete original closed edge from the target. -/
public theorem IndexedSide.excludes_target (side : IndexedSide faces)
    (clear : side.endpointHull.Separated target) {query : Canonical}
    (position : DiagonalCrossing.SegmentPosition query (sourceCoordinates faces side.val).1
      (sourceCoordinates faces side.val).2) : ¬ target.Contains query :=
  clear.excludes_segment (hull_contains_left (pointBox_contains _)) (hull_contains_right (pointBox_contains _)) position

/-- Retain the actual result at every original outer side index. -/
public abbrev OuterClearance (outer : List (IndexedSide faces)) (target : Box) :=
  DependentVector fun index : Fin outer.length => Decidable ((outer.get index).endpointHull.Separated target)

namespace OuterClearance

/-- Compute each strict gap once, preserving even those outer sides whose hulls may meet the target. -/
public def build (outer : List (IndexedSide faces)) (target : Box) : OuterClearance outer target :=
  DependentVector.ofFn fun index => Box.separatedDecidable (outer.get index).endpointHull target

/-- Check the same retained original outer sides and preserve the first failed hull test. -/
public def verify (saved : OuterClearance outer target) :
    FiniteCheck (fun index : Fin outer.length => (outer.get index).endpointHull.Separated target) :=
  letI : DecidablePred (fun index : Fin outer.length => (outer.get index).endpointHull.Separated target) :=
    fun index => saved.get index
  FiniteCheck.check _

/-- The completed finite hull checks give the original pointwise outer-edge exclusion. -/
public theorem all_exclude
    (clear : ∀ index : Fin outer.length, (outer.get index).endpointHull.Separated target)
    (side : IndexedSide faces) (member : side ∈ outer) (query : Canonical)
    (position : DiagonalCrossing.SegmentPosition query (sourceCoordinates faces side.val).1
      (sourceCoordinates faces side.val).2) :
    ¬ target.Contains query := by
  obtain ⟨index, atIndex⟩ := List.mem_iff_get.mp member
  exact side.excludes_target (atIndex ▸ clear index) position

end OuterClearance

end Purelib.Geometry.Triangles.BoxRefinement

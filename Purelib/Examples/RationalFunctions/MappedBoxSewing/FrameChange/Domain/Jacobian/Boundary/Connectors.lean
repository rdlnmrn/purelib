module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core

public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.List.Permutation
import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Polynomial.Bounds.Horner
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Traces.Sources.Chords.Anchors
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Reversal)
namespace Connectors

open Purelib.Data.List

/-- Read the exact horizontal coordinate of the original side or following corner occurrence. -/
public abbrev horizontal (kind : Bool) (side : Fin 4) : Sparse Rational 2 :=
  Bool.casesOn kind (sideCoordinates side 0) ((Corner.fields.get side).coordinates 0)

/-- Read the same retained vertical coordinate for each signed physical occurrence. -/
public abbrev vertical (kind : Bool) (side : Fin 4) : Sparse Rational 2 :=
  Bool.casesOn kind (sideCoordinates side 1) ((Corner.fields.get side).coordinates 1)

/-- Read the original horizontal Horner cache without rebuilding either grid family. -/
public abbrev horizontalBounds (kind : Bool) (side : Fin 4) : Horner :=
  Bool.casesOn kind (sideHorizontal side) (Corner.fields.get side).horizontalBounds

/-- Read the original vertical Horner cache at the same retained occurrence. -/
public abbrev verticalBounds (kind : Bool) (side : Fin 4) : Horner :=
  Bool.casesOn kind (sideVertical side) (Corner.fields.get side).verticalBounds

/-- Read the true positive image payment of the same side or corner grid. -/
public abbrev floor (kind : Bool) (side : Fin 4) : Rational :=
  Bool.casesOn kind Jacobian.floor (Corner.floor side)

/-- The actual grid family preserves all original coordinate, bound and floor indices. -/
public abbrev Prepared (kind : Bool) (side : Fin 4) := Grid.Prepared Box.unit
  (horizontal kind side) (vertical kind side) (horizontalBounds kind side) (verticalBounds kind side) (floor kind side)

/-- Read each same original prepared physical-side or corner grid. -/
public abbrev prepared (kind : Bool) (side : Fin 4) : Prepared kind side :=
  Bool.casesOn (motive := fun kind => Prepared kind side) kind (sideGrid side) (cornerGrid side)

/-- Read the retained original filling at its exact physical occurrence. -/
@[expose] public def filling (kind : Bool) (side : Fin 4) : Grid.Filled (prepared kind side) :=
  Bool.casesOn (motive := fun kind => Grid.Filled (prepared kind side)) kind
    (sideFillings.get side) (cornerFillings.get side)

/-- Read the same retained box-side decomposition, preserving its original leaf list. -/
@[expose] public def decomposition (kind : Bool) (side : Fin 4) :
    PreparedBoxPartitions.SideDecomposition (prepared kind side).actualDepth :=
  Bool.casesOn (motive := fun kind => PreparedBoxPartitions.SideDecomposition (prepared kind side).actualDepth) kind
    (sideDecompositions.get side) (cornerDecompositions.get side)

/-- Read the original ordered four boundary-code words at the same retained leaf bound. -/
@[expose] public def codes (kind : Bool) (side : Fin 4) :
    VectorData (List (Fin (prepared kind side).leaves.length)) 4 :=
  Bool.casesOn (motive := fun kind => VectorData (List (Fin (prepared kind side).leaves.length)) 4) kind
    (sideCodes.get side) (cornerCodes.get side)

/-- Read each retained original boundary-slot word without repeating checked incidence construction. -/
@[expose] public def slots (kind : Bool) (side : Fin 4) :
    VectorData (List (Fin (filling kind side).realization.mesh.triangulation.boundary.length)) 4 :=
  Bool.casesOn (motive := fun kind =>
    VectorData (List (Fin (filling kind side).realization.mesh.triangulation.boundary.length)) 4) kind
    (sideSlots.get side) (cornerSlots.get side)

/-- Read the complete actual whole-side comparison tuple at its same retained grid occurrence. -/
@[expose]
public def whole (kind : Bool) (side : Fin 4) : Grid.WholeSides (horizontal kind side) (vertical kind side) Box.unit :=
  Bool.casesOn (motive := fun kind => Grid.WholeSides (horizontal kind side) (vertical kind side) Box.unit) kind
    (sideWhole.get side) (cornerWhole.get side)

/-- Retain the actual alternating physical-side and following-corner occurrence order. -/
@[expose] public def word : List (Bool × Fin 4) :=
  [(false, 0), (true, 0), (false, 1), (true, 1), (false, 2), (true, 2), (false, 3), (true, 3)]

/-- Follow each actual physical side by its corner and each corner by the next original physical side. -/
@[expose] public def successor (item : Bool × Fin 4) : Bool × Fin 4 :=
  Bool.casesOn item.1 (true, item.2) (false, Sewing.following item.2)

/-- Actual successor incidence permutes the same ordered occurrences and multiplicities constructively. -/
private theorem successor_order : List.Perm (word.map successor) word := by
  change List.Perm
    [(true, 0), (false, 1), (true, 1), (false, 2), (true, 2), (false, 3), (true, 3), (false, 0)]
    [(false, 0), (true, 0), (false, 1), (true, 1), (false, 2), (true, 2), (false, 3), (true, 3)]
  exact Purelib.Data.List.Permutation.symm (Purelib.Data.List.Permutation.move_head (false, (0 : Fin 4))
    [(true, 0), (false, 1), (true, 1), (false, 2), (true, 2), (false, 3), (true, 3)] [])

/-- Read the actual positive clearing-square ratio for each reflected connector pair. -/
private def ratio (item : Bool × Fin 4) (time : Rational) : Rational :=
  Bool.casesOn item.1 (leavingRatio item.2 time) (1 / enteringRatio item.2 time)

/-- The same whole-side bank retains every original independent comparison's literal unit interval. -/
public theorem interval_unit (kind : Bool) (side boundary : Fin 4) :
    ((whole kind side).comparisons.get boundary).interval.lower = 0 ∧
      ((whole kind side).comparisons.get boundary).interval.upper = 1 :=
  ⟨((whole kind side).comparisons.get boundary).start_eq.trans ((whole kind side).unit boundary).1,
    ((whole kind side).comparisons.get boundary).stop_eq.trans ((whole kind side).unit boundary).2⟩

/-- Genuine side/corner incidence and both positive clearing factors give the full reflected connector geometry. -/
private theorem reflected (item : Bool × Fin 4) (time : Rational) :
    0 < ratio item time ∧
      Path.value ((whole (successor item).1 (successor item).2).edges 0) (1 : Rational) time =
        Pair.scale (ratio item time)
          (Path.value ((whole item.1 item.2).edges 2) (1 : Rational) (1 - time)) := by
  rcases item with ⟨kind, side⟩
  cases kind
  · exact leaving_scaled side time
  · exact entering_scaled side time

/-- Actual eight-grid fillings cancel their reflected connectors and retain the complete nonconstant reference fold.

Every physical side and corner keeps its independent scans, checked
incidence and original raw reversal. The reflected relations are derived
from actual chart geometry with both denominator squares; no proposed
count, turn, Euler or source balance is supplied.
-/
public theorem filled_sum :
    Lifted.sum (by decide) (fun item : Bool × Fin 4 =>
      ((whole item.1 item.2).comparisons.get 1).traversal.turn) word =
      Lifted.sum (by decide) (fun item : Bool × Fin 4 =>
        ((whole item.1 item.2).comparisons.get 3).traversal.turn) word ∧
    ∀ item : Bool × Fin 4, ((whole (successor item).1 (successor item).2).edges 0).doubledWinding =
      -((whole item.1 item.2).edges 2).doubledWinding := by
  apply Grid.Filled.closed_connector_sum (by decide) word (fun _ => Box.unit)
    (fun item => horizontal item.1 item.2) (fun item => vertical item.1 item.2)
    (fun item => horizontalBounds item.1 item.2) (fun item => verticalBounds item.1 item.2)
    (fun item => floor item.1 item.2) (fun item => prepared item.1 item.2)
    (fun item => filling item.1 item.2) (fun item => (filling item.1 item.2).originalComparisons)
    (fun _ => Cycle.proper)
    (fun item => by rcases item with ⟨kind, side⟩; cases kind
                    · exact (sidePrepared side).property
                    · exact (Corner.prepared.get side).property)
    (fun item => decomposition item.1 item.2)
    (fun item => by rcases item with ⟨kind, side⟩; cases kind
                    · exact side_decomposed side
                    · exact corner_decomposed side)
    (fun item => codes item.1 item.2)
    (fun item => by rcases item with ⟨kind, side⟩; cases kind
                    · exact side_codes_original side
                    · exact corner_codes_original side)
    (fun item => slots item.1 item.2)
    (fun item boundary => by rcases item with ⟨kind, side⟩; cases kind
                             · exact side_selected side boundary
                             · exact corner_selected side boundary)
    (fun item => (whole item.1 item.2).edges 0) (fun item => (whole item.1 item.2).edges 1)
    (fun item => (whole item.1 item.2).edges 2) (fun item => (whole item.1 item.2).edges 3)
    (fun item => (whole item.1 item.2).comparisons.get 0)
    (fun item => (whole item.1 item.2).comparisons.get 1)
    (fun item => (whole item.1 item.2).comparisons.get 2)
    (fun item => (whole item.1 item.2).comparisons.get 3)
    (fun item => (whole item.1 item.2).backward)
    (fun item => (whole item.1 item.2).unit 0) (fun item => (whole item.1 item.2).unit 1)
    (fun item => (whole item.1 item.2).unit 2) (fun item => (whole item.1 item.2).unit 3)
    (fun item time => (whole item.1 item.2).value 0 time)
    (fun item time => (whole item.1 item.2).value 1 time)
    (fun item time => (whole item.1 item.2).value 2 time)
    (fun item time => by
      change Path.value ((whole item.1 item.2).edges 3) (1 : Rational) time = _
      have parameters := Grid.WholeSides.unit_parameters
      rewrite [Grid.WholeSides.value, parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2]
      exact congrArg (fun point : Canonical =>
        let actual := Grid.image (horizontal item.1 item.2) (vertical item.1 item.2) point
        (⟨actual.x, actual.y⟩ : Pair Rational 1))
        (Affine.line_reverse (⟨0, 1⟩ : Canonical) ⟨0, 0⟩ time))
    (fun item => (whole item.1 item.2).backward_original)
    successor successor_order (fun _ => 1) ratio
    (fun item => by rewrite [(interval_unit (successor item).1 (successor item).2 0).1,
                            (interval_unit item.1 item.2 2).2]; decide)
    (fun item => by rewrite [(interval_unit (successor item).1 (successor item).2 0).2,
                            (interval_unit item.1 item.2 2).1]; decide)
    (fun item time _ => (reflected item time).1)
    (fun item time _ => (reflected item time).2)

end Connectors

end Jacobian.Boundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

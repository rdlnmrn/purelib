module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.PerimeterGeometryTurns
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationStripsRawReadings
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationRawReference

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationFilling

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Perimeter
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.NominalBoundary

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Data.List.Path
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.NominalBoundary

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Jacobian.Boundary.PhysicalSources

/-- The original checked component orbit retains the four physical boundary cells in their true source order. -/
private theorem physical_cell_order : ComponentSources.order =
    Cycle.word.map (fun side => boundaryCells.get side) := by
  have zero := BoundaryWord.cell_side (0 : Fin 4)
  have one := BoundaryWord.cell_side (1 : Fin 4)
  have two := BoundaryWord.cell_side (2 : Fin 4)
  have three := BoundaryWord.cell_side (3 : Fin 4)
  change ComponentSources.cell 2 = boundaryCells.get 0 at zero
  change ComponentSources.cell 3 = boundaryCells.get 1 at one
  change ComponentSources.cell 0 = boundaryCells.get 2 at two
  change ComponentSources.cell 1 = boundaryCells.get 3 at three
  change [ComponentSources.cell 2, ComponentSources.cell 3, ComponentSources.cell 0, ComponentSources.cell 1] =
    [boundaryCells.get 0, boundaryCells.get 1, boundaryCells.get 2, boundaryCells.get 3]
  exact congrArg₂ List.cons zero (congrArg₂ List.cons one
    (congrArg₂ List.cons two (congrArg₂ List.cons three rfl)))

/-- The same complete nominal corner refinement reads its corresponding actual raw native corner turn. -/
private theorem corner_native_turn (side : Fin 4) :
    (corners.get (boundaryCells.get side)).refinement.turn = Interpolation.boundaryTurn true side 3 :=
  (corners.get (boundaryCells.get side)).refinement_turn.trans
    ((exterior_vertex_turn side).symm.trans (Interpolation.raw_corner_turn side).symm)

/-- Each retained nominal row keeps its actual seam displacement and corresponding raw native corner lift. -/
private theorem row_native_turn (side : Fin 4) : (rows.get (boundaryCells.get side)).2.turn =
    Lifted.compose (coordinates.get (boundaryCells.get side)).2.turn (Interpolation.boundaryTurn true side 3) :=
  (Seam.Filling.BoundaryCache.rows_turn cached rays ray_original corners coordinates (boundaryCells.get side)).trans
    (congrArg (Lifted.compose (coordinates.get (boundaryCells.get side)).2.turn)
      ((exterior_vertex_turn side).symm.trans (Interpolation.raw_corner_turn side).symm))

/-- The same nominal boundary-corner inventory reads the actual raw native eight-fold in its retained orbit order.

The genuine inverse traversal fixes each ordered boundary-cell occurrence.
The original opposite-ray interior complement identifies each physical
reference turn with its own surface vertex contribution; no proposed
Euler, winding or source-output relation is supplied.
-/
private theorem boundary_raw_turn :
    Lifted.sum common.positive (fun target =>
      (Expression.boundaryTurning (orders := Quadrilateral.orders)
        (Quadrilateral.surface.boundaryFinish
          (ComponentSources.boundary.traversal.backward target)).val).evaluate common)
      (ComponentSources.component.orbit.nodesAfter ComponentSources.cut) = Interpolation.nativeFold 3 := by
  let read := fun cell => (Expression.boundaryTurning (orders := Quadrilateral.orders)
    (Quadrilateral.surface.boundaryFinish cell).val).evaluate common
  have mapped := (Lifted.sum_map common.positive read ComponentSources.boundary.traversal.backward
    ComponentSources.after).symm
  have order := (congrArg (Lifted.sum common.positive read) ComponentSources.source_order).trans
    (congrArg (Lifted.sum common.positive read) physical_cell_order)
  have arranged := Lifted.sum_map common.positive read (fun side => boundaryCells.get side) Cycle.word
  have corners := Lifted.sum_congr common.positive Cycle.word
    (fun side => read (boundaryCells.get side))
    (fun side => (referenceScans.get side).traversal.turn)
    (fun side _ => (exterior_vertex_turn side).symm)
  exact mapped.trans (order.trans
    (arranged.trans (corners.trans Interpolation.raw_reference_turn.symm)))

/-- The nominal component keeps its genuine developed seam plus the same native ten-word displacement. -/
private theorem component_native_turn : component.2.2.turn = Lifted.compose
    (BoundaryWord.component.2.1.displacement BoundaryWord.arcs) Perimeter.whole.2.turn :=
  developed_turn.trans (congrArg
    (Lifted.compose (BoundaryWord.component.2.1.displacement BoundaryWord.arcs))
      (boundary_raw_turn.trans Perimeter.whole_raw_native.symm))

/-- The actual native ten-word lift is the nominal component displacement with its full developed seam removed. -/
public theorem native_nominal_residual : Perimeter.whole.2.turn = Lifted.compose component.2.2.turn
    (BoundaryWord.component.2.1.displacement BoundaryWord.arcs).inverse := by
  have actual := congrArg
    (fun turn => Lifted.compose turn (BoundaryWord.component.2.1.displacement BoundaryWord.arcs).inverse)
    component_native_turn
  have cancelled : Lifted.compose
      (Lifted.compose (BoundaryWord.component.2.1.displacement BoundaryWord.arcs) Perimeter.whole.2.turn)
      (BoundaryWord.component.2.1.displacement BoundaryWord.arcs).inverse = Perimeter.whole.2.turn := by
    rewrite [Lifted.compose_comm (BoundaryWord.component.2.1.displacement BoundaryWord.arcs) Perimeter.whole.2.turn,
      Lifted.compose_assoc, Lifted.compose_inverse, Lifted.compose_zero]
    rfl
  exact (actual.trans cancelled).symm

/-- Both actual count inventories retain the complete nominal developed residual and its original carry. -/
private theorem native_nominal_charge : Perimeter.whole.2.crossings =
    (Lifted.compose component.2.2.turn
      (BoundaryWord.component.2.1.displacement BoundaryWord.arcs).inverse).winding :=
  congrArg Lifted.winding (Perimeter.whole_integer_turn.symm.trans native_nominal_residual)

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Traces.Sources.Chords

/-- The same completed native source controller reads the genuine nominal component-minus-developed full lift.

The actual component's full-corner, reversal, half and seam realizations
remain its nominal parents. The physical native word retains all original
programmes, endpoint observations and period units. Only the derived full
lift and integer equation transport its already completed source controller.
-/
private def native_source_meaning : NamedEquivalent Perimeter.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      ((Lifted.compose component.2.2.turn
        (BoundaryWord.component.2.1.displacement BoundaryWord.arcs).inverse).winding : Canonical))
      Anchors.canonicalFolds.1).name :=
  Eq.ndrec (motive := fun count : Int => NamedEquivalent Perimeter.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) Anchors.canonicalFolds.1).name)
      Perimeter.source_period native_nominal_charge

end Jacobian.Boundary.SurfaceReference.NativeFrame.NominalBoundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

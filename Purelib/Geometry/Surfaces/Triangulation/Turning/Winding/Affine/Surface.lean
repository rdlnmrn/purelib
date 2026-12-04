module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine.Face
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine.Links
import Purelib.Data.List.Filter

/-! # Exact exterior winding of the original checked affine surface -/

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.AffineRays

open Purelib.Data.Fin (Check)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {points : Fin vertexCount → Point Rational} {saved : AffineRays points 1 owner}
  {surface : Manifold gluing orders}

set_option genInjectivity false in
/-- The original finite exterior corner scans over a complete accepted affine fan bank.

Each scan uses its original incoming and outgoing physical velocities.
The boundary slot remains the original incoming occurrence. Its cached
successor selects the correct next source corner on the same manifold.
-/
public structure ExteriorScans (readings : LinkReadings saved surface) (accepted : readings.Accepted)
    (positive : (0 : Rational) < 1) where
  /-- The complete retained exterior scan on each original incoming boundary slot. -/
  values : DependentVector (fun cell : Fin owner.boundary.length =>
    Comparison (cornerEdge points (LinkReadings.exteriorLink surface cell)) 1)
  /-- Each retained entry is the actual scan assembled from the same checked original link. -/
  original : ∀ cell, values.get cell = readings.exteriorScan accepted positive cell

namespace ExteriorScans

variable {readings : LinkReadings saved surface} {accepted : readings.Accepted}
  {positive : (0 : Rational) < 1}

/-- Materialize the exact original affine exterior sources once in their original occurrence slots. -/
public def ofLinks (readings : LinkReadings saved surface) (accepted : readings.Accepted)
    (positive : (0 : Rational) < 1) : ExteriorScans readings accepted positive :=
  let read := readings.exteriorScan accepted positive
  ⟨DependentVector.ofFn read, DependentVector.ofFn_get read⟩

/-- The same retained original exterior corner sources fold to the Euler winding.

Every straight affine side has constant direction. The actual bounded
affine face dissection therefore supplies zero excess, and every original
vertex's independent geometric cut check supplies its closed or open term.
-/
public theorem winding (scans : ExteriorScans readings accepted positive) (boundary : BoundaryComponents surface) :
    Lifted.sum positive (fun cell => (scans.values.get cell).traversal.turn)
      (boundary.decomposition.components.flatMap (fun component => component.nodes)) =
      Lifted.integerTurns positive owner.eulerCharacteristic := by
  let sectors := sectorTurn positive saved.outgoing saved.backwards
  let smooth := fun _ : Corner owner => Lifted.zero positive
  have closed (vertex : Fin vertexCount) (member : vertex ∈ surface.interiorVertices) :
      Lifted.sum positive sectors (orders vertex).corners = Lifted.fullTurn positive :=
    readings.closed_turns accepted positive vertex (Filter.mem_filter.mp member).2
  have opened (cell : Fin owner.boundary.length) :
      (scans.values.get cell).traversal.turn = Lifted.compose (Lifted.halfTurn positive)
        (Lifted.sum positive sectors
          (orders (surface.boundaryStart (surface.nextBoundary cell)).val).corners).inverse :=
    (congrArg (fun scan => scan.traversal.turn) (scans.original cell)).trans
      (readings.exteriorScan_turn accepted positive cell)
  have excess := Lifted.sum_congr positive (List.ofFn fun face : Fin faceCount => face)
    (fun face => Lifted.compose (Lifted.sum positive sectors (Corner.faceEnumeration owner face))
      (Lifted.halfTurn positive).inverse) (fun _ => Lifted.zero positive) (by
        intro face _
        rw [saved.face_turns positive face]
        exact Lifted.compose_inverse _)
  have smooth_eq : Lifted.sum positive smooth surface.incidence.boundaryCorners =
      Lifted.sum positive (fun face => Lifted.compose
        (Lifted.sum positive sectors (Corner.faceEnumeration owner face)) (Lifted.halfTurn positive).inverse)
        (List.ofFn fun face : Fin faceCount => face) :=
    (Lifted.sum_zero positive surface.incidence.boundaryCorners).trans
      ((excess.trans (Lifted.sum_zero positive _)).symm)
  have euler := boundary_winding_eq_euler positive surface (CornerEnumeration.ofManifold surface) boundary
    sectors smooth (fun cell => (scans.values.get cell).traversal.turn) closed opened smooth_eq
  have smoothZero := Lifted.sum_zero positive (boundary.decomposition.components.flatMap fun component =>
    component.nodes)
  change Lifted.compose (Lifted.sum positive _ _) (Lifted.sum positive (fun _ => Lifted.zero positive) _) = _ at euler
  rw [smoothZero, Lifted.compose_zero] at euler
  exact euler

end ExteriorScans

namespace LinkReadings

/-- Read an exterior corner directly from the same original finite vertex fan.

This is the exact signed lift of the original connector scan. Evaluation
uses the retained rays and original link order, so a caller who needs only
the lift can skip materializing the independent polynomial scanner.
-/
public def exteriorTurn (_readings : LinkReadings saved surface) (positive : (0 : Rational) < 1)
    (cell : Fin owner.boundary.length) : Lifted 1 :=
  let vertex := (surface.boundaryStart (surface.nextBoundary cell)).val
  Lifted.compose (Lifted.halfTurn positive)
    (Lifted.sum positive (sectorTurn positive saved.outgoing saved.backwards) (orders vertex).corners).inverse

/-- The direct exterior ray fold is the exact original affine connector's independently scanned lift. -/
public theorem exteriorTurn_eq_scan (readings : LinkReadings saved surface) (accepted : readings.Accepted)
    (positive : (0 : Rational) < 1) (cell : Fin owner.boundary.length) :
    readings.exteriorTurn positive cell = (readings.exteriorScan accepted positive cell).traversal.turn :=
  (readings.exteriorScan_turn accepted positive cell).symm

/-- The original exterior ray folds give the independently counted Euler winding on accepted geometry. -/
public theorem exteriorWinding (readings : LinkReadings saved surface) (accepted : readings.Accepted)
    (positive : (0 : Rational) < 1) (boundary : BoundaryComponents surface) :
    Lifted.sum positive (readings.exteriorTurn positive)
      (boundary.decomposition.components.flatMap (fun component => component.nodes)) =
      Lifted.integerTurns positive owner.eulerCharacteristic := by
  let scans := ExteriorScans.ofLinks readings accepted positive
  have compared := Lifted.sum_congr positive
    (boundary.decomposition.components.flatMap fun component => component.nodes)
    (readings.exteriorTurn positive) (fun cell => (scans.values.get cell).traversal.turn) (by
      intro cell _
      exact (readings.exteriorTurn_eq_scan accepted positive cell).trans
        (congrArg (fun scan => scan.traversal.turn) (scans.original cell)).symm)
  exact compared.trans (scans.winding boundary)

end LinkReadings

end Purelib.Geometry.Surfaces.Triangulation.Turning.AffineRays

module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Vertex.Germ
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex
import Purelib.Data.Vector.Basic

/-! # Genuine original chart overlaps into a common chart at each mesh vertex -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Surfaces.Atlas (Chart Transition)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex (Column)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}

set_option genInjectivity false in
/-- A common chart containing the original physical image of one mesh vertex.

The positive metric is admitted at that image's actual common coordinate.
The stored coefficient expressions belong to this same selected field.
-/
public structure VertexChart (mesh : Mesh original charts vertices faces) (vertex : Fin vertices) where
  /-- The original common coordinate domain. -/
  domain : Point Rational → Prop
  /-- The original common physical region. -/
  region : Ambient → Prop
  /-- The forward position map of the common chart. -/
  position : Point Rational → Ambient
  /-- The inverse coordinates of the common chart. -/
  coordinates : Ambient → Point Rational
  /-- The coordinate and position maps are actual inverses on their original domains. -/
  chart : Chart position coordinates domain region
  /-- The chart contains the physical vertex determined by its original link. -/
  inside : region (mesh.vertexImage vertex)
  /-- The same common metric field used at every incident occurrence. -/
  metric : Field
  /-- The original coefficient partials of the common field. -/
  expressions : Field.Expressions metric
  /-- The common field is admitted at the exact common coordinate of this vertex. -/
  admitted : metric.Admitted (coordinates (mesh.vertexImage vertex))

namespace VertexChart

/-- The actual common coordinate of the mesh vertex. -/
public abbrev point {vertex : Fin vertices} (chart : VertexChart mesh vertex) :=
  chart.coordinates (mesh.vertexImage vertex)

end VertexChart

set_option genInjectivity false in
/-- The original native-to-common chart transition and its positively oriented endpoint germ.

The derivative is indexed by that same rational overlap program. Its
pointwise metric identity is at the original native vertex and the actual
common coordinate of the same physical vertex.
-/
public structure CornerTransition (corner : Corner mesh.owner) (common : VertexChart mesh corner.vertex) where
  /-- The actual rational overlap from this occurrence's original chart. -/
  map : RationalMap
  /-- Agreement of the actual map with the common inverse coordinates on the overlap. -/
  transition : Transition (charts.position (mesh.source corner.face)) common.coordinates
    (charts.triangles (mesh.source corner.face)).Contains common.region map
  /-- The derivative bank of the same map. -/
  expressions : RationalMap.Expressions map
  /-- The retained original endpoint is admitted by this rational derivative bank. -/
  admitted : expressions.Admitted (mesh.cornerPoint corner)
  /-- The exact original endpoint derivative and image. -/
  datum : RationalMap.Differential expressions (mesh.cornerPoint corner) admitted
  /-- At this endpoint the overlap preserves orientation. -/
  positive : 0 < datum.factor
  /-- The exact original native Gram is the differential pullback of the selected common metric. -/
  pullback : (mesh.cornerMetric corner).formAt (mesh.cornerPoint corner) =
    (common.metric.formAt common.point).pullback datum.jacobian

set_option genInjectivity false in
/-- The actual common vertex charts and original overlap germs of a mesh.

This data uses the original half-edge occurrence codes through their corner
owners. Each incident corner refers to the same selected chart at its
physical vertex.
-/
public structure VertexChartProgram (mesh : Mesh original charts vertices faces) where
  /-- The common chart belonging to each original mesh vertex. -/
  common : ∀ vertex, VertexChart mesh vertex
  /-- The original native-to-common transition germ of each mesh corner. -/
  corners : ∀ corner, CornerTransition corner (common corner.vertex)

namespace VertexChartProgram

variable (program : VertexChartProgram mesh)

/-- Cache the common coordinate of every original mesh vertex. -/
@[noinline] public def points : VectorData (Point Rational) vertices :=
  vectorOfFn fun vertex => (program.common vertex).point

/-- Each common point comes from its original physical vertex and common inverse chart. -/
public theorem pointOriginal (vertex : Fin vertices) :
    program.points vertex = (program.common vertex).point :=
  vectorOfFn_apply _ vertex

/-- The admitted common form at each original retained coordinate. -/
public theorem commonAdmitted (vertex : Fin vertices) :
    (program.common vertex).metric.Admitted (program.points vertex) :=
  Eq.mpr (congrArg (program.common vertex).metric.Admitted (program.pointOriginal vertex))
    (program.common vertex).admitted

/-- The complete common datum bank keeps the exact cached common coordinates. -/
public abbrev CommonData :=
  DependentVector fun vertex => Field.Differential (program.common vertex).metric
    (program.points vertex) (program.commonAdmitted vertex)

/-- Calculate the common metric datum at each original vertex once. -/
@[noinline] public def commonData : program.CommonData :=
  DependentVector.ofFn fun vertex =>
    let chart := program.common vertex
    let exactDatum := Field.Differential.ofPoint chart.expressions chart.point chart.admitted
    (Eq.ndrec (motive := fun point => PSigma fun h : chart.metric.Admitted point =>
      Field.Differential chart.metric point h) ⟨chart.admitted, exactDatum⟩ (program.pointOriginal vertex).symm).2

/-- The retained actual endpoint image is the same common coordinate as the stored mesh vertex. -/
private theorem mapImage_eq (corner : Corner mesh.owner) :
    (program.corners corner).datum.image = program.points corner.vertex := by
  let face : Fin faces := corner.face
  let position := charts.position (mesh.source face)
  let point := mesh.cornerPoint corner
  let common := program.common corner.vertex
  have atVertex : position point = mesh.vertexImage corner.vertex := mesh.cornerImage_eq_vertexImage corner
  have inCommon : common.region (position point) :=
    Eq.mpr (congrArg common.region atVertex) common.inside
  exact ((program.corners corner).datum.image_eq.trans
    (((program.corners corner).transition.coordinates point (mesh.cornerInside corner) inCommon).trans
      (congrArg common.coordinates atVertex))).trans (program.pointOriginal corner.vertex).symm

/-- Read the common datum at the exact image indexed by this transition. -/
private def target (shared : program.CommonData) (corner : Corner mesh.owner) :
    let field := (program.common corner.vertex).metric
    let point := (program.corners corner).datum.image
    PSigma fun admitted : field.Admitted point => Field.Differential field point admitted :=
  Eq.ndrec (motive := fun point => PSigma fun h : (program.common corner.vertex).metric.Admitted point =>
    Field.Differential (program.common corner.vertex).metric point h)
    ⟨_, shared.get corner.vertex⟩ (program.mapImage_eq corner).symm

variable {prepared : mesh.FacePeriodPreparation depth} {ready : ∀ face, prepared.ReadyAt face}

/-- The two original datum banks index the actual retained native and common column. -/
public abbrev CornerColumn (germs : prepared.NativeGerms ready) (shared : program.CommonData) :=
  Column (points := mesh.cornerPoint) (vertices := mesh.vertexImage)
    (commonPoints := program.points) (commonPosition := fun vertex => (program.common vertex).position)
    (mapData := fun corner => (program.corners corner).datum) (sourceData := fun corner => (germs.corner corner).datum)
    (commonData := shared.get) (native := fun corner => (germs.corner corner).sector)

/-- Transport the actual original germ bank to the actual common vertex charts.

The positive derivative and pointwise pullback compare the two retained
metric datums. Their original point identities are derived from the
mesh's physical link representatives and the checked overlap maps.
-/
@[noinline] public def column (germs : prepared.NativeGerms ready) (shared : program.CommonData) :
    program.CornerColumn germs shared := by
  let native := fun corner : Corner mesh.owner => germs.corner corner
  let common := program.common
  refine Column.ofPullbacks
    (owner := mesh.owner) (points := mesh.cornerPoint)
    (position := fun face => charts.position (mesh.source face)) (vertices := mesh.vertexImage)
    (nativeDomain := fun face => (charts.triangles (mesh.source face)).Contains)
    (commonDomain := fun vertex => (common vertex).domain) (commonRegion := fun vertex => (common vertex).region)
    (coordinates := fun vertex => (common vertex).coordinates)
    (commonPosition := fun vertex => (common vertex).position)
    (commonPoints := program.points) (coordinatesOriginal := program.pointOriginal)
    (mapData := fun corner => (program.corners corner).datum) (sourceData := fun corner => (native corner).datum)
    (commonData := shared.get) (targetData := fun corner => (program.target shared corner).2)
    (images := mesh.cornerImage_eq_vertexImage)
    (inside := mesh.cornerInside)
    (commonInside := fun vertex => (common vertex).inside)
    (transitions := fun corner => (program.corners corner).transition)
    (charts := fun vertex => (common vertex).chart)
    (positive := fun corner => (program.corners corner).positive)
    (nativeBase := fun corner => (native corner).base) ?_
  intro corner
  let targetDatum := (program.target shared corner).2
  let field := (common corner.vertex).metric
  have targetOriginal : targetDatum.form = field.formAt (common corner.vertex).point :=
    targetDatum.form_eq.trans (congrArg field.formAt ((program.mapImage_eq corner).trans
      (program.pointOriginal corner.vertex)))
  exact ((native corner).formOriginal.trans (program.corners corner).pullback).trans
    (congrArg (fun form => Plane.Metric.Gram.pullback form (program.corners corner).datum.jacobian)
      targetOriginal.symm)

end VertexChartProgram

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

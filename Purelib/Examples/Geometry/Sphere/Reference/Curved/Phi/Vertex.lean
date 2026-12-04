module

import Purelib.Geometry.Plane.Metric.Field.Pullback

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Algebra.Field.ExplicitField
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Geometry.Plane.Sector.Dissection
import Purelib.Topology.Surface.Triangulation.Link
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Triangles.Metric.Lifted

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.Geometry.Plane.Point.RationalMap.Composition.Differential
import Purelib.Geometry.Space.Face.Chart
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Integration.Program.Comparison
import Purelib.Data.Int.Arithmetic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.Geometry.Surfaces.Atlas

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.Curvature

/-!
# Reference Curved Phi Vertex on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.VertexColumn

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Surfaces
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Each common chart is the original first retained incident face of its original mesh vertex. -/
@[expose] public def face (vertex : Fin 6) : Fin 8 := (Corners.Vertices.firsts.get vertex).val.face

/-- The common inverse is that same original face's actual hemisphere inverse. -/
public def coordinates (vertex : Fin 6) : Vector3 Rational → Point Rational := Cells.coordinates (face vertex)

/-- The common forward position keeps the same first-face hemisphere owner. -/
@[expose] public def position (vertex : Fin 6) : Point Rational → Vector3 Rational := Cells.position (face vertex)

/-- The common region is the actual retained first curved cell, including its hemisphere condition. -/
public def region (vertex : Fin 6) : Vector3 Rational → Prop := Cells.Region (face vertex)

/-- The original first-face chart certifies the unchanged common position and inverse functions. -/
public theorem chart (vertex : Fin 6) : Atlas.Chart (position vertex) (coordinates vertex)
    (Cells.Contains (face vertex)) (region vertex) := Cells.chart (face vertex)

/-- Each actual physical vertex lies in its original first retained common cell. -/
public theorem inside (vertex : Fin 6) : region vertex (Cells.vertexPosition vertex) :=
  Eq.mp (congrArg (region vertex) (Corners.Vertices.vertex_position vertex))
    ((chart vertex).image_mem _ (Corners.Vertices.vertex_contains vertex))

/-- The saved original common coordinate reads the same original first-face inverse at the physical vertex. -/
public theorem coordinate_original (vertex : Fin 6) :
    Corners.Vertices.coordinates.get vertex = coordinates vertex (Cells.vertexPosition vertex) :=
  (Corners.Vertices.coordinates_original vertex).trans
    (((Cells.coordinates_position (face vertex) (Corners.Vertices.vertexPoint vertex)).symm).trans
      (congrArg (coordinates vertex) (Corners.Vertices.vertex_position vertex)))

/-- The reference point retains the same original native coordinate for both actual hemispheres. -/
public theorem native_point (corner : Occurrence Triangulation.Octahedron.owner) :
    (Reference.inputs corner.face).points corner.position =
      nativeVertex (Cells.quadrant corner.face) corner.position := by
  rewrite [boundary_native_point]
  unfold nativeVertex
  rewrite [boundary_native_point]
  dsimp only [Cells.cornerPoint]
  rewrite [Cells.quadrant_primary]
  rfl

/-- Every original occurrence belongs to its own genuine reference-triangle domain. -/
public theorem native_inside (corner : Occurrence Triangulation.Octahedron.owner) :
    Sector.Triangle.Contains (Cells.quadrant corner.face) ((Reference.inputs corner.face).points corner.position) :=
  Eq.mpr (congrArg (Sector.Triangle.Contains (Cells.quadrant corner.face)) (native_point corner))
    (native_vertex_inside (Cells.quadrant corner.face) corner.position)

/-- The supplied phi row maps its actual triangle domain into the original sector of either face. -/
public theorem mapped_inside (quarter : Quadrant) (row : Row quarter) (point : Point Rational)
    (admitted : Sector.Triangle.Contains quarter point) : Sector.Contains quarter (row.1.val.eval point) := by
  rewrite [row.1.property]
  exact (Sector.Triangle.chart quarter).image_mem point admitted

/-- Equal original hemisphere choices retain exactly the same physical inverse reading. -/
public theorem same_coordinates (first last : Fin 8) (same : first.val < 4 ↔ last.val < 4)
    (point : Point Rational) : Cells.coordinates last (Cells.position first point) = point := by
  rewrite [Cells.coordinates_original]
  dsimp only [Cells.position]
  by_cases primary : first.val < 4
  · rewrite [ite_eq_left primary, ite_eq_left (same.mp primary)]
    exact Stereographic.inverse_position point
  · rewrite [ite_eq_right primary, ite_eq_right (fun yes => primary (same.mpr yes))]
    exact Opposite.inverse_position point

/-- Distinct original hemisphere choices use the old rational overlap on the genuine closed-disk intersection. -/
public theorem overlap_coordinates (first last : Fin 8) (different : ¬ (first.val < 4 ↔ last.val < 4))
    (point : Point Rational) (sector : Cells.Contains first point)
    (member : Cells.Region last (Cells.position first point)) :
    Transition.map.Defined point ∧ Transition.map.eval point = Cells.coordinates last (Cells.position first point) := by
  by_cases primary : first.val < 4
  · have opposite : ¬ last.val < 4 := fun yes => different ⟨fun _ => yes, fun _ => primary⟩
    have target := member.1
    dsimp only [Cells.position] at target
    rewrite [ite_eq_left primary, ite_eq_right opposite] at target
    have original := Stereographic.chart_transition point sector.1 target
    rewrite [Cells.coordinates_original]
    dsimp only [Cells.position]
    rewrite [ite_eq_right opposite, ite_eq_left primary]
    exact original
  · have opposite : last.val < 4 := by
      by_cases yes : last.val < 4
      · exact yes
      · exact False.elim (different ⟨fun h => False.elim (primary h), fun h => False.elim (yes h)⟩)
    have target := member.1
    dsimp only [Cells.position] at target
    rewrite [ite_eq_right primary, ite_eq_left opposite] at target
    have original := Opposite.chart_transition point sector.1 target
    rewrite [Cells.coordinates_original]
    dsimp only [Cells.position]
    rewrite [ite_eq_left opposite, ite_eq_right primary]
    exact original

/-- A genuinely crossed hemisphere intersection has positive original squared radius. -/
public theorem overlap_positive (first last : Fin 8) (different : ¬ (first.val < 4 ↔ last.val < 4))
    (point : Point Rational) (sector : Cells.Contains first point)
    (member : Cells.Region last (Cells.position first point)) : Transition.Overlap point := by
  by_cases primary : first.val < 4
  · have opposite : ¬ last.val < 4 := fun yes => different ⟨fun _ => yes, fun _ => primary⟩
    have target := member.1
    dsimp only [Cells.position] at target
    rewrite [ite_eq_left primary, ite_eq_right opposite] at target
    have equator := Basic.le_antisymm _ _
      ((Stereographic.disk_iff_lower point).mp sector.1) target.2
    have circle := (Stereographic.circle_iff_equator point).mpr equator
    change 0 < radiusSquared.eval (Point.environment point)
    rewrite [circle]
    decide
  · have opposite : last.val < 4 := by
      by_cases yes : last.val < 4
      · exact yes
      · exact False.elim (different ⟨fun h => False.elim (primary h), fun h => False.elim (yes h)⟩)
    have target := member.1
    dsimp only [Cells.position] at target
    rewrite [ite_eq_right primary, ite_eq_left opposite] at target
    have equator := Basic.le_antisymm _ _
      target.2 ((Opposite.disk_iff_upper point).mp sector.1)
    have circle := (Opposite.circle_iff_equator point).mpr equator
    change 0 < radiusSquared.eval (Point.environment point)
    rewrite [circle]
    decide

/-- A crossed chart cache stores only the genuinely missing composite map and its own partial tables. -/
public abbrev OverlapRow (quarter : Quadrant) : Type :=
  (map : { value : RationalMap // value = Transition.map.compose (caches.2.get quarter).1.val }) ×
    RationalMap.Expressions map.val

/-- Adopt the complete composite cache before constructing its actual map and expression bank once. -/
public def prepareOverlap (quarter : Quadrant) (cached : Option (OverlapRow quarter)) : OverlapRow quarter :=
  match cached with
  | some retained => retained
  | none =>
    let map := Transition.map.compose (caches.2.get quarter).1.val
    ⟨⟨map, rfl⟩, RationalMap.Expressions.ofMap map⟩

/-- A supplied composite cache retains both its whole original map and its same partial tables. -/
private theorem prepareOverlap_saved (quarter : Quadrant) (retained : OverlapRow quarter) :
    prepareOverlap quarter (some retained) = retained := by rfl

/-- Retain each actual crossed map and expression bank when its quadrant is first selected. -/
@[expose] public def overlaps : DeferredRows OverlapRow := .ofFn fun quarter => prepareOverlap quarter none

/-- Each occurrence selects only the original map and partial-bank pointers of its same retained chart row. -/
public def chartRow (corner : Occurrence Triangulation.Octahedron.owner) :
    (actual : RationalMap) × RationalMap.Expressions actual :=
  if corner.face.val < 4 ↔ (face corner.vertex).val < 4 then
    ⟨(caches.2.get (Cells.quadrant corner.face)).1.val, (caches.2.get (Cells.quadrant corner.face)).2.1⟩
  else ⟨(overlaps.get (Cells.quadrant corner.face)).1.val, (overlaps.get (Cells.quadrant corner.face)).2⟩

/-- Read the same selected map owner without reconstructing its rational composition. -/
@[expose] public def map (corner : Occurrence Triangulation.Octahedron.owner) : RationalMap := (chartRow corner).1

/-- Read the same selected original expression bank at that exact retained map. -/
@[expose]
public def expressions (corner : Occurrence Triangulation.Octahedron.owner) : RationalMap.Expressions (map corner) :=
  (chartRow corner).2

/-- The actual native-to-common map reads the original common inverse on its true physical overlap. -/
public theorem transition (corner : Occurrence Triangulation.Octahedron.owner) :
    Atlas.Transition
      (fun point => Cells.position corner.face ((caches.2.get (Cells.quadrant corner.face)).1.val.eval point))
      (coordinates corner.vertex) (Sector.Triangle.Contains (Cells.quadrant corner.face))
      (region corner.vertex) (map corner) := by
  intro point domain member
  let row := caches.2.get (Cells.quadrant corner.face)
  have actualDomain := (row_admitted _ row point domain).1
  have imageDomain : Cells.Contains corner.face (row.1.val.eval point) :=
    mapped_inside _ row point domain
  dsimp only [map, chartRow]
  by_cases same : corner.face.val < 4 ↔ (face corner.vertex).val < 4
  · rewrite [ite_eq_left same]
    exact ⟨actualDomain, (same_coordinates corner.face (face corner.vertex) same (row.1.val.eval point)).symm⟩
  · rewrite [ite_eq_right same]
    change (overlaps.get (Cells.quadrant corner.face)).1.val.Defined point ∧
      (overlaps.get (Cells.quadrant corner.face)).1.val.eval point = _
    rewrite [(overlaps.get (Cells.quadrant corner.face)).1.property]
    have old := overlap_coordinates corner.face (face corner.vertex) same (row.1.val.eval point) imageDomain member
    exact ⟨RationalMap.compose_defined _ _ _ actualDomain old.1,
      (RationalMap.compose_eval _ _ _ actualDomain old.1).trans old.2⟩

/-- The original vertex images place each retained occurrence in its actual common chart region. -/
private theorem common_inside (corner : Occurrence Triangulation.Octahedron.owner) :
    region corner.vertex
      (Cells.position corner.face ((caches.2.get (Cells.quadrant corner.face)).1.val.eval
        ((Reference.inputs corner.face).points corner.position))) := by
  have physical := vertex_images corner
  change Cells.position corner.face ((maps.get (Cells.quadrant corner.face)).eval
    ((Reference.inputs corner.face).points corner.position)) = Cells.vertexPosition corner.vertex at physical
  rewrite [maps_original] at physical
  exact Eq.mpr (congrArg (region corner.vertex) physical) (inside corner.vertex)

/-- The crossed row uses its genuine original hemisphere overlap at that actual vertex. -/
private theorem crossed_inside (corner : Occurrence Triangulation.Octahedron.owner)
    (different : ¬ (corner.face.val < 4 ↔ (face corner.vertex).val < 4)) :
    Transition.Overlap ((caches.2.get (Cells.quadrant corner.face)).1.val.eval
      ((Reference.inputs corner.face).points corner.position)) :=
  overlap_positive corner.face (face corner.vertex) different _
    (mapped_inside _ _ _ (native_inside corner)) (common_inside corner)

/-- The same positive phi determinant is read from its retained expression bank at the actual native point. -/
public theorem row_positive (quarter : Quadrant) (point : Point Rational)
    (domain : Sector.Triangle.Contains quarter point) :
    0 < (caches.2.get quarter).2.1.determinant.eval (Point.environment point) :=
  (map_positive quarter (caches.2.get quarter) point domain
    (RationalMap.Differential.ofPoint _ _ (row_admitted quarter (caches.2.get quarter) point domain))).trans_eq
      (RationalMap.Differential.ofPoint _ _
        (row_admitted quarter (caches.2.get quarter) point domain)).factor_original

/-- Actual composite partials retain a positive product of the original overlap and phi determinants. -/
public theorem overlap_determinant (quarter : Quadrant) (saved : OverlapRow quarter)
    (point : Point Rational) (domain : Sector.Triangle.Contains quarter point)
    (overlap : Transition.Overlap ((caches.2.get quarter).1.val.eval point)) :
    0 < saved.2.determinant.eval (Point.environment point) := by
  rcases saved with ⟨⟨actual, original⟩, partials⟩
  cases original
  have identity := RationalMap.Expressions.determinant_compose Transition.expressions
    (caches.2.get quarter).2.1 partials point
    (row_admitted quarter (caches.2.get quarter) point domain).1 (Transition.map_defined _ overlap)
  exact identity.symm ▸ Arithmetic.mul_pos_direct
    (Transition.determinant_positive _ overlap) (row_positive quarter point domain)

/-- Each actual native-to-common partial bank is admitted with its genuine positive signed determinant. -/
public theorem map_admitted (corner : Occurrence Triangulation.Octahedron.owner) :
    (expressions corner).Admitted ((Reference.inputs corner.face).points corner.position) := by
  dsimp only [expressions, map, chartRow]
  by_cases same : corner.face.val < 4 ↔ (face corner.vertex).val < 4
  · rewrite [ite_eq_left same]
    exact row_admitted _ _ _ (native_inside corner)
  · rewrite [ite_eq_right same]
    change (overlaps.get (Cells.quadrant corner.face)).2.Admitted _
    refine ⟨?_, (overlap_determinant _ (overlaps.get (Cells.quadrant corner.face)) _
      (native_inside corner) (crossed_inside corner same)).ne'⟩
    rewrite [(overlaps.get (Cells.quadrant corner.face)).1.property]
    exact RationalMap.compose_defined _ _ _ (row_admitted _ _ _ (native_inside corner)).1
      (Transition.map_defined _ (crossed_inside corner same))

/-- Each occurrence's retained map datum has the actual positive signed composite factor. -/
public theorem map_positive (corner : Occurrence Triangulation.Octahedron.owner)
    (datum : RationalMap.Differential (expressions corner)
      ((Reference.inputs corner.face).points corner.position) (map_admitted corner)) : 0 < datum.factor := by
  have positive : 0 < (expressions corner).determinant.eval
      (Point.environment ((Reference.inputs corner.face).points corner.position)) := by
    dsimp only [expressions, map, chartRow]
    by_cases same : corner.face.val < 4 ↔ (face corner.vertex).val < 4
    · rewrite [ite_eq_left same]
      exact row_positive _ _ (native_inside corner)
    · rewrite [ite_eq_right same]
      exact overlap_determinant _ _ _ (native_inside corner) (crossed_inside corner same)
  exact positive.trans_eq datum.factor_original.symm

/-- Read the complete original corner differential using the two actual charts at a crossed occurrence.

The same-chart datum still uses its saved phi row. For a crossed chart, both
original local datums determine the actual image, Jacobian and second partials
of the retained composite expression bank by the original chain laws.
-/
private def vertexMapDatum (corner : Occurrence Triangulation.Octahedron.owner) :
    RationalMap.Differential (expressions corner) ((Reference.inputs corner.face).points corner.position)
      (map_admitted corner) := by
  let quarter := Cells.quadrant corner.face
  let point := (Reference.inputs corner.face).points corner.position
  suffices read : ∀ admitted : (expressions corner).Admitted point,
      RationalMap.Differential (expressions corner) point admitted from read (map_admitted corner)
  dsimp only [expressions, map, chartRow]
  by_cases same : corner.face.val < 4 ↔ (face corner.vertex).val < 4
  · rewrite [ite_eq_left same]
    intro admitted
    exact RationalMap.Differential.ofPoint _ _ admitted
  · rewrite [ite_eq_right same]
    intro admitted
    let inner := RationalMap.Differential.ofPoint (caches.2.get quarter).2.1 point
      (row_admitted quarter (caches.2.get quarter) point (native_inside corner))
    have overlap : Transition.Overlap inner.image :=
      Eq.mpr (congrArg Transition.Overlap inner.image_eq) (crossed_inside corner same)
    let outer := RationalMap.Differential.ofPoint Transition.expressions inner.image
      (Transition.admitted inner.image overlap)
    let compose {map : RationalMap} (original : map = Transition.map.compose (caches.2.get quarter).1.val)
        {bank : RationalMap.Expressions map} {admitted : bank.Admitted point} :
        RationalMap.Differential bank point admitted := by
      cases original
      exact RationalMap.Differential.ofCompose inner outer
    exact compose (overlaps.get quarter).1.property

/-- Retain each genuinely missing common-map datum at its original face and position.

Each selected occurrence constructs its datum once, using the same retained
chart row and its actual domain proof. Other occurrences remain unevaluated.
-/
private def mapDatums : DeferredRows fun originalFace : Fin 8 => DeferredRows fun selected : Fin 3 =>
    RationalMap.Differential (expressions ⟨originalFace, selected⟩)
      ((Reference.inputs originalFace).points selected) (map_admitted ⟨originalFace, selected⟩) :=
  .ofFn fun originalFace => .ofFn fun selected =>
    vertexMapDatum ⟨originalFace, selected⟩

/-- The occurrence getter adopts the same complete cached common-map datum at its actual face and position. -/
public def mapData (corner : Occurrence Triangulation.Octahedron.owner) :
    RationalMap.Differential (expressions corner) ((Reference.inputs corner.face).points corner.position)
      (map_admitted corner) := (mapDatums.get corner.face).get corner.position

/-- The cached composition retains every original directly evaluated differential field. -/
public theorem mapData_original (corner : Occurrence Triangulation.Octahedron.owner) :
    mapData corner = RationalMap.Differential.ofPoint (expressions corner)
      ((Reference.inputs corner.face).points corner.position) (map_admitted corner) :=
  RationalMap.Differential.unique _ _

/-- The common-map cache reads the original saved vertex coordinate through the genuine transition. -/
private theorem map_image (corner : Occurrence Triangulation.Octahedron.owner) :
    (mapData corner).image = Corners.Vertices.coordinates.get corner.vertex := by
  have physical := vertex_images corner
  change Cells.position corner.face ((maps.get (Cells.quadrant corner.face)).eval
    ((Reference.inputs corner.face).points corner.position)) = Cells.vertexPosition corner.vertex at physical
  rewrite [maps_original] at physical
  exact (mapData corner).image_eq.trans
    (((transition corner).coordinates _ (native_inside corner) (common_inside corner)).trans
      ((congrArg (coordinates corner.vertex) physical).trans (coordinate_original corner.vertex).symm))

/-- Transport only a point index of a complete original metric datum; every retained data field stays unchanged. -/
private theorem datum_form_transport {metric : Field} {first last : Point Rational}
    {firstAdmitted : metric.Admitted first} (original : Field.Differential metric first firstAdmitted)
    (same : first = last) (lastAdmitted : metric.Admitted last) :
    (Eq.ndrec (motive := fun point => (admitted : metric.Admitted point) → Field.Differential metric point admitted)
      (fun _ => original) same lastAdmitted).form = original.form := by
  cases same
  rfl

/-- The native coefficient owner is the certified compact field for the original face quadrant. -/
public abbrev metric (corner : Occurrence Triangulation.Octahedron.owner) : Field :=
  compactMetrics.get (Cells.quadrant corner.face)

/-- Its original local domain admits the same occurrence point through the genuine reference-point equation. -/
public theorem source_admitted (corner : Occurrence Triangulation.Octahedron.owner) :
    (metric corner).Admitted ((Reference.inputs corner.face).points corner.position) :=
  Eq.mpr (congrArg (metric corner).Admitted (native_point corner))
    (native_vertex_admitted (Cells.quadrant corner.face) (caches.2.get (Cells.quadrant corner.face)) corner.position)

/-- Adopt the complete original native corner datum through its proved original point index. -/
@[expose] public def sourceData (corner : Occurrence Triangulation.Octahedron.owner) :
    Field.Differential (metric corner) ((Reference.inputs corner.face).points corner.position)
      (source_admitted corner) :=
  Eq.ndrec (motive := fun point => (admitted : (metric corner).Admitted point) →
    Field.Differential (metric corner) point admitted)
    (fun _ => ((nativeCorners.get (Cells.quadrant corner.face)).get corner.position).1)
    (native_point corner).symm (source_admitted corner)

/-- The point-index transport retains the whole original native form cache literally. -/
public theorem sourceData_form (corner : Occurrence Triangulation.Octahedron.owner) :
    (sourceData corner).form = ((nativeCorners.get (Cells.quadrant corner.face)).get corner.position).1.form :=
  datum_form_transport _ (native_point corner).symm (source_admitted corner)

/-- The old common vertex metric admits the actual common-map image without another metric evaluation. -/
public theorem target_admitted (corner : Occurrence Triangulation.Octahedron.owner) :
    Stereographic.metric.Admitted (mapData corner).image :=
  Eq.mpr (congrArg Stereographic.metric.Admitted (map_image corner))
    (Stereographic.metric_admitted (Corners.Vertices.coordinates.get corner.vertex))

/-- Adopt the whole original common vertex datum at its proved map-image point. -/
public def targetData (corner : Occurrence Triangulation.Octahedron.owner) :
    Field.Differential Stereographic.metric (mapData corner).image (target_admitted corner) :=
  Eq.ndrec (motive := fun point => (admitted : Stereographic.metric.Admitted point) →
    Field.Differential Stereographic.metric point admitted)
    (fun _ => Corners.Vertices.vertexData.get corner.vertex) (map_image corner).symm (target_admitted corner)

/-- The image-index transport retains the same complete common vertex Gram cache. -/
private theorem targetData_form (corner : Occurrence Triangulation.Octahedron.owner) :
    (targetData corner).form = (Corners.Vertices.vertexData.get corner.vertex).form :=
  datum_form_transport _ (map_image corner).symm (target_admitted corner)

/-- The original direct crossed pullback reads the same native form at its genuine chart-domain point. -/
public theorem overlap_form (quarter : Quadrant) (saved : OverlapRow quarter) (point : Point Rational)
    (domain : Sector.Triangle.Contains quarter point)
    (overlap : Transition.Overlap ((caches.2.get quarter).1.val.eval point)) :
    (caches.2.get quarter).2.2.1.source.formAt point =
      (Stereographic.metric.formAt (saved.1.val.eval point)).pullback
        (Matrix.RationalFunctions.eval
          (Point.environment point) saved.2.jacobian) := by
  rcases saved with ⟨⟨actual, original⟩, partials⟩
  cases original
  let row := caches.2.get quarter
  let direct := Field.Pullback.ofMap Stereographic.metric partials
  have mapDomain := (row_admitted quarter row point domain).1
  have outerDomain := Transition.map_defined _ overlap
  let outerData := RationalMap.Differential.ofPoint Transition.expressions (row.1.val.eval point)
    (Transition.admitted _ overlap)
  have forms := Transition.source_form outerData overlap
  have compared := Field.Pullback.source_form_compose_of_metric Transition.pullback row.2.2.1 direct point
    mapDomain outerDomain (RationalMap.compose_defined _ _ _ mapDomain outerDomain)
    (Stereographic.metric_admitted _).1 (Stereographic.metric_admitted _).1 forms.symm
    (RationalMap.compose_eval _ _ _ mapDomain outerDomain)
    (RationalMap.Expressions.jacobian_compose Transition.expressions row.2.1 partials point mapDomain outerDomain)
  exact compared.trans (direct.source_form point
    (RationalMap.compose_defined _ _ _ mapDomain outerDomain) (Stereographic.metric_admitted _).1)

/-- The selected original native field has the genuine same-point common-chart pullback form. -/
private theorem selected_form (corner : Occurrence Triangulation.Octahedron.owner) :
    (metric corner).formAt ((Reference.inputs corner.face).points corner.position) =
      (Stereographic.metric.formAt ((map corner).eval ((Reference.inputs corner.face).points corner.position))).pullback
        (Matrix.RationalFunctions.eval
          (Point.environment ((Reference.inputs corner.face).points corner.position))
        (expressions corner).jacobian) := by
  have comparison : (metric corner).formAt ((Reference.inputs corner.face).points corner.position) =
      (caches.2.get (Cells.quadrant corner.face)).2.2.1.source.formAt
        ((Reference.inputs corner.face).points corner.position) := by
    have assignment := (native_corner_assignment (Cells.quadrant corner.face) corner.position).2.1
    have same := ((nativeCorners.get (Cells.quadrant corner.face)).get corner.position).1.form_eq.symm.trans assignment
    change (metric corner).formAt (nativeVertex (Cells.quadrant corner.face) corner.position) =
      (caches.2.get (Cells.quadrant corner.face)).2.2.1.source.formAt
        (nativeVertex (Cells.quadrant corner.face) corner.position) at same
    rewrite [native_point corner]
    exact same
  apply comparison.trans
  dsimp only [expressions, map, chartRow]
  by_cases same : corner.face.val < 4 ↔ (face corner.vertex).val < 4
  · rewrite [ite_eq_left same]
    exact (caches.2.get (Cells.quadrant corner.face)).2.2.1.source_form _
      (row_admitted _ _ _ (native_inside corner)).1 (Stereographic.metric_admitted _).1
  · rewrite [ite_eq_right same]
    exact overlap_form _ _ _ (native_inside corner) (crossed_inside corner same)

/-- The supplied original source and target datums satisfy the actual retained vertex pullback equation. -/
public theorem form_pullback (corner : Occurrence Triangulation.Octahedron.owner) :
    (sourceData corner).form = (targetData corner).form.pullback (mapData corner).jacobian :=
  (sourceData corner).form_eq.trans ((selected_form corner).trans
    (congrArg₂ Gram.pullback
      ((congrArg Stereographic.metric.formAt (mapData corner).image_eq.symm).trans
        (targetData corner).form_eq.symm)
      (mapData corner).jacobian_eq.symm))

/-- Transport only the Gram index of the same original sector; its base point is retained. -/
private theorem sector_base_transport {first last : Gram Rational}
    (original : Metric.Sector first) (same : first = last) :
    (Eq.ndrec original same).base = original.base := by
  cases same
  rfl

/-- Each original occurrence adopts its saved native sector under the exact retained form equation. -/
@[expose]
public def native (corner : Occurrence Triangulation.Octahedron.owner) : Metric.Sector (sourceData corner).form :=
  Eq.ndrec (nativeSector (Cells.quadrant corner.face) corner.position) (sourceData_form corner).symm

/-- The adopted sector retains the actual original reference point at that same face occurrence. -/
public theorem native_base (corner : Occurrence Triangulation.Octahedron.owner) :
    (native corner).base = (Reference.inputs corner.face).points corner.position :=
  (sector_base_transport _ (sourceData_form corner).symm).trans
    ((show (nativeSector (Cells.quadrant corner.face) corner.position).base =
      nativeVertex (Cells.quadrant corner.face) corner.position from rfl).trans (native_point corner).symm)

/-- Materialize only the original saved common coordinate values for the existing structural-vector interface. -/
public def points : VectorData (Point Rational) 6 := vectorOfFn Corners.Vertices.coordinates.get

/-- Each vector entry is the same old saved common coordinate. -/
public theorem points_original (vertex : Fin 6) : points vertex = Corners.Vertices.coordinates.get vertex :=
  vectorOfFn_apply _ vertex

/-- The same original common metric admits its saved coordinate at the vector view. -/
public theorem common_admitted (vertex : Fin 6) : Stereographic.metric.Admitted (points vertex) :=
  Eq.mpr (congrArg Stereographic.metric.Admitted (points_original vertex))
    (Stereographic.metric_admitted (Corners.Vertices.coordinates.get vertex))

/-- Adopt the complete old common metric datum through its exact saved coordinate-vector readback. -/
@[expose] public def commonData (vertex : Fin 6) : Field.Differential Stereographic.metric (points vertex)
    (common_admitted vertex) :=
  Eq.ndrec (motive := fun point => (admitted : Stereographic.metric.Admitted point) →
    Field.Differential Stereographic.metric point admitted)
    (fun _ => Corners.Vertices.vertexData.get vertex) (points_original vertex).symm (common_admitted vertex)

/-- The original physical vertex assignment is unchanged by adopting the saved row maps directly. -/
public theorem images : Triangulation.FaceData.VertexImages Triangulation.Octahedron.owner Reference.inputs
    (fun originalFace point =>
      Cells.position originalFace ((caches.2.get (Cells.quadrant originalFace)).1.val.eval point))
    Cells.vertexPosition := by
  intro corner
  have original := vertex_images corner
  change Cells.position corner.face ((maps.get (Cells.quadrant corner.face)).eval
    ((Reference.inputs corner.face).points corner.position)) = Cells.vertexPosition corner.vertex at original
  rewrite [maps_original] at original
  exact original

/-- Retain the original twenty-four corner column with genuine phi maps, local metrics and retained side germs.

Every primary or opposite occurrence keeps its original mesh face and
vertex label. The same native corner and old common metric datums are
adopted by exact point transports. Only genuinely missing crossed maps and
per-occurrence map datums are supplied to the column materializer. The whole
column is constructed once when first requested.
-/
public def columnCache : Thunk (Triangulation.Atlas.Vertex.Column
    (points := fun corner => (Reference.inputs corner.face).points corner.position)
    (vertices := Cells.vertexPosition) (commonPoints := points) (commonPosition := position)
    (mapData := mapData) (sourceData := sourceData) (commonData := commonData) (native := native)) :=
  Thunk.mk fun _ => Triangulation.Atlas.Vertex.Column.ofPullbacks
    (Ambient := Vector3 Rational) (vertexCount := 6) (faceCount := 8) (owner := Triangulation.Octahedron.owner)
    (points := fun corner => (Reference.inputs corner.face).points corner.position)
    (position := fun originalFace point =>
      Cells.position originalFace ((caches.2.get (Cells.quadrant originalFace)).1.val.eval point))
    (vertices := Cells.vertexPosition)
    (nativeDomain := fun originalFace => Sector.Triangle.Contains (Cells.quadrant originalFace))
    (coordinates := coordinates) (commonPoints := points) (commonPosition := position)
    (commonDomain := fun vertex => Cells.Contains (face vertex)) (commonRegion := region)
    (maps := map) (expressions := expressions) (mapAdmitted := map_admitted) (mapData := mapData)
    (metrics := fun _ => Stereographic.metric) (nativeMetrics := metric)
    (sourceAdmitted := source_admitted) (sourceData := sourceData)
    (targetAdmitted := target_admitted) (commonAdmitted := common_admitted) (native := native)
    (images := images) (inside := native_inside) (commonInside := inside)
    (coordinatesOriginal := fun vertex => (points_original vertex).trans (coordinate_original vertex))
    (transitions := transition) (targetData := targetData) (commonData := commonData)
    (positive := fun corner => map_positive corner (mapData corner))
    (nativeBase := native_base) (charts := chart) form_pullback

/-- Read the same saved whole occurrence column after constructing it on first use. -/
@[expose] public def column (_ : Unit) : Triangulation.Atlas.Vertex.Column
    (points := fun corner => (Reference.inputs corner.face).points corner.position)
    (vertices := Cells.vertexPosition) (commonPoints := points) (commonPosition := position)
    (mapData := mapData) (sourceData := sourceData) (commonData := commonData) (native := native) :=
  columnCache.get

/-- Each column entry retains the original physical vertex and both actual Jacobian-image side rays. -/
private theorem column_readback (code : Fin 24) :
    let corner := Occurrence.ofCode Triangulation.Octahedron.owner code
    position corner.vertex ((column ()).sectors.get code).1 = Cells.vertexPosition corner.vertex ∧
      ((column ()).sectors.get code).corner.left =
        Point.Vector.transform (mapData corner).jacobian (native corner).corner.left ∧
      ((column ()).sectors.get code).corner.right =
        Point.Vector.transform (mapData corner).jacobian (native corner).corner.right :=
  ⟨(column ()).physical_base code, (column ()).left_ray code, (column ()).right_ray code⟩

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.VertexColumn

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Point.Vector (opposite)
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Sphere
open Purelib.Topology.Surface
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

/-- Complete original quadrant rows are adopted before constructing only missing local face-excess arithmetic. -/
private def prepareNativeFaces
    (images : DependentVector (fun quarter : Quadrant =>
      DependentVector (fun index : Fin 6 => Image quarter index false)))
    (scans : DependentVector (fun quarter => DependentVector (fun index : Fin 6 =>
      Comparison ((images.get quarter).get index).2.edge 1)))
    (sources : DependentVector (fun quarter => AngularSources quarter (images.get quarter) (scans.get quarter)))
    (wholes : DependentVector (fun quarter => AngularFold quarter (images.get quarter) (scans.get quarter)
      (sources.get quarter)))
    (native : DependentVector (fun quarter => NativeAngularMeaning quarter (images.get quarter) (scans.get quarter)
      (sources.get quarter)))
    (exteriors : DependentVector (fun quarter => ExteriorAngularMeanings quarter (images.get quarter)
      (scans.get quarter) (sources.get quarter)))
    (exteriorHeads : Quadrant → CoherentNamed)
    (exteriorOriginal : ∀ quarter, exteriorHeads quarter = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
      (fun index => (imageAngularObservation quarter (images.get quarter) (scans.get quarter)
        (sources.get quarter) index).output)))
    (savedCorners : (quarter : Quadrant) → Option (NativeCornerSourceBank quarter (images.get quarter)
      (scans.get quarter) (sources.get quarter)))
    (cached : Option (DependentVector (fun quarter => NativeFaceExcess quarter (images.get quarter)
      (scans.get quarter) (sources.get quarter)))) :=
  match cached with
  | some retained => retained
  | none => DependentVector.ofFn fun quarter => prepareNativeFaceExcess quarter (images.get quarter)
      (scans.get quarter) (sources.get quarter) (wholes.get quarter) (native.get quarter)
      (exteriors.get quarter) (exteriorHeads quarter) (exteriorOriginal quarter) (savedCorners quarter) none

section

variable
  (images : DependentVector (fun quarter : Quadrant =>
    DependentVector (fun index : Fin 6 => Image quarter index false)))
  (scans : DependentVector (fun quarter => DependentVector (fun index : Fin 6 =>
    Comparison ((images.get quarter).get index).2.edge 1)))
  (sources : DependentVector (fun quarter => AngularSources quarter (images.get quarter) (scans.get quarter)))
  (faces : DependentVector (fun quarter => NativeFaceExcess quarter (images.get quarter)
    (scans.get quarter) (sources.get quarter)))

/-- Both original hemispheres adopt the same native corner datum and side germs at their actual retained vertex.

The original face label remains in the physical chart and its induced
metric. Only coordinate equality transports the existing native sector;
neither ambient positions nor distinct hemisphere charts are identified.
-/
private theorem mesh_corner_assignment (corner : Occurrence Triangulation.Octahedron.owner) :
    let quarter := Cells.quadrant corner.face
    let sector := nativeSector quarter corner.position
    let datum := ((nativeCorners.get quarter).get corner.position).1
    sector.base = (Reference.inputs corner.face).points corner.position ∧
      datum.form = (caches.2.get quarter).2.2.1.source.formAt sector.base ∧
      (nativeSide quarter corner.position).2.1.chartPoint 0 = sector.base ∧
      (nativeSide quarter (Occurrence.previousPosition corner.position)).2.1.chartPoint 1 = sector.base ∧
      sector.corner.left = (nativeSide quarter corner.position).2.1.chartTangent 0 ∧
      sector.corner.right = opposite
        ((nativeSide quarter (Occurrence.previousPosition corner.position)).2.1.chartTangent 1) ∧
      Cells.boundaryCurve boundaries corner = boundaries.curve quarter corner.position := by
  intro quarter sector datum
  have actual := native_corner_assignment quarter corner.position
  have point : sector.base = (Reference.inputs corner.face).points corner.position :=
    (show sector.base = nativeVertex quarter corner.position from rfl).trans (VertexColumn.native_point corner).symm
  exact ⟨point, actual.2.1, actual.2.2.1, actual.2.2.2.1, actual.2.2.2.2.1, actual.2.2.2.2.2, rfl⟩

/-- The actual target metric at either original face remains induced by that face's own saved chart tangents. -/
private theorem mesh_metric_induced (corner : Occurrence Triangulation.Octahedron.owner) :
    let point := (caches.2.get (Cells.quadrant corner.face)).1.val.eval
      ((Reference.inputs corner.face).points corner.position)
    Stereographic.metric.formAt point = Face.Chart.gram
      (Cells.tangent corner.face point 0) (Cells.tangent corner.face point 1) :=
  Cells.metric_induced corner.face _

/-- The same saved native map reads the actual original global vertex through its own hemisphere chart. -/
private theorem mesh_corner_position (corner : Occurrence Triangulation.Octahedron.owner) :
    Cells.position corner.face ((caches.2.get (Cells.quadrant corner.face)).1.val.eval
      ((Reference.inputs corner.face).points corner.position)) = Cells.vertexPosition corner.vertex := by
  have actual := vertex_images corner
  change Cells.position corner.face ((maps.get (Cells.quadrant corner.face)).eval
    ((Reference.inputs corner.face).points corner.position)) = Cells.vertexPosition corner.vertex at actual
  rewrite [maps_original] at actual
  exact actual

/-- An original corner selects its same saved quadrant head and complete source controller without rebuilding it. -/
@[expose] public def meshCornerHead (corner : Occurrence Triangulation.Octahedron.owner) : CoherentNamed :=
  ((nativeFaceCorners (Cells.quadrant corner.face) (images.get _) (scans.get _) (sources.get _)
    (faces.get _)).get corner.position).1

/-- Every selected original source head retains its derived genuine quarter-period meaning. -/
private def mesh_corner_quarter (corner : Occurrence Triangulation.Octahedron.owner) :
    NamedEquivalent (meshCornerHead images scans sources faces corner).name
      (Realized.Canonical.canonicalHeads 0).name :=
  ((nativeFaceCorners (Cells.quadrant corner.face) (images.get _) (scans.get _) (sources.get _)
    (faces.get _)).get corner.position).2.val

/-- Each original face selects the existing local corner whole at its own quadrant, without identifying face labels. -/
public def meshCornerWhole (face : Fin 8) : CoherentNamed :=
  nativeFaceCornerWhole (Cells.quadrant face) (images.get _) (scans.get _) (sources.get _) (faces.get _)

/-- Each original face selects the same completed local excess head and physical curvature comparison. -/
@[expose] public def meshFaceExcess (face : Fin 8) : CoherentNamed :=
  nativeFaceExcess (Cells.quadrant face) (images.get _) (scans.get _) (sources.get _) (faces.get _)

/-- The adopted corner whole preserves the actual three occurrences of the same original face. -/
public theorem mesh_corner_whole_original (face : Fin 8) :
    meshCornerWhole images scans sources faces face = Sum.sumList
      ((Occurrence.faceEnumeration Triangulation.Octahedron.owner face).map
        (meshCornerHead images scans sources faces)) :=
  (nativeFaceExcess_original (Cells.quadrant face) (images.get _) (scans.get _) (sources.get _) (faces.get _)).1

/-- The adopted face excess subtracts the same retained half from its own original three-corner whole. -/
public theorem mesh_face_excess_original (face : Fin 8) :
    meshFaceExcess images scans sources faces face = CoherentNamed.add
      (meshCornerWhole images scans sources faces face) (CoherentNamed.neg Weights.Euler.half) :=
  (nativeFaceExcess_original (Cells.quadrant face) (images.get _) (scans.get _) (sources.get _) (faces.get _)).2

/-- Both original hemisphere occurrences retain their own face label and the same derived native curvature head. -/
private def mesh_face_curvature (face : Fin 8) :
    NamedEquivalent (meshFaceExcess images scans sources faces face).name
      (positiveCurvature (Cells.quadrant face)).name :=
  nativeFaceExcess_curvature (Cells.quadrant face) (images.get _) (scans.get _) (sources.get _) (faces.get _)

/-- Saved corner controllers pay the original word's independently counted quarter multiplicity. -/
private def mesh_corner_count (word : List (Occurrence Triangulation.Octahedron.owner)) (whole : CoherentNamed)
    (original : whole = Sum.sumList
      (word.map (meshCornerHead images scans sources faces)))
    (count : Int) (counted : (word.map (fun _ => (1 : Int))).foldl Int.add 0 = count) :
    NamedEquivalent whole.name (Multiple.intMultiple count (Realized.Canonical.canonicalHeads 0)).name := by
  let quarter := Realized.Canonical.canonicalHeads 0
  have compared (corner : Occurrence Triangulation.Octahedron.owner) :
      NamedEquivalent (meshCornerHead images scans sources faces corner).name
        (CoherentNamed.mul
          (CoherentNamed.Coherence.exact (1 : Canonical)) quarter).name :=
    (mesh_corner_quarter images scans sources faces corner).trans (Mul.coherentMul_one_left quarter).symm
  have actual := Sum.periods_ofObservations (meshCornerHead images scans sources faces) (fun _ => 1)
    quarter compared word whole original
  rewrite [counted] at actual
  exact actual.trans (Multiple.intMultiple_mul quarter count).symm

/-- Every original checked vertex link has four actual corner occurrences, each carrying its saved native source. -/
private theorem mesh_vertex_valence (vertex : Fin 6) :
    ((Triangulation.Octahedron.orders vertex).corners.map (fun _ => (1 : Int))).foldl Int.add 0 = 4 := by
  have vertices : ∀ value : Fin 6, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 ∨ value = 4 ∨ value = 5 := by decide
  rcases vertices vertex with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Actual closed-link valence and genuine corner-quarter readings make each original native source defect zero. -/
private def mesh_vertex_defect_zero (vertex : Fin 6) :
    NamedEquivalent (CoherentNamed.add
      (Multiple.intMultiple (Expression.unitWeight
        (orders := Triangulation.Octahedron.orders) vertex) Weights.Euler.half)
      (CoherentNamed.neg (Sum.sumList ((Triangulation.Octahedron.orders vertex).corners.map
        (meshCornerHead images scans sources faces))))).name (CoherentNamed.Coherence.exact 0).name := by
  have count := mesh_corner_count images scans sources faces (Triangulation.Octahedron.orders vertex).corners _ rfl 4
    (mesh_vertex_valence vertex)
  have half : NamedEquivalent (Multiple.intMultiple 4 (Realized.Canonical.canonicalHeads 0)).name
      (Multiple.intMultiple 2 Weights.Euler.half).name :=
    Multiple.intMultiple_twice (Realized.Canonical.canonicalHeads 0) Weights.Euler.half (NamedEquivalent.refl _) 2
  have weight : Expression.unitWeight
      (orders := Triangulation.Octahedron.orders) vertex = 2 := by
    dsimp only [Expression.unitWeight]
    rewrite [Triangulation.Octahedron.closed_links vertex]
    rfl
  rewrite [weight]
  exact (Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
    (coherentNeg_respects _ _ (count.trans half))).trans (Neg.coherentAdd_neg_right _)

/-- One shared canonical sampler retains the original genuine quarter source used by every native corner. -/
@[expose] public def meshQuarterView : GeometricApproximation :=
  GeometricApproximation.ofNamed (Realized.Canonical.canonicalHeads 0).name

/-- Each actual occurrence uses that same retained quarter sampler through its own paid source controller. -/
private def mesh_corner_view (corner : Occurrence Triangulation.Octahedron.owner) :
    NamedEquivalent (meshCornerHead images scans sources faces corner).name
      meshQuarterView.toApproximation.toNamed :=
  (mesh_corner_quarter images scans sources faces corner).trans
    (Sum.headEquivalent (Realized.Canonical.canonicalHeads 0) meshQuarterView rfl)

/-- Adopt complete local corner folds before adding only missing samplers around the saved original corner wholes. -/
private def prepareMeshCornerFolds
    (cached : Option (DependentVector (fun face : Fin 8 => Sum.ObservedFold
      (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
      (Occurrence.faceEnumeration Triangulation.Octahedron.owner face)))) :=
  match cached with
  | some retained => retained
  | none => DependentVector.ofFn fun face =>
    let word := Occurrence.faceEnumeration Triangulation.Octahedron.owner face
    let whole := meshCornerWhole images scans sources faces face
    let geometric := Sum.geometricList (word.map fun _ => meshQuarterView)
    let original := mesh_corner_whole_original images scans sources faces face
    ⟨whole, geometric, ⟨Sum.equivalent_geometric_ofHeadComparisons
      (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
      (mesh_corner_view images scans sources faces) word whole geometric original rfl, original, rfl⟩⟩

/-- Whole local-fold adoption preserves the original per-face heads, geometries and completed controllers. -/
private theorem prepareMeshCornerFolds_saved
    (retained : DependentVector (fun face : Fin 8 => Sum.ObservedFold
      (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
      (Occurrence.faceEnumeration Triangulation.Octahedron.owner face))) :
    prepareMeshCornerFolds images scans sources faces (some retained) = retained := by rfl

/-- Adopt the original vertex and face wholes before completing missing folds in their two distinct retained orders. -/
private def prepareMeshFolds (cached : Option
    (Sum.ObservedFold (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
      Reference.enumeration.vertices ×
      Sum.ObservedFold (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
        ((List.ofFn (fun face : Fin 8 => face)).flatMap
          (Occurrence.faceEnumeration Triangulation.Octahedron.owner)))) :=
  match cached with
  | some retained => retained
  | none =>
    let vertices := Sum.observedFold (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
      (mesh_corner_view images scans sources faces) Reference.enumeration.vertices
    let faceWord := (List.ofFn (fun face : Fin 8 => face)).flatMap
      (Occurrence.faceEnumeration Triangulation.Octahedron.owner)
    let grouped := Sum.observedFold (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
      (mesh_corner_view images scans sources faces) faceWord
    (vertices, grouped)

/-- The canonical samplers of the four original curvature heads are shared outside all face occurrence callbacks. -/
@[expose] public def meshCurvatureViews := vectorOfFn fun quarter : Quadrant =>
  GeometricApproximation.ofNamed (positiveCurvature quarter).name

/-- A face occurrence reads only the retained sampler of its actual native curvature quadrant. -/
@[expose] public def meshFaceView (face : Fin 8) : GeometricApproximation :=
  meshCurvatureViews (Cells.quadrant face)

/-- Each original face's derived physical curvature head pays its same retained sampler. -/
@[expose] public def mesh_curvature_view (face : Fin 8) :
    NamedEquivalent (positiveCurvature (Cells.quadrant face)).name
      (meshFaceView face).toApproximation.toNamed :=
  Sum.headEquivalent (positiveCurvature (Cells.quadrant face)) (meshFaceView face)
    (vectorOfFn_apply _ _)

/-- Adopt the completed face-excess fold before forming its missing ordered whole from genuine local comparisons. -/
private def prepareMeshExcessFold (cached : Option (Sum.ObservedFold
    (meshFaceExcess images scans sources faces) meshFaceView (List.ofFn (fun face : Fin 8 => face)))) :=
  match cached with
  | some retained => retained
  | none => Sum.observedFold (meshFaceExcess images scans sources faces) meshFaceView
      (fun face => (mesh_face_curvature images scans sources faces face).trans (mesh_curvature_view face))
      (List.ofFn (fun face : Fin 8 => face))

/-- Every actual vertex is interior, and the original enumeration has its independently counted twenty-four corners. -/
private theorem mesh_vertex_inventory :
    2 * (Triangulation.Octahedron.surface.interiorVertices.length : Int) +
      (Triangulation.Octahedron.surface.boundaryVertices.length : Int) = 12 ∧
      (Reference.enumeration.vertices.map (fun _ => (1 : Int))).foldl Int.add 0 = 24 := by
  constructor <;> decide

variable
  (vertexFold : Sum.ObservedFold (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
    Reference.enumeration.vertices)
  (faceFold : Sum.ObservedFold (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
    ((List.ofFn (fun face : Fin 8 => face)).flatMap
      (Occurrence.faceEnumeration Triangulation.Octahedron.owner)))
  (balance : Expression.Source.CornerBalance Triangulation.Octahedron.surface Reference.enumeration
    Weights.Euler.half Realized.Canonical.canonicalFolds.1 (meshCornerHead images scans sources faces)
    (fun _ => meshQuarterView) vertexFold faceFold)

/-- The same original vertex-ordered corner whole gives zero total defect without any face-excess premise. -/
public def mesh_defect_zero :
    NamedEquivalent balance.defect.name (CoherentNamed.Coherence.exact 0).name := by
  have counted := mesh_corner_count images scans sources faces Reference.enumeration.vertices vertexFold.1
    vertexFold.2.2.property.1 24 mesh_vertex_inventory.2
  have half : NamedEquivalent (Multiple.intMultiple 24 (Realized.Canonical.canonicalHeads 0)).name
      (Multiple.intMultiple 12 Weights.Euler.half).name :=
    Multiple.intMultiple_twice (Realized.Canonical.canonicalHeads 0) Weights.Euler.half (NamedEquivalent.refl _) 12
  rewrite [balance.defect_original, mesh_vertex_inventory.1]
  exact (Congruence.coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
    (coherentNeg_respects _ _ (counted.trans half))).trans (Neg.coherentAdd_neg_right _)

/-- The same retained global excess reads the original Euler period after genuine native corner defects vanish. -/
@[expose] public def mesh_excess_period : NamedEquivalent balance.excess.name
    (Multiple.intMultiple Triangulation.Octahedron.owner.eulerCharacteristic
      Realized.Canonical.canonicalFolds.1).name := by
  have total : NamedEquivalent balance.total.name balance.excess.name := by
    rewrite [balance.total_original]
    exact (Congruence.coherentAdd_respects _ _ _ _
      (mesh_defect_zero images scans sources faces vertexFold faceFold balance)
      (NamedEquivalent.refl _)).trans (Add.coherentAdd_zero_left balance.excess)
  exact total.symm.trans balance.meaning

/-- Actual local curvature readings fold through the original face excess and independent Euler bookkeeping.

The same supplied corner and face wholes, local observations and balance
remain operands. The original positive native curvature heads are summed
once in original eight-face order. Genuine local physical comparisons and
quarter-source vertex defects supply the result; no Stokes, winding or
desired total relation is an input.
-/
private def mesh_curvature_period
    (localCorners : DependentVector (fun face : Fin 8 => Sum.ObservedFold
      (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
      (Occurrence.faceEnumeration Triangulation.Octahedron.owner face)))
    (localFold : Sum.ObservedFold (meshFaceExcess images scans sources faces) meshFaceView
      (List.ofFn (fun face : Fin 8 => face)))
    (curvatureWhole : CoherentNamed)
    (curvatureOriginal : curvatureWhole = Sum.sumList ((List.ofFn (fun face : Fin 8 => face)).map
      (fun face => positiveCurvature (Cells.quadrant face)))) :
    NamedEquivalent curvatureWhole.name (Multiple.intMultiple Triangulation.Octahedron.owner.eulerCharacteristic
      Realized.Canonical.canonicalFolds.1).name := by
  have localOriginal (face : Fin 8) : meshFaceExcess images scans sources faces face =
      CoherentNamed.add (localCorners.get face).1 (CoherentNamed.neg Weights.Euler.half) :=
    (mesh_face_excess_original images scans sources faces face).trans
      (congrArg (fun head => CoherentNamed.add head (CoherentNamed.neg Weights.Euler.half))
        ((mesh_corner_whole_original images scans sources faces face).trans
          (localCorners.get face).2.2.property.1.symm))
  let grouped := balance.excess_of_faces localCorners (meshFaceExcess images scans sources faces)
    localOriginal meshFaceView localFold
  let physical := Sum.equivalent_geometric_ofHeadComparisons
    (fun face : Fin 8 => positiveCurvature (Cells.quadrant face)) meshFaceView mesh_curvature_view
    (List.ofFn (fun face : Fin 8 => face)) curvatureWhole localFold.2.1 curvatureOriginal
    localFold.2.2.property.2
  exact physical.trans (localFold.2.2.val.symm.trans (grouped.trans
    (mesh_excess_period images scans sources faces vertexFold faceFold balance)))

end

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.VertexColumn

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform scale)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Topology.Surface
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners

attribute [local irreducible] Equator.metricData Vertices.poleData

/-- The old outgoing ray reads the same original curved-side endpoint derivative as a plane vector. -/
private abbrev physicalLeft (quarter : Quadrant) (selected : Fin 3) : Point Rational :=
  ⟨((Corners.lefts quarter) selected).re, ((Corners.lefts quarter) selected).im⟩

/-- The old incoming ray retains the negative terminal derivative of the same preceding curved side. -/
private abbrev physicalRight (quarter : Quadrant) (selected : Fin 3) : Point Rational :=
  ⟨((Corners.rights quarter) selected).re, ((Corners.rights quarter) selected).im⟩

/-- The genuine old curved-side ray values retain the circle speed two and both directed radial speeds. -/
private theorem physical_ray_values (quarter : Quadrant) (selected : Fin 3) :
    physicalLeft quarter selected = Quadrant.rotate quarter
      (if selected.val = 0 then ⟨1, 0⟩ else if selected.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩) ∧
      physicalRight quarter selected = Quadrant.rotate quarter
        (if selected.val = 0 then ⟨0, 1⟩ else if selected.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩) := by
  have actual := Corners.actual_pair quarter selected
  constructor
  · exact (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) actual.1).trans
      ((by decide : ∀ (quarter : Quadrant) (selected : Fin 3),
        (⟨(Sector.base quarter *
          (if selected.val = 0 then (⟨1, 0⟩ : Canonical)
           else if selected.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).re,
          (Sector.base quarter *
          (if selected.val = 0 then (⟨1, 0⟩ : Canonical)
           else if selected.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).im⟩ : Point Rational) =
          Quadrant.rotate quarter
            (if selected.val = 0 then ⟨1, 0⟩ else if selected.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)) quarter selected)
  · exact (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) actual.2).trans
      ((by decide : ∀ (quarter : Quadrant) (selected : Fin 3),
        (⟨(Sector.base quarter *
          (if selected.val = 0 then (⟨0, 1⟩ : Canonical)
           else if selected.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).re,
          (Sector.base quarter *
          (if selected.val = 0 then (⟨0, 1⟩ : Canonical)
           else if selected.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).im⟩ : Point Rational) =
          Quadrant.rotate quarter
            (if selected.val = 0 then ⟨0, 1⟩ else if selected.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)) quarter selected)

/-- The actual phi Jacobian maps both native side germs to those same original curved-side germs. -/
private theorem row_rays (quarter : Quadrant) (row : Row quarter) (selected : Fin 3) :
    transform (Matrix.RationalFunctions.eval (Point.environment (nativeVertex quarter selected)) row.2.1.jacobian)
        (nativeOutgoing quarter selected) = physicalLeft quarter selected ∧
      transform (Matrix.RationalFunctions.eval (Point.environment (nativeVertex quarter selected)) row.2.1.jacobian)
        (nativeIncoming quarter selected) = physicalRight quarter selected := by
  rcases row with ⟨⟨actual, original⟩, partials, pullback, density, coframe⟩
  cases original
  have jets := Sector.Triangle.toSector_vertex_germs quarter partials
  rewrite [(native_ray_values quarter selected).1, (native_ray_values quarter selected).2,
    native_vertex_values, (physical_ray_values quarter selected).1, (physical_ray_values quarter selected).2]
  rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) selected with rfl | rfl | rfl
  · change transform _ (Quadrant.rotate quarter ⟨1, 0⟩) = Quadrant.rotate quarter ⟨1, 0⟩ ∧
      transform _ (Quadrant.rotate quarter ⟨0, 1⟩) = Quadrant.rotate quarter ⟨0, 1⟩
    rewrite [(by decide : ∀ quarter : Quadrant, Quadrant.rotate quarter (⟨1, 0⟩ : Point Rational) =
      Quadrant.axis quarter) quarter,
      (by decide : ∀ quarter : Quadrant, Quadrant.rotate quarter (⟨0, 1⟩ : Point Rational) =
        Quadrant.axis (Quadrant.next quarter)) quarter]
    exact ⟨jets.1, jets.2.1⟩
  · change transform _ (Quadrant.rotate quarter ⟨-1, 1⟩) = Quadrant.rotate quarter ⟨0, 2⟩ ∧
      transform _ (Quadrant.rotate quarter ⟨-1, 0⟩) = Quadrant.rotate quarter ⟨-1, 0⟩
    exact ⟨jets.2.2.1.trans
      ((by decide : ∀ quarter : Quadrant, scale 2 (Quadrant.axis (Quadrant.next quarter)) =
        Quadrant.rotate quarter (⟨0, 2⟩ : Point Rational)) quarter), jets.2.2.2.1⟩
  · exact ⟨jets.2.2.2.2.1, jets.2.2.2.2.2.trans
      ((by decide : ∀ quarter : Quadrant, Quadrant.axis quarter =
        Quadrant.rotate quarter (⟨1, 0⟩ : Point Rational)) quarter)⟩

/-- Transporting only a sector's Gram index preserves both complete cached ray values. -/
private theorem sector_rays_transport {first last : Gram Rational} (original : Metric.Sector first)
    (same : first = last) :
    (Eq.ndrec original same).corner.left = original.corner.left ∧
      (Eq.ndrec original same).corner.right = original.corner.right := by
  cases same
  exact ⟨rfl, rfl⟩

/-- The original twenty-four occurrence views retain the same actual outgoing and negative incoming side jets. -/
private theorem native_rays (corner : Occurrence Triangulation.Octahedron.owner) :
    (native corner).corner.left = nativeOutgoing (Cells.quadrant corner.face) corner.position ∧
      (native corner).corner.right = nativeIncoming (Cells.quadrant corner.face) corner.position := by
  have transported := sector_rays_transport
    (nativeSector (Cells.quadrant corner.face) corner.position) (sourceData_form corner).symm
  have original := native_corner_rays (Cells.quadrant corner.face) (caches.2.get (Cells.quadrant corner.face))
    corner.position ((nativeCorners.get (Cells.quadrant corner.face)).get corner.position)
  exact ⟨transported.1.trans original.1, transported.2.trans original.2⟩

/-- The original phi map fixes the same original native mesh vertex before any chart overlap is applied. -/
private theorem fixed_point (corner : Occurrence Triangulation.Octahedron.owner) :
    (caches.2.get (Cells.quadrant corner.face)).1.val.eval
      ((Reference.inputs corner.face).points corner.position) =
        (Reference.inputs corner.face).points corner.position := by
  have original := reference_map_vertex maps maps_reference corner
  rewrite [maps_original] at original
  exact original

/-- Every retained crossed Jacobian reads the product of those same original chart partial banks. -/
public theorem overlap_jacobian (quarter : Quadrant) (saved : OverlapRow quarter) (point : Point Rational)
    (domain : Sector.Triangle.Contains quarter point)
    (overlap : Transition.Overlap ((caches.2.get quarter).1.val.eval point)) :
    Matrix.RationalFunctions.eval (Point.environment point) saved.2.jacobian =
      Matrix.mul (Matrix.RationalFunctions.eval
        (Point.environment ((caches.2.get quarter).1.val.eval point)) Transition.expressions.jacobian)
        (Matrix.RationalFunctions.eval (Point.environment point) (caches.2.get quarter).2.1.jacobian) := by
  rcases saved with ⟨⟨actual, original⟩, partials⟩
  cases original
  exact RationalMap.Expressions.jacobian_compose Transition.expressions (caches.2.get quarter).2.1 partials point
    (row_admitted _ _ _ domain).1 (Transition.map_defined _ overlap)

/-- A same-hemisphere common map carries the original native corner rays to the same old curved-cell rays. -/
private theorem same_map_rays (corner : Occurrence Triangulation.Octahedron.owner)
    (same : corner.face.val < 4 ↔ (face corner.vertex).val < 4) :
    transform (mapData corner).jacobian (native corner).corner.left =
        physicalLeft (Cells.quadrant corner.face) corner.position ∧
      transform (mapData corner).jacobian (native corner).corner.right =
        physicalRight (Cells.quadrant corner.face) corner.position := by
  have jacobian : (mapData corner).jacobian = Matrix.RationalFunctions.eval
      (Point.environment ((Reference.inputs corner.face).points corner.position))
        (caches.2.get (Cells.quadrant corner.face)).2.1.jacobian := by
    apply (mapData corner).jacobian_eq.trans
    dsimp only [expressions, map, chartRow]
    rewrite [ite_eq_left same]
    rfl
  have actual := row_rays (Cells.quadrant corner.face) (caches.2.get (Cells.quadrant corner.face)) corner.position
  rewrite [← native_point corner] at actual
  exact ⟨(congrArg₂ transform jacobian (native_rays corner).1).trans actual.1,
    (congrArg₂ transform jacobian (native_rays corner).2).trans actual.2⟩

/-- A crossed common map carries those same actual native rays through the old original overlap Jacobian. -/
private theorem crossed_map_rays (corner : Occurrence Triangulation.Octahedron.owner)
    (different : ¬ (corner.face.val < 4 ↔ (face corner.vertex).val < 4)) :
    let outer := Matrix.RationalFunctions.eval
      (Point.environment ((caches.2.get (Cells.quadrant corner.face)).1.val.eval
        ((Reference.inputs corner.face).points corner.position))) Transition.expressions.jacobian
    transform (mapData corner).jacobian (native corner).corner.left =
        transform outer (physicalLeft (Cells.quadrant corner.face) corner.position) ∧
      transform (mapData corner).jacobian (native corner).corner.right =
        transform outer (physicalRight (Cells.quadrant corner.face) corner.position) := by
  intro outer
  have jacobian : (mapData corner).jacobian = Matrix.mul outer
      (Matrix.RationalFunctions.eval (Point.environment ((Reference.inputs corner.face).points corner.position))
        (caches.2.get (Cells.quadrant corner.face)).2.1.jacobian) := by
    apply (mapData corner).jacobian_eq.trans
    dsimp only [expressions, map, chartRow]
    rewrite [ite_eq_right different]
    exact overlap_jacobian _ _ _ (native_inside corner) (crossed_inside corner different)
  have actual := row_rays (Cells.quadrant corner.face) (caches.2.get (Cells.quadrant corner.face)) corner.position
  rewrite [← native_point corner] at actual
  constructor
  · exact (congrArg₂ transform jacobian (native_rays corner).1).trans
      ((Point.Vector.transform_mul _ _ _).trans (congrArg (transform outer) actual.1))
  · exact (congrArg₂ transform jacobian (native_rays corner).2).trans
      ((Point.Vector.transform_mul _ _ _).trans (congrArg (transform outer) actual.2))

/-- Every equatorial common chart is the original primary first-incident chart of that same mesh vertex. -/
private theorem equator_primary : ∀ quarter : Quadrant, (face (Equator.Stars.vertex quarter)).val < 4 := by decide

/-- Each nonpole source germ adopts the same old curved-side rays at its actual original corner position. -/
private theorem source_germ_rays (quarter : Quadrant) (index : Equator.Stars.Index quarter) :
    let corner := Equator.Stars.occurrence quarter index
    physicalLeft (Cells.quadrant corner.face) corner.position =
        ((Equator.sourceGerms.get (Cells.quadrant corner.face)).get (Equator.Stars.slot corner)).left ∧
      physicalRight (Cells.quadrant corner.face) corner.position =
        ((Equator.sourceGerms.get (Cells.quadrant corner.face)).get (Equator.Stars.slot corner)).right := by
  intro corner
  have actual := Equator.source_fields (Cells.quadrant corner.face) (Equator.Stars.slot corner)
  have selected := Equator.Stars.nonpole quarter index
  exact ⟨(congrArg (physicalLeft (Cells.quadrant corner.face)) selected).trans actual.1.symm,
    (congrArg (physicalRight (Cells.quadrant corner.face)) selected).trans actual.2.1.symm⟩

/-- The new common maps act on the exact same old equatorial physical-germ rays, preserving original occurrences. -/
private theorem equator_map_rays (quarter : Quadrant) (index : Equator.Stars.Index quarter) :
    let corner := Equator.Stars.occurrence quarter index
    transform (mapData corner).jacobian (native corner).corner.left = Equator.Stars.initial corner ∧
      transform (mapData corner).jacobian (native corner).corner.right = Equator.Stars.terminal corner := by
  intro corner
  have incident := (Triangulation.Octahedron.surface.links (Equator.Stars.vertex quarter)).atVertex index
  have common : (face corner.vertex).val < 4 :=
    Eq.mpr (congrArg (fun vertex => (face vertex).val < 4) incident) (equator_primary quarter)
  have original := source_germ_rays quarter index
  by_cases primary : corner.face.val < 4
  · have same : corner.face.val < 4 ↔ (face corner.vertex).val < 4 := ⟨fun _ => common, fun _ => primary⟩
    have actual := same_map_rays corner same
    dsimp only [Equator.Stars.initial, Equator.Stars.terminal]
    rewrite [ite_eq_left primary, ite_eq_left primary]
    exact ⟨actual.1.trans original.1, actual.2.trans original.2⟩
  · have different : ¬ (corner.face.val < 4 ↔ (face corner.vertex).val < 4) := fun same => primary (same.mpr common)
    have actual := crossed_map_rays corner different
    have point := (fixed_point corner).trans
      ((boundary_native_point corner.face corner.position).trans (Equator.Stars.source_point quarter index))
    have jacobian : Matrix.RationalFunctions.eval
        (Point.environment ((caches.2.get (Cells.quadrant corner.face)).1.val.eval
          ((Reference.inputs corner.face).points corner.position))) Transition.expressions.jacobian =
        (Equator.mapData.get
          (Equator.vertexQuarter (Cells.quadrant corner.face) (Equator.Stars.slot corner))).jacobian :=
      (congrArg (fun point => Matrix.RationalFunctions.eval (Point.environment point) Transition.expressions.jacobian)
        point).trans (Equator.mapData.get _).jacobian_eq.symm
    have old := Equator.mappedGerms_fields Equator.metricData Equator.mapData Equator.changes
      Equator.sourceGerms (Cells.quadrant corner.face) (Equator.Stars.slot corner)
    dsimp only [Equator.Stars.initial, Equator.Stars.terminal]
    rewrite [ite_eq_right primary, ite_eq_right primary]
    exact ⟨actual.1.trans ((congrArg₂ transform jacobian original.1).trans old.1.symm),
      actual.2.trans ((congrArg₂ transform jacobian original.2).trans old.2.1.symm)⟩

/-- The retained sector view reads the actual same original Jacobian-image native rays. -/
private theorem column_rays {vertex : Fin 6} (corner : Occurrence Triangulation.Octahedron.owner)
    (incident : corner.vertex = vertex) :
    ((column ()).sector corner incident).corner.left = transform (mapData corner).jacobian (native corner).corner.left ∧
      ((column ()).sector corner incident).corner.right =
        transform (mapData corner).jacobian (native corner).corner.right := by
  have first := (column ()).left_ray corner.code
  have last := (column ()).right_ray corner.code
  have firstSame := congrArg (fun original : Occurrence Triangulation.Octahedron.owner =>
    transform (mapData original).jacobian (native original).corner.left) (Occurrence.ofCode_code corner)
  have lastSame := congrArg (fun original : Occurrence Triangulation.Octahedron.owner =>
    transform (mapData original).jacobian (native original).corner.right) (Occurrence.ofCode_code corner)
  exact ⟨((column ()).sector_readings corner incident).2.1.trans (first.trans firstSame),
    ((column ()).sector_readings corner incident).2.2.trans (last.trans lastSame)⟩

/-- The same old nonpole vertex vector adopts the original physical-germ rays without rebuilding its sector. -/
private theorem old_equator_rays (quarter : Quadrant) (index : Equator.Stars.Index quarter) :
    ((Vertices.sectors.get (Equator.Stars.vertex quarter)).get index).corner.left =
        Equator.Stars.initial (Equator.Stars.occurrence quarter index) ∧
      ((Vertices.sectors.get (Equator.Stars.vertex quarter)).get index).corner.right =
        Equator.Stars.terminal (Equator.Stars.occurrence quarter index) := by
  have original := Equator.Stars.sector_fields quarter index
  have fields :
      ((Vertices.sectors.get (Equator.Stars.vertex quarter)).get index).corner.left =
          ((Equator.Stars.sectors.get quarter).get index).corner.left ∧
        ((Vertices.sectors.get (Equator.Stars.vertex quarter)).get index).corner.right =
          ((Equator.Stars.sectors.get quarter).get index).corner.right := by
    rcases (by decide : ∀ quarter : Quadrant, quarter = 0 ∨ quarter = 1 ∨ quarter = 2 ∨ quarter = 3)
      quarter with rfl | rfl | rfl | rfl
    · exact ⟨congrArg (fun row : Vertices.Sectors 2 => (row.get index).corner.left) Vertices.sectors_original.2.2.1,
        congrArg (fun row : Vertices.Sectors 2 => (row.get index).corner.right) Vertices.sectors_original.2.2.1⟩
    · exact ⟨congrArg (fun row : Vertices.Sectors 3 => (row.get index).corner.left) Vertices.sectors_original.2.2.2.1,
        congrArg (fun row : Vertices.Sectors 3 => (row.get index).corner.right) Vertices.sectors_original.2.2.2.1⟩
    · exact ⟨congrArg (fun row : Vertices.Sectors 4 => (row.get index).corner.left) Vertices.sectors_original.2.2.2.2.1,
        congrArg (fun row : Vertices.Sectors 4 => (row.get index).corner.right) Vertices.sectors_original.2.2.2.2.1⟩
    · exact ⟨congrArg (fun row : Vertices.Sectors 5 => (row.get index).corner.left) Vertices.sectors_original.2.2.2.2.2,
        congrArg (fun row : Vertices.Sectors 5 => (row.get index).corner.right) Vertices.sectors_original.2.2.2.2.2⟩
  exact ⟨fields.1.trans original.1, fields.2.trans original.2.1⟩

/-- The actual new equatorial column and old curved-cell sector cache have identical original rays. -/
private theorem equator_sector_rays (quarter : Quadrant) (index : Equator.Stars.Index quarter) :
    let incident := (Triangulation.Octahedron.surface.links (Equator.Stars.vertex quarter)).atVertex index
    ((column ()).sector (Equator.Stars.occurrence quarter index) incident).corner.left =
        ((Vertices.sectors.get (Equator.Stars.vertex quarter)).get index).corner.left ∧
      ((column ()).sector (Equator.Stars.occurrence quarter index) incident).corner.right =
        ((Vertices.sectors.get (Equator.Stars.vertex quarter)).get index).corner.right := by
  intro incident
  have actual := column_rays (Equator.Stars.occurrence quarter index) incident
  have mapped := equator_map_rays quarter index
  have original := old_equator_rays quarter index
  exact ⟨actual.1.trans (mapped.1.trans original.1.symm), actual.2.trans (mapped.2.trans original.2.symm)⟩

/-- The original two pole links stay within their own genuine hemispheres and retain the center corner position. -/
private theorem pole_indices : ∀ (selected : Fin 2) (index : Vertices.Index (Vertices.poleVertex selected)),
    let corner := (Triangulation.Octahedron.orders (Vertices.poleVertex selected)).corners[index.val]'index.isLt
    (corner.face.val < 4 ↔ (face corner.vertex).val < 4) ∧ corner.position = 0 := by decide

/-- The new pole maps carry the actual retained native germs to the original directed axis rays. -/
private theorem pole_map_rays (selected : Fin 2) (index : Vertices.Index (Vertices.poleVertex selected)) :
    let corner := (Triangulation.Octahedron.orders (Vertices.poleVertex selected)).corners[index.val]'index.isLt
    transform (mapData corner).jacobian (native corner).corner.left = Quadrant.axis (Cells.quadrant corner.face) ∧
      transform (mapData corner).jacobian (native corner).corner.right =
        Quadrant.axis (Quadrant.next (Cells.quadrant corner.face)) := by
  intro corner
  have geometry := pole_indices selected index
  have actual := same_map_rays corner geometry.1
  have rays := physical_ray_values (Cells.quadrant corner.face) corner.position
  rewrite [geometry.2] at rays
  exact ⟨actual.1.trans ((congrArg (physicalLeft (Cells.quadrant corner.face)) geometry.2).trans (rays.1.trans
    ((by decide : ∀ quarter : Quadrant, Quadrant.rotate quarter (⟨1, 0⟩ : Point Rational) =
      Quadrant.axis quarter) _))),
    actual.2.trans ((congrArg (physicalRight (Cells.quadrant corner.face)) geometry.2).trans (rays.2.trans
      ((by decide : ∀ quarter : Quadrant, Quadrant.rotate quarter (⟨0, 1⟩ : Point Rational) =
        Quadrant.axis (Quadrant.next quarter)) _)))⟩

/-- The old pole row adopts the same original radial corner rays at every original pole occurrence. -/
private theorem old_pole_rays (selected : Fin 2) (index : Vertices.Index (Vertices.poleVertex selected)) :
    let corner := (Triangulation.Octahedron.orders (Vertices.poleVertex selected)).corners[index.val]'index.isLt
    ((Vertices.sectors.get (Vertices.poleVertex selected)).get index).corner.left =
        Quadrant.axis (Cells.quadrant corner.face) ∧
      ((Vertices.sectors.get (Vertices.poleVertex selected)).get index).corner.right =
        Quadrant.axis (Quadrant.next (Cells.quadrant corner.face)) := by
  intro corner
  have fields :
      ((Vertices.sectors.get (Vertices.poleVertex selected)).get index).corner.left =
          ((Vertices.poleRow selected).get index).corner.left ∧
        ((Vertices.sectors.get (Vertices.poleVertex selected)).get index).corner.right =
          ((Vertices.poleRow selected).get index).corner.right := by
    rcases (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) selected with rfl | rfl <;> exact ⟨rfl, rfl⟩
  rewrite [Vertices.poleRow_original] at fields
  have cached := Vertices.poleSectors_fields (Cells.quadrant corner.face)
  have rays := Cells.Pole.Corners.rays boundaries radials (fun quarter => (lefts quarter) 0)
    (fun quarter => (rights quarter) 0) Pole.left_original Pole.right_original Vertices.poleData Vertices.poleCorners
    (Cells.quadrant corner.face)
  exact ⟨fields.1.trans (cached.1.trans rays.1), fields.2.trans (cached.2.1.trans rays.2)⟩

section
attribute [local irreducible] Vertices.sectors column Triangulation.Octahedron.orders

/-- The actual new pole column and original radial sector cache have identical original rays. -/
private theorem pole_sector_rays (selected : Fin 2) (index : Vertices.Index (Vertices.poleVertex selected)) :
    let corner := (Triangulation.Octahedron.orders (Vertices.poleVertex selected)).corners[index.val]'index.isLt
    let incident := (Triangulation.Octahedron.surface.links (Vertices.poleVertex selected)).atVertex index
    ((column ()).sector corner incident).corner.left =
        ((Vertices.sectors.get (Vertices.poleVertex selected)).get index).corner.left ∧
      ((column ()).sector corner incident).corner.right =
        ((Vertices.sectors.get (Vertices.poleVertex selected)).get index).corner.right := by
  intro corner incident
  have actual := column_rays corner incident
  have mapped := pole_map_rays selected index
  have original := old_pole_rays selected index
  exact ⟨actual.1.trans (mapped.1.trans original.1.symm), actual.2.trans (mapped.2.trans original.2.symm)⟩

end

/-- Every original mesh-link occurrence keeps the same curved-cell rays in its new common-column sector. -/
private theorem link_rays (vertex : Fin 6) (index : Vertices.Index vertex) :
    let corner := (Triangulation.Octahedron.orders vertex).corners[index.val]'index.isLt
    let incident := (Triangulation.Octahedron.surface.links vertex).atVertex index
    ((column ()).sector corner incident).corner.left = ((Vertices.sectors.get vertex).get index).corner.left ∧
      ((column ()).sector corner incident).corner.right = ((Vertices.sectors.get vertex).get index).corner.right := by
  rcases (by decide : ∀ vertex : Fin 6, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨
    vertex = 3 ∨ vertex = 4 ∨ vertex = 5) vertex with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pole_sector_rays 0 index
  · exact pole_sector_rays 1 index
  · exact equator_sector_rays 0 index
  · exact equator_sector_rays 1 index
  · exact equator_sector_rays 2 index
  · exact equator_sector_rays 3 index

/-- Half-open membership of the new common-column sector is exactly that of the same old physical curved-cell sector. -/
public theorem link_contains (vertex : Fin 6) (index : Vertices.Index vertex) (cut : Point Rational) :
    let corner := (Triangulation.Octahedron.orders vertex).corners[index.val]'index.isLt
    let incident := (Triangulation.Octahedron.surface.links vertex).atVertex index
    ((column ()).sector corner incident).Contains cut ↔ ((Vertices.sectors.get vertex).get index).Contains cut := by
  intro corner incident
  change Plane.Sector.Contains _ _ cut ↔ Plane.Sector.Contains _ _ cut
  rewrite [(link_rays vertex index).1, (link_rays vertex index).2]
  rfl

/-- Each original mesh link retains its four actual bounded corner occurrences. -/
public theorem link_length : ∀ vertex : Fin 6, (Triangulation.Octahedron.orders vertex).corners.length = 4 := by decide

/-- Read the positive sector successor in each same original descending link, retaining its original bound. -/
@[expose] public def next (vertex : Fin 6) (index : Vertices.Index vertex) : Vertices.Index vertex :=
  ⟨if index.val = 0 then 3 else index.val - 1, by
    have bound : index.val < 4 := Eq.mp (congrArg (fun count => index.val < count) (link_length vertex)) index.isLt
    have small : (if index.val = 0 then 3 else index.val - 1) < 4 := by split <;> omega0
    exact Eq.mpr (congrArg (fun count => (if index.val = 0 then 3 else index.val - 1) < count)
      (link_length vertex)) small⟩

/-- The same positive successor is the original manifold's actual predecessor at each retained occurrence. -/
public theorem next_original : ∀ (vertex : Fin 6) (index : Vertices.Index vertex),
    Triangulation.Octahedron.surface.incidence.predecessor
      ((Triangulation.Octahedron.orders vertex).corners[index.val]'index.isLt) =
      some ((Triangulation.Octahedron.orders vertex).corners[(next vertex index).val]'(next vertex index).isLt) := by
  decide

/-- At an equatorial vertex the successor is exactly the old physical curved-cell successor. -/
private theorem equator_next (quarter : Quadrant) (index : Equator.Stars.Index quarter) :
    next (Equator.Stars.vertex quarter) index = Equator.Stars.positiveSuccessor quarter index := Fin.ext rfl

/-- At either actual pole the positive successor retains the genuine next quadrant of its original radial rays. -/
private theorem pole_next : ∀ (selected : Fin 2) (index : Vertices.Index (Vertices.poleVertex selected)),
    Cells.quadrant ((Triangulation.Octahedron.orders (Vertices.poleVertex selected)).corners[
      (next (Vertices.poleVertex selected) index).val]'(next (Vertices.poleVertex selected) index).isLt).face =
      Quadrant.next (Cells.quadrant ((Triangulation.Octahedron.orders (Vertices.poleVertex selected)).corners[
        index.val]'index.isLt).face) := by decide

/-- The actual next corner retains its original positive circle or radial ray speed. -/
@[expose] public def factors (vertex : Fin 6) (index : Vertices.Index vertex) : Rational :=
  if vertex.val < 2 then 1 else Equator.Stars.speed (Equator.Stars.slot
    ((Triangulation.Octahedron.orders vertex).corners[(next vertex index).val]'(next vertex index).isLt))

/-- Both pole meetings have exactly their old unit radial speed. -/
private theorem pole_factor : ∀ (selected : Fin 2) (index : Vertices.Index (Vertices.poleVertex selected)),
    factors (Vertices.poleVertex selected) index = 1 := by
  intro selected index
  rcases (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) selected with rfl | rfl <;> rfl

/-- Each nonpole factor is the same original physical successor's circle or radial speed. -/
private theorem equator_factor (quarter : Quadrant) (index : Equator.Stars.Index quarter) :
    factors (Equator.Stars.vertex quarter) index = Equator.Stars.speed
      (Equator.Stars.slot (Equator.Stars.occurrence quarter (Equator.Stars.positiveSuccessor quarter index))) := by
  unfold factors
  rewrite [ite_eq_right (by change ¬ quarter.val + 2 < 2; omega0)]
  exact congrArg (fun selected => Equator.Stars.speed (Equator.Stars.slot
    (Equator.Stars.occurrence quarter selected))) (equator_next quarter index)

/-- Every original actual ray meeting keeps its genuine strictly positive speed. -/
public theorem factors_positive (vertex : Fin 6) (index : Vertices.Index vertex) : 0 < factors vertex index := by
  unfold factors
  split
  · decide
  · exact (by decide : ∀ selected : Fin 2, (0 : Rational) < Equator.Stars.speed selected) _

/-- The old pole sectors meet at their actual next radial ray with unit speed. -/
private theorem pole_joined (selected : Fin 2) (index : Vertices.Index (Vertices.poleVertex selected)) :
    ((Vertices.sectors.get (Vertices.poleVertex selected)).get
      (next (Vertices.poleVertex selected) index)).corner.left =
      scale (factors (Vertices.poleVertex selected) index)
        ((Vertices.sectors.get (Vertices.poleVertex selected)).get index).corner.right := by
  have first := (old_pole_rays selected (next (Vertices.poleVertex selected) index)).1
  have last := (old_pole_rays selected index).2
  have matched := first.trans ((congrArg Quadrant.axis (pole_next selected index)).trans last.symm)
  exact matched.trans ((Point.Vector.scale_one _).symm.trans
    (congrArg (fun factor => scale factor
      ((Vertices.sectors.get (Vertices.poleVertex selected)).get index).corner.right)
        (pole_factor selected index).symm))

/-- The old equatorial sectors meet through the original genuine physical predecessor and retained ray speeds. -/
private theorem equator_joined (quarter : Quadrant) (index : Equator.Stars.Index quarter) :
    ((Vertices.sectors.get (Equator.Stars.vertex quarter)).get
      (next (Equator.Stars.vertex quarter) index)).corner.left =
      scale (factors (Equator.Stars.vertex quarter) index)
        ((Vertices.sectors.get (Equator.Stars.vertex quarter)).get index).corner.right := by
  have first := (old_equator_rays quarter (next (Equator.Stars.vertex quarter) index)).1
  have last := (old_equator_rays quarter index).2
  have actual := Equator.Stars.physical_joined quarter index
  have nextSame := congrArg (fun selected => Equator.Stars.initial (Equator.Stars.occurrence quarter selected))
    (equator_next quarter index)
  exact first.trans (nextSame.trans (actual.trans
    ((congrArg₂ scale (equator_factor quarter index).symm last.symm))))

/-- Every old curved-cell sector meeting is the genuine positive original manifold-link meeting. -/
private theorem old_joined (vertex : Fin 6) (index : Vertices.Index vertex) :
    ((Vertices.sectors.get vertex).get (next vertex index)).corner.left =
      scale (factors vertex index) ((Vertices.sectors.get vertex).get index).corner.right := by
  rcases (by decide : ∀ vertex : Fin 6, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨
    vertex = 3 ∨ vertex = 4 ∨ vertex = 5) vertex with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pole_joined 0 index
  · exact pole_joined 1 index
  · exact equator_joined 0 index
  · exact equator_joined 1 index
  · exact equator_joined 2 index
  · exact equator_joined 3 index

/-- The actual new common column retains all original positive predecessor ray meetings. -/
public theorem joined (vertex : Fin 6) (index : Vertices.Index vertex) :
    ((column ()).sector ((Triangulation.Octahedron.orders vertex).corners[(next vertex index).val]'
      (next vertex index).isLt) ((Triangulation.Octahedron.surface.links vertex).atVertex
        (next vertex index))).corner.left =
      scale (factors vertex index)
        ((column ()).sector ((Triangulation.Octahedron.orders vertex).corners[index.val]'index.isLt)
          ((Triangulation.Octahedron.surface.links vertex).atVertex index)).corner.right :=
  (link_rays vertex (next vertex index)).1.trans ((old_joined vertex index).trans
    (congrArg (scale (factors vertex index)) (link_rays vertex index).2.symm))

/-- The old equatorial vertex column keeps exactly the same physical-gate sector membership. -/
private theorem old_equator_contains (quarter : Quadrant) (index : Equator.Stars.Index quarter) (cut : Point Rational) :
    ((Vertices.sectors.get (Equator.Stars.vertex quarter)).get index).Contains cut ↔
      ((Equator.Stars.sectors.get quarter).get index).Contains cut := by
  change Plane.Sector.Contains _ _ cut ↔ Plane.Sector.Contains _ _ cut
  rewrite [(old_equator_rays quarter index).1, (old_equator_rays quarter index).2,
    (Equator.Stars.sector_fields quarter index).1, (Equator.Stars.sector_fields quarter index).2.1]
  rfl

/-- Each original pole membership is the same original retained radial-sector membership. -/
private theorem old_pole_contains (selected : Fin 2) (index : Vertices.Index (Vertices.poleVertex selected))
    (cut : Point Rational) :
    ((Vertices.sectors.get (Vertices.poleVertex selected)).get index).Contains cut ↔
      ((Vertices.poleRow selected).get index).Contains cut := by
  rcases (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) selected with rfl | rfl <;> rfl

/-- Genuine radial coverage supplies a cut occurrence in either distinct original pole link. -/
private theorem pole_covered (selected : Fin 2) (cut : Point Rational) (nonzero : cut ≠ ⟨0, 0⟩) :
    ∃ index : Vertices.Index (Vertices.poleVertex selected),
      ((Vertices.sectors.get (Vertices.poleVertex selected)).get index).Contains cut := by
  rcases Vertices.pole_cover selected cut nonzero with ⟨index, inside⟩
  exact ⟨index, (old_pole_contains selected index cut).mpr inside⟩

/-- The old rich physical-cell query and its genuine first-jet gates supply a unique half-open cut occurrence. -/
private theorem equator_covered (quarter : Quadrant) (cut : Point Rational) (nonzero : cut ≠ ⟨0, 0⟩) :
    ∃ index : Equator.Stars.Index quarter,
      ((Vertices.sectors.get (Equator.Stars.vertex quarter)).get index).Contains cut := by
  let saved := Cells.Equator.prepareBounds quarter cut
  let covered := Cells.Equator.tangentCover quarter cut saved
  let selected := Equator.Stars.ofPhysicalCover quarter cut saved covered nonzero
  exact ⟨selected.val, (old_equator_contains quarter selected.val cut).mpr selected.property⟩

/-- Every actual old common-chart link receives its cut from original physical-cell or pole coverage. -/
private theorem cut_covered (vertex : Fin 6) (cut : Point Rational) (nonzero : cut ≠ ⟨0, 0⟩) :
    ∃ index : Vertices.Index vertex, ((Vertices.sectors.get vertex).get index).Contains cut := by
  rcases (by decide : ∀ vertex : Fin 6, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨
    vertex = 3 ∨ vertex = 4 ∨ vertex = 5) vertex with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pole_covered 0 cut nonzero
  · exact pole_covered 1 cut nonzero
  · exact equator_covered 0 cut nonzero
  · exact equator_covered 1 cut nonzero
  · exact equator_covered 2 cut nonzero
  · exact equator_covered 3 cut nonzero

/-- Actual physical-interior separation and radial uniqueness identify the same old half-open cut occurrence. -/
public theorem old_unique (vertex : Fin 6) (first last : Vertices.Index vertex) (cut : Point Rational)
    (before : ((Vertices.sectors.get vertex).get first).Contains cut)
    (after : ((Vertices.sectors.get vertex).get last).Contains cut) : first = last := by
  rcases (by decide : ∀ vertex : Fin 6, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨
    vertex = 3 ∨ vertex = 4 ∨ vertex = 5) vertex with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Vertices.pole_unique 0 first last cut
      ((old_pole_contains 0 first cut).mp before) ((old_pole_contains 0 last cut).mp after)
  · exact Vertices.pole_unique 1 first last cut
      ((old_pole_contains 1 first cut).mp before) ((old_pole_contains 1 last cut).mp after)
  · exact Equator.Stars.unique_of_physical_interiors 0 first last cut
      ((old_equator_contains 0 first cut).mp before) ((old_equator_contains 0 last cut).mp after)
  · exact Equator.Stars.unique_of_physical_interiors 1 first last cut
      ((old_equator_contains 1 first cut).mp before) ((old_equator_contains 1 last cut).mp after)
  · exact Equator.Stars.unique_of_physical_interiors 2 first last cut
      ((old_equator_contains 2 first cut).mp before) ((old_equator_contains 2 last cut).mp after)
  · exact Equator.Stars.unique_of_physical_interiors 3 first last cut
      ((old_equator_contains 3 first cut).mp before) ((old_equator_contains 3 last cut).mp after)

/-- The new nonlinear-phi common column has its genuine complete local turn at every original mesh vertex.

Actual curved-cell ray equality transfers the old physical cut coverage
and strict-interior separation. The original positive predecessor, signed
ray speeds and closed manifold link calibrate the whole lifted turn.
-/
private theorem common_word (vertex : Fin 6) :
    Lifted.sum (commonData vertex).positive.2
      (fun index : Vertices.Index vertex =>
        ((column ()).sector ((Triangulation.Octahedron.orders vertex).corners[index.val]'index.isLt)
          ((Triangulation.Octahedron.surface.links vertex).atVertex index)).lifted (commonData vertex).positive)
      (List.ofFn (fun index : Vertices.Index vertex => index)) =
        Lifted.fullTurn (commonData vertex).positive.2 := by
  let cut : Point Rational := ⟨1, 0⟩
  have nonzero : cut ≠ ⟨0, 0⟩ := by decide
  rcases cut_covered vertex cut nonzero with ⟨selected, inside⟩
  exact (column ()).closed_link (Triangulation.Octahedron.surface.links vertex)
    (Triangulation.Octahedron.closed_links vertex) (next vertex) (next_original vertex)
    (factors vertex) (factors_positive vertex) (joined vertex) cut nonzero selected
    ((link_contains vertex selected cut).mpr inside)
    (fun index actual => old_unique vertex index selected cut ((link_contains vertex index cut).mp actual) inside)

/-- The old common metric datum retains its complete original form through the coordinate-vector view. -/
private theorem commonData_form (vertex : Fin 6) :
    (commonData vertex).form = (Vertices.vertexData.get vertex).form :=
  datum_form_transport _ (points_original vertex).symm (common_admitted vertex)

/-- The original local native density map is adopted through the exact same cached Gram index. -/
@[expose] public def sourceMaps (corner : Occurrence Triangulation.Octahedron.owner) :
    Pair.ParameterMap Rational (sourceData corner).form.determinant 1 :=
  (((nativeCorners.get (Cells.quadrant corner.face)).get corner.position).2.1.val).castSource
    (congrArg Gram.determinant (sourceData_form corner)).symm

/-- Its orientation remains the same original local density positivity on the admitted triangle. -/
public theorem sourceMaps_positive (corner : Occurrence Triangulation.Octahedron.owner) :
    0 < (sourceMaps corner).factor := by
  rewrite [sourceMaps, Pair.ParameterMap.castSource_factor]
  exact native_corner_factor_positive (Cells.quadrant corner.face) (caches.2.get (Cells.quadrant corner.face))
    corner.position ((nativeCorners.get (Cells.quadrant corner.face)).get corner.position)

/-- The original common spherical density map is adopted through its exact saved common Gram index. -/
private def targetMaps (vertex : Fin 6) :
    Pair.ParameterMap Rational (commonData vertex).form.determinant 1 :=
  (Vertices.Common.changes.get vertex).castSource (congrArg Gram.determinant (commonData_form vertex)).symm

/-- Its original positive target-density factor is retained literally. -/
private theorem targetMaps_positive (vertex : Fin 6) : 0 < (targetMaps vertex).factor := by
  rewrite [targetMaps, Pair.ParameterMap.castSource_factor]
  exact Vertices.Common.factor_positive vertex

/-- The actual native lifted face excesses of the original phi charts retain the same original mesh Euler turn.

Each local vertex is calibrated from genuine physical-cell coverage and
original side-germ ray meetings. The unchanged cached native and common
positive-density maps transport complete lifts to parameter one. The
original manifold and corner enumeration then derive the Euler relation.
-/
private theorem excess_euler :
    let reading := fun corner : Occurrence Triangulation.Octahedron.owner =>
      Lifted.transport (sourceMaps corner) (sourceMaps_positive corner)
        (by decide) ((native corner).lifted (sourceData corner).positive)
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun originalFace : Fin 8 => Lifted.compose
        (Lifted.sum (by decide : (0 : Rational) < 1) reading
          (Occurrence.faceEnumeration Triangulation.Octahedron.owner originalFace))
        (Lifted.halfTurn (by decide : (0 : Rational) < 1)).inverse)
      (List.ofFn (fun originalFace : Fin 8 => originalFace)) =
        Lifted.integerTurns (by decide : (0 : Rational) < 1)
          Triangulation.Octahedron.owner.eulerCharacteristic := by
  let cut : Point Rational := ⟨1, 0⟩
  have nonzero : cut ≠ ⟨0, 0⟩ := by decide
  rcases cut_covered 0 cut nonzero with ⟨first, firstInside⟩
  rcases cut_covered 1 cut nonzero with ⟨second, secondInside⟩
  rcases cut_covered 2 cut nonzero with ⟨third, thirdInside⟩
  rcases cut_covered 3 cut nonzero with ⟨fourth, fourthInside⟩
  rcases cut_covered 4 cut nonzero with ⟨fifth, fifthInside⟩
  rcases cut_covered 5 cut nonzero with ⟨sixth, sixthInside⟩
  let selected : DependentVector Vertices.Index :=
    .cons first (.cons second (.cons third (.cons fourth (.cons fifth (.cons sixth .nil)))))
  have inside (vertex : Fin 6) :
      ((Vertices.sectors.get vertex).get (selected.get vertex)).Contains cut := by
    rcases (by decide : ∀ vertex : Fin 6, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨
      vertex = 3 ∨ vertex = 4 ∨ vertex = 5) vertex with rfl | rfl | rfl | rfl | rfl | rfl
    · exact firstInside
    · exact secondInside
    · exact thirdInside
    · exact fourthInside
    · exact fifthInside
    · exact sixthInside
  exact (column ()).closed_excess_euler Triangulation.Octahedron.surface Reference.enumeration
    Triangulation.Octahedron.closed_links next next_original factors factors_positive joined
    (fun _ => cut) (fun _ => nonzero) selected.get
    (fun vertex => (link_contains vertex (selected.get vertex) cut).mpr (inside vertex))
    (fun vertex index actual => old_unique vertex index (selected.get vertex) cut
      ((link_contains vertex index cut).mp actual) (inside vertex))
    (by decide) targetMaps targetMaps_positive sourceMaps sourceMaps_positive

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi.VertexColumn

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows

/-- The positive curvature whole retains all eight original labelled face occurrences once. -/
@[expose] public def meshCurvatureWhole : CoherentNamed :=
  Sum.sumList ((List.ofFn (fun face : Fin 8 => face)).map
    (fun face => positiveCurvature (Cells.quadrant face)))

/-- The original independently counted mesh Euler characteristic selects its retained period multiple once. -/
@[expose] public def meshEulerPeriod : CoherentNamed :=
  Multiple.intMultiple Triangulation.Octahedron.owner.eulerCharacteristic Realized.Canonical.canonicalFolds.1

section

variable
  (images : DependentVector (fun quarter : Quadrant =>
    DependentVector (fun index : Fin 6 => Image quarter index false)))
  (scans : DependentVector (fun quarter => DependentVector (fun index : Fin 6 =>
    Comparison ((images.get quarter).get index).2.edge 1)))
  (sources : DependentVector (fun quarter => AngularSources quarter (images.get quarter) (scans.get quarter)))

/-- The original four completed native face payloads remain indexed by their same images, scans and programmes. -/
public abbrev MeshFaces := DependentVector (fun quarter => NativeFaceExcess quarter (images.get quarter)
  (scans.get quarter) (sources.get quarter))

/-- Local corner folds retain the eight original face labels and the same adopted native corner heads. -/
public abbrev MeshCornerRows (faces : MeshFaces images scans sources) :=
  DependentVector (fun face : Fin 8 => Sum.ObservedFold (meshCornerHead images scans sources faces)
    (fun _ => meshQuarterView) (Occurrence.faceEnumeration Triangulation.Octahedron.owner face))

/-- The two complete corner folds keep their independent original vertex and face orders. -/
public abbrev MeshFolds (faces : MeshFaces images scans sources) :=
  Sum.ObservedFold (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
    Reference.enumeration.vertices ×
  Sum.ObservedFold (meshCornerHead images scans sources faces) (fun _ => meshQuarterView)
    ((List.ofFn (fun face : Fin 8 => face)).flatMap (Occurrence.faceEnumeration Triangulation.Octahedron.owner))

/-- The completed local excess fold keeps the original face order and actual curvature samplers. -/
public abbrev MeshExcessFold (faces : MeshFaces images scans sources) :=
  Sum.ObservedFold (meshFaceExcess images scans sources faces) meshFaceView (List.ofFn (fun face : Fin 8 => face))

/-- A completed native reading keeps its actual face caches, observed folds and independently proved Euler comparison.

The original image, scan and source banks remain indices. Every completed
face and observation controller is retained, together with the same two
corner orders, local excess fold and shared incidence certificate. Its
curvature head keeps the original ordered physical face inventory.
-/
private abbrev NativeMeshReading :=
  (faces : MeshFaces images scans sources) ×
  (_ : MeshCornerRows images scans sources faces) ×
  (folds : MeshFolds images scans sources faces) ×
  (_ : MeshExcessFold images scans sources faces) ×
  (_ : Expression.Source.CornerBalance Triangulation.Octahedron.surface Reference.enumeration
    Weights.Euler.half Realized.Canonical.canonicalFolds.1 (meshCornerHead images scans sources faces)
    (fun _ => meshQuarterView) folds.1 folds.2) ×
  (curvature : CoherentNamed) ×
    {_meaning : NamedEquivalent curvature.name meshEulerPeriod.name //
      curvature = Sum.sumList ((List.ofFn (fun face : Fin 8 => face)).map
        (fun face => positiveCurvature (Cells.quadrant face)))}

namespace NativeMeshReading

/-- Complete the physical comparison while adopting the supplied faces, folds, incidence certificate and head. -/
private def ofCaches (faces : MeshFaces images scans sources)
    (locals : MeshCornerRows images scans sources faces) (folds : MeshFolds images scans sources faces)
    (excess : MeshExcessFold images scans sources faces)
    (balance : Expression.Source.CornerBalance Triangulation.Octahedron.surface Reference.enumeration
      Weights.Euler.half Realized.Canonical.canonicalFolds.1 (meshCornerHead images scans sources faces)
      (fun _ => meshQuarterView) folds.1 folds.2)
    (curvature : CoherentNamed)
    (original : curvature = Sum.sumList ((List.ofFn (fun face : Fin 8 => face)).map
      (fun face => positiveCurvature (Cells.quadrant face)))) : NativeMeshReading images scans sources :=
  ⟨faces, locals, folds, excess, balance, curvature,
    ⟨mesh_curvature_period images scans sources faces folds.1 folds.2 balance locals excess curvature original,
      original⟩⟩

/-- Read the same four original completed native face caches. -/
private def faces (reading : NativeMeshReading images scans sources) : MeshFaces images scans sources := reading.1

/-- Read the original per-face corner observation rows. -/
private def localCorners (reading : NativeMeshReading images scans sources) :
    MeshCornerRows images scans sources (reading.faces images scans sources) := reading.2.1

/-- Read the two completed corner folds in their original independent orders. -/
private def folds (reading : NativeMeshReading images scans sources) :
    MeshFolds images scans sources (reading.faces images scans sources) := reading.2.2.1

/-- Read the same completed local face-excess fold. -/
private def excessFold (reading : NativeMeshReading images scans sources) :
    MeshExcessFold images scans sources (reading.faces images scans sources) := reading.2.2.2.1

/-- Read the original retained incidence certificate over those same two corner folds. -/
private def balance (reading : NativeMeshReading images scans sources) :
    Expression.Source.CornerBalance Triangulation.Octahedron.surface Reference.enumeration
      Weights.Euler.half Realized.Canonical.canonicalFolds.1
      (meshCornerHead images scans sources (reading.faces images scans sources)) (fun _ => meshQuarterView)
      (reading.folds images scans sources).1 (reading.folds images scans sources).2 := reading.2.2.2.2.1

/-- Read the same retained curvature whole without another arithmetic fold or observation. -/
private def curvature (reading : NativeMeshReading images scans sources) : CoherentNamed := reading.2.2.2.2.2.1

/-- Read the completed paid comparison with the same independently selected Euler period. -/
private def meaning (reading : NativeMeshReading images scans sources) :
    NamedEquivalent (reading.curvature images scans sources).name meshEulerPeriod.name := reading.2.2.2.2.2.2.val

/-- Requested squared tolerances retain independent chronological starts on the same physical and period outputs. -/
private def compare (reading : NativeMeshReading images scans sources) (leftStart rightStart : Nat)
    (target : Rational) (positive : 0 < target) :
    Equivalence.Comparison (Name.Sampling.approximation (reading.curvature images scans sources).name)
      (Name.Sampling.approximation meshEulerPeriod.name) leftStart rightStart target :=
  (reading.meaning images scans sources).compare leftStart rightStart target positive

end NativeMeshReading

variable
  (wholes : DependentVector (fun quarter => AngularFold quarter (images.get quarter) (scans.get quarter)
    (sources.get quarter)))
  (native : DependentVector (fun quarter => NativeAngularMeaning quarter (images.get quarter) (scans.get quarter)
    (sources.get quarter)))
  (exteriors : DependentVector (fun quarter => ExteriorAngularMeanings quarter (images.get quarter)
    (scans.get quarter) (sources.get quarter)))
  (exteriorHeads : Quadrant → CoherentNamed)
  (exteriorOriginal : ∀ quarter, exteriorHeads quarter = Sum.sumList (([1, 3, 5] : List (Fin 6)).map
    (fun index => (imageAngularObservation quarter (images.get quarter) (scans.get quarter)
      (sources.get quarter) index).output)))
  (savedCorners : (quarter : Quadrant) → Option (NativeCornerSourceBank quarter (images.get quarter)
    (scans.get quarter) (sources.get quarter)))
  (savedFaces : Option (MeshFaces images scans sources))

/-- Adopt a complete native mesh reading before constructing only its missing source arithmetic and comparisons.

All programme, scan, image and whole angular observations remain original
input banks. The missing face comparisons reuse their supplied caches;
local corner folds adopt those same completed corner wholes. The shared
incidence constructor and genuine local curvature meanings supply the
whole comparison without a desired global balance premise.
-/
private def prepareNativeMeshReading (cached : Option (NativeMeshReading images scans sources)) :
    NativeMeshReading images scans sources :=
  match cached with
  | some completed => completed
  | none =>
    let faces := prepareNativeFaces images scans sources wholes native exteriors exteriorHeads exteriorOriginal
      savedCorners savedFaces
    let locals := prepareMeshCornerFolds images scans sources faces none
    let folds := prepareMeshFolds images scans sources faces none
    let excess := prepareMeshExcessFold images scans sources faces none
    let balance := Expression.Source.prepareCornerBalance Triangulation.Octahedron.surface Reference.enumeration
      Weights.Euler.half Realized.Canonical.canonicalFolds.1 Weights.Euler.twiceHalf
      (meshCornerHead images scans sources faces) (fun _ => meshQuarterView) folds.1 folds.2 none
    NativeMeshReading.ofCaches images scans sources faces locals folds excess balance meshCurvatureWhole rfl

/-- Whole-reading adoption preserves every completed face, observed fold, physical head and comparison. -/
private theorem prepareNativeMeshReading_saved (completed : NativeMeshReading images scans sources) :
    prepareNativeMeshReading images scans sources wholes native exteriors exteriorHeads exteriorOriginal
      savedCorners savedFaces (some completed) = completed := by rfl

end

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

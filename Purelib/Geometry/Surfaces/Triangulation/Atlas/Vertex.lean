module

public import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Triangles.Metric.Sector
public import Purelib.Topology.Surface.Triangulation.Link.Preparation
public import Purelib.Topology.Surface.Triangulation.Corners
public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Geometry.Surfaces.Atlas
public import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Triangles.Metric.Isometry
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Triangles.Metric.Similarity
import Purelib.Data.Fin.Cases
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Reverse
import Purelib.Data.List.Nodup
import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Geometry.Surfaces.Triangulation.Turning.Global
import Purelib.Tactic.Ring

/-!
# Original vertex sectors in a retained common chart

The column keeps the original mesh corners, physical vertices, transition
Jacobians and source/target metric datums. Construction transports the same
native rays once. A completed localized query attaches its original incident
corner without recomputing chart coverage, coordinates or numerical caches.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex

open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane.Point.Vector (transform displacement scale)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Surfaces
open Purelib.Geometry.Surfaces.Atlas
open Purelib.Geometry.Triangles
open Purelib.Topology.Polygon
open Purelib.Topology.Surface
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Topology.Surface.Triangulation (Gluing Incidence LinkOrder VertexLink Manifold CornerEnumeration)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)

universe u v

variable {Ambient : Type u} {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount}
  {points : Occurrence owner → Point Rational}
  {position : Fin faceCount → Point Rational → Ambient} {vertices : Fin vertexCount → Ambient}
  {images : ∀ corner : Occurrence owner, position corner.face (points corner) = vertices corner.vertex}
  {nativeDomain : Fin faceCount → Point Rational → Prop}
  {coordinates : Fin vertexCount → Ambient → Point Rational}
  {commonPoints : Purelib.Data.Vector (Point Rational) vertexCount}
  {coordinatesOriginal : ∀ vertex, commonPoints vertex = coordinates vertex (vertices vertex)}
  {commonPosition : Fin vertexCount → Point Rational → Ambient}
  {commonDomain : Fin vertexCount → Point Rational → Prop} {commonRegion : Fin vertexCount → Ambient → Prop}
  {charts : ∀ vertex, Chart (commonPosition vertex) (coordinates vertex)
    (commonDomain vertex) (commonRegion vertex)}
  {inside : ∀ corner : Occurrence owner, nativeDomain corner.face (points corner)}
  {commonInside : ∀ vertex, commonRegion vertex (vertices vertex)}
  {maps : Occurrence owner → RationalMap} {expressions : ∀ corner, RationalMap.Expressions (maps corner)}
  {transitions : ∀ corner : Occurrence owner, Transition (position corner.face) (coordinates corner.vertex)
    (nativeDomain corner.face) (commonRegion corner.vertex) (maps corner)}
  {mapAdmitted : ∀ corner : Occurrence owner, (expressions corner).Admitted
    (points corner)}
  {mapData : ∀ corner, RationalMap.Differential (expressions corner)
    (points corner) (mapAdmitted corner)}
  {metrics : Fin vertexCount → Field}
  {pullbacks : ∀ corner, Field.Pullback (metrics corner.vertex) (expressions corner)}
  {nativeMetrics : Occurrence owner → Field}
  {sourceAdmitted : ∀ corner : Occurrence owner, (nativeMetrics corner).Admitted
    (points corner)}
  {sourceData : ∀ corner, Field.Differential (nativeMetrics corner)
    (points corner) (sourceAdmitted corner)}
  {targetAdmitted : ∀ corner, (metrics corner.vertex).Admitted (mapData corner).image}
  {targetData : ∀ corner, Field.Differential (metrics corner.vertex) (mapData corner).image (targetAdmitted corner)}
  {commonAdmitted : ∀ vertex, (metrics vertex).Admitted (commonPoints vertex)}
  {commonData : ∀ vertex, Field.Differential (metrics vertex)
    (commonPoints vertex) (commonAdmitted vertex)}
  {positive : ∀ corner, 0 < (mapData corner).factor}
  {native : ∀ corner, Metric.Sector (sourceData corner).form}
  {nativeBase : ∀ corner : Occurrence owner, (native corner).base = points corner}
  {sourceIdentities : ∀ corner, (nativeMetrics corner).xx.Identity (pullbacks corner).source.xx ∧
    (nativeMetrics corner).xy.Identity (pullbacks corner).source.xy ∧
    (nativeMetrics corner).yy.Identity (pullbacks corner).source.yy}

include images inside commonInside coordinatesOriginal transitions in
/-- The retained original overlap differential has the common-chart coordinate of its original physical vertex. -/
private theorem image_base (corner : Occurrence owner) :
    (mapData corner).image = commonPoints corner.vertex := by
  have physical := images corner
  have region : commonRegion corner.vertex
      (position corner.face (points corner)) :=
    Eq.mpr (congrArg (commonRegion corner.vertex) physical) (commonInside corner.vertex)
  exact ((mapData corner).image_eq.trans
    (((transitions corner).coordinates _ (inside corner) region).trans
      (congrArg (coordinates corner.vertex) physical))).trans (coordinatesOriginal corner.vertex).symm

include images inside commonInside coordinatesOriginal transitions targetData in
/-- The retained target datum and common vertex datum read the same original metric at the proved chart image. -/
private theorem target_form (corner : Occurrence owner) :
    (targetData corner).form = (commonData corner.vertex).form := by
  have point := image_base (images := images) (inside := inside) (commonInside := commonInside)
    (coordinatesOriginal := coordinatesOriginal)
    (transitions := transitions) (mapData := mapData) corner
  exact (targetData corner).form_eq.trans
    ((congrArg (metrics corner.vertex).formAt point).trans (commonData corner.vertex).form_eq.symm)

include images inside commonInside coordinatesOriginal transitions targetData sourceIdentities in
/-- The original source pullback and common datum retain the same actual pointwise Gram relation. -/
private theorem form_pullback (corner : Occurrence owner) :
    (sourceData corner).form = (commonData corner.vertex).form.pullback (mapData corner).jacobian := by
  have pulled := (pullbacks corner).source_cache_of_identities (mapData corner) (targetData corner)
    (sourceData corner) (sourceIdentities corner)
  have target := target_form (images := images) (inside := inside) (commonInside := commonInside)
    (coordinatesOriginal := coordinatesOriginal) (transitions := transitions)
    (mapData := mapData) (targetData := targetData) (commonData := commonData) corner
  exact pulled.trans (congrArg (fun form => form.pullback (mapData corner).jacobian) target)

/-- The original native metric and target datums index each retained bounded corner isometry. -/
abbrev Changes := DependentVector fun code : Fin (faceCount * 3) =>
  let corner := Occurrence.ofCode owner code
  Gram.Isometry (sourceData corner).form (commonData corner.vertex).form (mapData corner).invertible

/-- Each common sector keeps the original corner code and its own actual vertex metric. -/
abbrev CommonSectors := DependentVector fun code : Fin (faceCount * 3) =>
  Metric.Sector (commonData (Occurrence.ofCode owner code).vertex).form

/-- A retained common column records its exact physical base and the two original Jacobian-image rays. -/
abbrev Column :=
  (changes : Changes (sourceData := sourceData) (commonData := commonData) (mapData := mapData)) ×
    { bank : CommonSectors (commonData := commonData) //
      ∀ code : Fin (faceCount * 3),
        let corner := Occurrence.ofCode owner code
        (bank.get code).base = commonPoints corner.vertex ∧
          commonPosition corner.vertex (bank.get code).base = vertices corner.vertex ∧
          (native corner).base = points corner ∧
          (bank.get code).corner.left = transform (mapData corner).jacobian (native corner).corner.left ∧
          (bank.get code).corner.right = transform (mapData corner).jacobian (native corner).corner.right ∧
          (bank.get code).corner.turn = (changes.get code).parameterMap.apply (native corner).corner.turn }

namespace Column

section Readback

variable (column : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
  (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
  (commonData := commonData) (native := native))

/-- Read the same retained pointwise metric isometries without constructing another bank. -/
abbrev changes := column.1

/-- Read the same retained common sectors at their original bounded corner codes. -/
abbrev sectors := column.2.val

/-- Every retained common sector starts at its original vertex's saved common coordinate. -/
theorem sector_base (code : Fin (faceCount * 3)) :
    (column.sectors.get code).base = commonPoints (Occurrence.ofCode owner code).vertex :=
  (column.2.property code).1

/-- The original common chart maps each retained sector base to the same physical mesh vertex. -/
theorem physical_base (code : Fin (faceCount * 3)) :
    commonPosition (Occurrence.ofCode owner code).vertex (column.sectors.get code).base =
      vertices (Occurrence.ofCode owner code).vertex :=
  (column.2.property code).2.1

/-- Each retained outgoing ray is the original native ray's actual Jacobian image. -/
theorem left_ray (code : Fin (faceCount * 3)) :
    (column.sectors.get code).corner.left = transform (mapData (Occurrence.ofCode owner code)).jacobian
      (native (Occurrence.ofCode owner code)).corner.left :=
  (column.2.property code).2.2.2.1

/-- Each retained incoming ray is the original native ray's actual Jacobian image. -/
theorem right_ray (code : Fin (faceCount * 3)) :
    (column.sectors.get code).corner.right = transform (mapData (Occurrence.ofCode owner code)).jacobian
      (native (Occurrence.ofCode owner code)).corner.right :=
  (column.2.property code).2.2.2.2.1

/-- The retained common corner turn uses the same saved isometry's original parameter transport. -/
theorem turn (code : Fin (faceCount * 3)) :
    (column.sectors.get code).corner.turn = (column.changes.get code).parameterMap.apply
      (native (Occurrence.ofCode owner code)).corner.turn :=
  (column.2.property code).2.2.2.2.2

/-- The original Jacobian and cached Gram isometry compare the same two retained sectors. -/
def sector_isometry (code : Fin (faceCount * 3)) :
    let corner := Occurrence.ofCode owner code
    Metric.Sector.Isometry (native corner) (column.sectors.get code) := by
  let corner := Occurrence.ofCode owner code
  exact
    .ofRays (mapData corner).invertible (column.changes.get code) 1 1 (by decide) (by decide)
      (by
        apply (column.left_ray code).trans
        apply Point.ext <;> dsimp only [corner, RationalMap.Differential.invertible] <;> ring1)
      (by
        apply (column.right_ray code).trans
        apply Point.ext <;> dsimp only [corner, RationalMap.Differential.invertible] <;> ring1)

/-- The original corner isometry preserves the complete positive lift through its retained parameter map.

The cached Jacobian and both original ray equations supply the sector
isometry. The result retains the whole lift, independently of projected
turn equality or any global vertex charge.
-/
theorem lifted (code : Fin (faceCount * 3)) :
    let corner := Occurrence.ofCode owner code
    (column.sectors.get code).lifted (commonData corner.vertex).positive =
      Lifted.transport (column.changes.get code).parameterMap (column.changes.get code).positive
        (commonData corner.vertex).positive.2 ((native corner).lifted (sourceData corner).positive) :=
  (column.sector_isometry code).lifted (sourceData (Occurrence.ofCode owner code)).positive
    (commonData (Occurrence.ofCode owner code).vertex).positive

/-- Independent positive parameter maps preserve the original native and common-sector lifts in one parameter.

Both maps and both metric owners remain operands. Their positive factors
and the cached chart isometry derive the same transported complete turn;
no map-commutation or projected-turn equality is an input.
-/
theorem lifted_common {parameter : Rational} (parameterPositive : 0 < parameter)
    (code : Fin (faceCount * 3))
    (sourceMap : Pair.ParameterMap Rational (sourceData (Occurrence.ofCode owner code)).form.determinant parameter)
    (targetMap : Pair.ParameterMap Rational
      (commonData (Occurrence.ofCode owner code).vertex).form.determinant parameter)
    (sourceFactorPositive : 0 < sourceMap.factor) (targetFactorPositive : 0 < targetMap.factor) :
    Lifted.transport targetMap targetFactorPositive parameterPositive
      ((column.sectors.get code).lifted (commonData (Occurrence.ofCode owner code).vertex).positive) =
        Lifted.transport sourceMap sourceFactorPositive parameterPositive
          ((native (Occurrence.ofCode owner code)).lifted (sourceData (Occurrence.ofCode owner code)).positive) :=
  (column.sector_isometry code).lifted_common (sourceData (Occurrence.ofCode owner code)).positive
    (commonData (Occurrence.ofCode owner code).vertex).positive parameterPositive sourceMap targetMap
    sourceFactorPositive targetFactorPositive

/-- Read one original cached sector at its certified common vertex metric.

Only the metric index is transported. The complete stored sector, including
its original point, rays and corner certificates, remains the supplied value.
-/
@[expose] def sector {vertex : Fin vertexCount} (corner : Occurrence owner)
    (incident : corner.vertex = vertex) : Metric.Sector (commonData vertex).form :=
  Eq.ndrec (motive := fun vertex => Metric.Sector (commonData vertex).form)
    (column.sectors.get corner.code)
    ((congrArg Occurrence.vertex (Occurrence.ofCode_code corner)).trans incident)

/-- Metric-index transport preserves the whole original cached sector. -/
theorem sector_original {vertex : Fin vertexCount} (corner : Occurrence owner)
    (incident : corner.vertex = vertex) :
    HEq (column.sector corner incident) (column.sectors.get corner.code) := by
  have transport {first last : Fin vertexCount} (same : first = last)
      (value : Metric.Sector (commonData first).form) :
      HEq (Eq.ndrec (motive := fun vertex => Metric.Sector (commonData vertex).form) value same) value := by
    cases same
    rfl
  exact transport _ _

/-- Reading a sector at its actual vertex preserves its original point and both retained rays. -/
theorem sector_readings {vertex : Fin vertexCount} (corner : Occurrence owner)
    (incident : corner.vertex = vertex) :
    (column.sector corner incident).base = (column.sectors.get corner.code).base ∧
      (column.sector corner incident).corner.left = (column.sectors.get corner.code).corner.left ∧
      (column.sector corner incident).corner.right = (column.sectors.get corner.code).corner.right := by
  have transport {first last : Fin vertexCount} (same : first = last)
      (value : Metric.Sector (commonData first).form) :
      let target := Eq.ndrec (motive := fun vertex => Metric.Sector (commonData vertex).form) value same
      target.base = value.base ∧ target.corner.left = value.corner.left ∧ target.corner.right = value.corner.right := by
    cases same
    exact ⟨rfl, rfl, rfl⟩
  exact transport _ _

/-- Transport an original sector isometry only along its actual occurrence and vertex indices. -/
private def sector_isometry_cast {first last : Occurrence owner} (same : first = last)
    {vertex : Fin vertexCount} (incident : last.vertex = vertex)
    (retained : Metric.Sector (commonData first.vertex).form)
    (chart : Metric.Sector.Isometry (native first) retained) :
    Metric.Sector.Isometry (native last)
      (Eq.ndrec (motive := fun vertex => Metric.Sector (commonData vertex).form) retained
        ((congrArg Occurrence.vertex same).trans incident)) := by
  cases same
  cases incident
  exact chart

/-- Read the same cached chart isometry at its original corner and certified common vertex.

Only dependent occurrence and metric indices are transported. The original
Jacobian, Gram isometry and both ray factors remain the retained value;
no metric, sector or coordinate construction is repeated.
-/
def sector_isometry_at {vertex : Fin vertexCount} (corner : Occurrence owner)
    (incident : corner.vertex = vertex) : Metric.Sector.Isometry (native corner) (column.sector corner incident) :=
  sector_isometry_cast (Occurrence.ofCode_code corner) incident (column.sectors.get corner.code)
    (column.sector_isometry corner.code)

/-- Transporting a sector's metric index commutes with its original positive parameter map. -/
private theorem sector_lifted_cast {first last : Fin vertexCount} (same : first = last)
    (value : Metric.Sector (commonData first).form) {parameter : Rational} (parameterPositive : 0 < parameter)
    (change : Pair.ParameterMap Rational (commonData last).form.determinant parameter)
    (changePositive : 0 < change.factor) :
    Lifted.transport change changePositive parameterPositive
      ((Eq.ndrec (motive := fun vertex => Metric.Sector (commonData vertex).form) value same).lifted
        (commonData last).positive) =
      Lifted.transport (change.castSource (congrArg (fun vertex => (commonData vertex).form.determinant) same).symm)
        (by rewrite [Pair.ParameterMap.castSource_factor]; exact changePositive) parameterPositive
        (value.lifted (commonData first).positive) := by
  cases same
  rfl

/-- A native corner-index transport keeps its original parameter map and complete lifted reading. -/
private theorem native_lifted_cast {first last : Occurrence owner} (same : first = last)
    {parameter : Rational} (parameterPositive : 0 < parameter)
    (change : Pair.ParameterMap Rational (sourceData last).form.determinant parameter)
    (changePositive : 0 < change.factor) :
    Lifted.transport (change.castSource (congrArg (fun corner => (sourceData corner).form.determinant) same).symm)
      (by rewrite [Pair.ParameterMap.castSource_factor]; exact changePositive) parameterPositive
      ((native first).lifted (sourceData first).positive) =
        Lifted.transport change changePositive parameterPositive ((native last).lifted (sourceData last).positive) := by
  cases same
  rfl

/-- The same whole cached sector and original native corner agree after positive transport to one parameter.

The corner's actual vertex certificate transports only dependent indices.
Both supplied parameter maps and their factors remain unchanged; the
cached chart isometry derives agreement of the complete lifted turns.
-/
theorem sector_lifted_common {vertex : Fin vertexCount} {parameter : Rational}
    (parameterPositive : 0 < parameter) (corner : Occurrence owner) (incident : corner.vertex = vertex)
    (sourceMap : Pair.ParameterMap Rational (sourceData corner).form.determinant parameter)
    (targetMap : Pair.ParameterMap Rational (commonData vertex).form.determinant parameter)
    (sourceFactorPositive : 0 < sourceMap.factor) (targetFactorPositive : 0 < targetMap.factor) :
    Lifted.transport targetMap targetFactorPositive parameterPositive
      ((column.sector corner incident).lifted (commonData vertex).positive) =
        Lifted.transport sourceMap sourceFactorPositive parameterPositive
          ((native corner).lifted (sourceData corner).positive) := by
  let sourceSame := congrArg (fun corner => (sourceData corner).form.determinant) (Occurrence.ofCode_code corner)
  let vertexSame := (congrArg Occurrence.vertex (Occurrence.ofCode_code corner)).trans incident
  let source := sourceMap.castSource sourceSame.symm
  let target := targetMap.castSource (congrArg (fun vertex => (commonData vertex).form.determinant) vertexSame).symm
  have sourcePositive : 0 < source.factor := by
    rewrite [Pair.ParameterMap.castSource_factor]
    exact sourceFactorPositive
  have targetPositive : 0 < target.factor := by
    rewrite [Pair.ParameterMap.castSource_factor]
    exact targetFactorPositive
  have original := column.lifted_common parameterPositive corner.code source target sourcePositive targetPositive
  exact (sector_lifted_cast vertexSame (column.sectors.get corner.code) parameterPositive targetMap
    targetFactorPositive).trans (original.trans
      (native_lifted_cast (Occurrence.ofCode_code corner) parameterPositive sourceMap sourceFactorPositive))

section ClosedLink

variable {gluing : Gluing owner} {checked : Incidence gluing}
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order) (closed : order.closed = true)
    (next : Fin order.corners.length → Fin order.corners.length)
    (nextOriginal : ∀ index : Fin order.corners.length, checked.predecessor (order.corners[index.val]'index.isLt) =
      some (order.corners[(next index).val]'(next index).isLt))
    (factors : Fin order.corners.length → Rational) (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index : Fin order.corners.length,
      (column.sector (order.corners[(next index).val]'(next index).isLt) (link.atVertex (next index))).corner.left =
        scale (factors index)
          (column.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).corner.right)
    (cut : Point Rational) (cutNonzero : cut ≠ ⟨0, 0⟩) (selected : Fin order.corners.length)
    (selectedInside :
      (column.sector (order.corners[selected.val]'selected.isLt) (link.atVertex selected)).Contains cut)
    (unique : ∀ index : Fin order.corners.length,
      (column.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).Contains cut → index = selected)

include closed nextOriginal factorPositive joined cutNonzero selectedInside unique

/-- The original closed link has one complete turn from its actual common sectors and unique cut coverage.

The checked predecessor map permutes the same bounded corner occurrences.
Positive ray meetings and geometric half-open coverage calibrate the turn;
no winding, source, curvature, period or Euler equality is supplied.
-/
theorem closed_link :
    Lifted.sum (commonData vertex).positive.2
      (fun index : Fin order.corners.length =>
        (column.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).lifted (commonData vertex).positive)
      (List.ofFn (fun index : Fin order.corners.length => index)) =
        Lifted.fullTurn (commonData vertex).positive.2 :=
  Metric.Sector.lifted_sum_of_cover (Item := Fin order.corners.length) (commonData vertex).positive
    (fun index : Fin order.corners.length =>
      column.sector (order.corners[index.val]'index.isLt) (link.atVertex index)) next factors
    (List.ofFn (fun index : Fin order.corners.length => index))
    (link.predecessor_permutation closed next nextOriginal) (fun index _ => factorPositive index)
    (fun index _ => joined index)
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)) cut cutNonzero selected
    (OfFn.Basic.mem_ofFn.mpr ⟨selected, rfl⟩) selectedInside (fun index _ => unique index)

/-- The original native link corners have one complete turn in any retained common positive parameter.

The geometric link calibration uses its actual common vertex metric.
Independent original source maps transport each native corner; the same
cached chart isometries derive every comparison before the ordered fold.
-/
theorem native_closed_link {parameter : Rational} (parameterPositive : 0 < parameter)
    (targetMap : Pair.ParameterMap Rational (commonData vertex).form.determinant parameter)
    (targetFactorPositive : 0 < targetMap.factor)
    (sourceMaps : ∀ index : Fin order.corners.length,
      Pair.ParameterMap Rational (sourceData (order.corners[index.val]'index.isLt)).form.determinant parameter)
    (sourceFactorPositive : ∀ index, 0 < (sourceMaps index).factor) :
    Lifted.sum parameterPositive
      (fun index : Fin order.corners.length =>
        Lifted.transport (sourceMaps index) (sourceFactorPositive index) parameterPositive
          ((native (order.corners[index.val]'index.isLt)).lifted
            (sourceData (order.corners[index.val]'index.isLt)).positive))
      (List.ofFn (fun index : Fin order.corners.length => index)) = Lifted.fullTurn parameterPositive := by
  let indices := List.ofFn (fun index : Fin order.corners.length => index)
  let sourceReading (index : Fin order.corners.length) :=
    Lifted.transport (sourceMaps index) (sourceFactorPositive index) parameterPositive
      ((native (order.corners[index.val]'index.isLt)).lifted
        (sourceData (order.corners[index.val]'index.isLt)).positive)
  let commonReading (index : Fin order.corners.length) :=
    (column.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).lifted (commonData vertex).positive
  have calibrated := column.closed_link link closed next nextOriginal factors factorPositive joined cut cutNonzero
    selected selectedInside unique
  have compared := Lifted.sum_congr parameterPositive indices sourceReading
    (fun index => Lifted.transport targetMap targetFactorPositive parameterPositive (commonReading index))
    (fun index _ => (column.sector_lifted_common parameterPositive (order.corners[index.val]'index.isLt)
      (link.atVertex index) (sourceMaps index) targetMap (sourceFactorPositive index) targetFactorPositive).symm)
  have folded := Lifted.transport_sum targetMap targetFactorPositive (commonData vertex).positive.2
    parameterPositive commonReading indices
  have transported := congrArg (Lifted.transport targetMap targetFactorPositive parameterPositive) calibrated
  exact compared.trans (folded.symm.trans (transported.trans
    (Lifted.transport_fullTurn targetMap targetFactorPositive (commonData vertex).positive.2 parameterPositive)))

end ClosedLink

/-- An ordered original native link has its genuine endpoint opening and retained complete-turn correction.

The positive fan is the reverse of the same bounded link-occurrence word.
Its original common sectors retain positive ray meetings and unique
half-open coverage at the first boundary ray. The last and first original
link corners supply the two actual boundary rays. Independent positive
source maps transport complete native lifts to the target parameter;
reflex and coincident endpoint openings keep the computed integer term.
No half-turn or prescribed boundary opening is assumed.
-/
theorem native_open_link {gluing : Gluing owner} {checked : Incidence gluing}
    {vertex : Fin vertexCount} {order : LinkOrder owner} (link : VertexLink checked vertex order)
    {count : Nat} (items : Fin (count + 1) → Fin order.corners.length)
    (wordOriginal : List.ofFn items = (List.ofFn (fun index : Fin order.corners.length => index)).reverse)
    (factors : Fin count → Rational) (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index : Fin count,
      (column.sector (order.corners[(items index.succ).val]'(items index.succ).isLt)
        (link.atVertex (items index.succ))).corner.left =
      scale (factors index)
        (column.sector (order.corners[(items index.castSucc).val]'(items index.castSucc).isLt)
          (link.atVertex (items index.castSucc))).corner.right)
    (selected : Fin order.corners.length) (selectedMember : selected ∈ List.ofFn items)
    (selectedInside :
      (column.sector (order.corners[selected.val]'selected.isLt) (link.atVertex selected)).Contains
        (column.sector (order.corners[(items 0).val]'(items 0).isLt) (link.atVertex (items 0))).corner.left)
    (unique : ∀ index ∈ List.ofFn items,
      (column.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).Contains
        (column.sector (order.corners[(items 0).val]'(items 0).isLt) (link.atVertex (items 0))).corner.left →
          index = selected)
    {parameter : Rational} (parameterPositive : 0 < parameter)
    (targetMap : Pair.ParameterMap Rational (commonData vertex).form.determinant parameter)
    (targetFactorPositive : 0 < targetMap.factor)
    (sourceMaps : ∀ index : Fin order.corners.length,
      Pair.ParameterMap Rational (sourceData (order.corners[index.val]'index.isLt)).form.determinant parameter)
    (sourceFactorPositive : ∀ index, 0 < (sourceMaps index).factor) :
    let first := (column.sector link.last link.last_vertex).corner
    let last := (column.sector link.first link.first_vertex).corner
    let endpoint := (commonData vertex).form.direction (commonData vertex).positive first.left last.right
      first.vectors_nonzero.1 last.vectors_nonzero.2
    Lifted.sum parameterPositive
      (fun index : Fin order.corners.length =>
        Lifted.transport (sourceMaps index) (sourceFactorPositive index) parameterPositive
          ((native (order.corners[index.val]'index.isLt)).lifted
            (sourceData (order.corners[index.val]'index.isLt)).positive))
      (List.ofFn (fun index : Fin order.corners.length => index)) =
        Lifted.transport targetMap targetFactorPositive parameterPositive
          (Lifted.compose (Lifted.positiveTurn (commonData vertex).positive.2 endpoint)
            (Lifted.integerTurns (commonData vertex).positive.2
              (if Direction.Before
                Direction.one endpoint then 0 else 1))) := by
  let indices := List.ofFn (fun index : Fin order.corners.length => index)
  have indicesLength : indices.length = order.corners.length := OfFn.Basic.length_ofFn
  have wordLength : count + 1 = order.corners.length := by
    have actual := congrArg List.length wordOriginal
    rewrite [OfFn.Basic.length_ofFn, Reverse.length_reverse, OfFn.Basic.length_ofFn] at actual
    exact actual
  have firstBound : 0 < indices.length := Eq.mpr (congrArg (fun length => 0 < length) indicesLength) link.length_pos
  have reverseFirstBound : 0 < indices.reverse.length :=
    Eq.mpr (congrArg (fun length => 0 < length) (Reverse.length_reverse indices)) firstBound
  have lastBound : link.lastIndex.val < indices.length :=
    Eq.mpr (congrArg (fun length => link.lastIndex.val < length) indicesLength) link.lastIndex.isLt
  have reflectedFirst : indices.length - (0 + 1) = link.lastIndex.val :=
    congrArg (fun length => length - 1) indicesLength
  have originalFirstBound : indices.length - (0 + 1) < indices.length := reflectedFirst.symm ▸ lastBound
  have firstOriginal : items 0 = link.lastIndex := by
    have beforeBound : 0 < (List.ofFn items).length := by
      rewrite [OfFn.Basic.length_ofFn]
      exact Nat.zero_lt_succ _
    have before := (OfFn.Basic.getElem_ofFn items 0 beforeBound).symm
    have middle := getElem_congr wordOriginal (Eq.refl 0) beforeBound
    have reflected := Reverse.getElem_reverse indices 0 firstBound reverseFirstBound originalFirstBound
    have index := getElem_congr (Eq.refl indices) reflectedFirst originalFirstBound
    exact before.trans (middle.trans (reflected.trans
      (index.trans (OfFn.Basic.getElem_ofFn (fun index : Fin order.corners.length => index) link.lastIndex lastBound))))
  let zero : Fin order.corners.length := ⟨0, link.length_pos⟩
  have finalBound : count < indices.length := by
    rewrite [indicesLength, ← wordLength]
    exact Nat.lt_succ_self count
  have reverseFinalBound : count < indices.reverse.length :=
    Eq.mpr (congrArg (fun length => count < length) (Reverse.length_reverse indices)) finalBound
  have reflectedFinal : indices.length - (count + 1) = zero.val := by
    change indices.length - (count + 1) = 0
    rewrite [indicesLength, ← wordLength]
    exact Nat.sub_self _
  have originalFinalBound : indices.length - (count + 1) < indices.length := reflectedFinal.symm ▸ firstBound
  have lastOriginal : items (Fin.last count) = zero := by
    have beforeBound : count < (List.ofFn items).length := by
      rewrite [OfFn.Basic.length_ofFn]
      exact Nat.lt_succ_self count
    have before := (OfFn.Basic.getElem_ofFn items (Fin.last count) beforeBound).symm
    have middle := getElem_congr wordOriginal (Eq.refl count) beforeBound
    have reflected := Reverse.getElem_reverse indices count finalBound reverseFinalBound originalFinalBound
    have index := getElem_congr (Eq.refl indices) reflectedFinal originalFinalBound
    exact before.trans (middle.trans (reflected.trans
      (index.trans (OfFn.Basic.getElem_ofFn (fun index : Fin order.corners.length => index) zero firstBound))))
  let family := fun index : Fin order.corners.length =>
    column.sector (order.corners[index.val]'index.isLt) (link.atVertex index)
  let commonReading := fun index : Fin order.corners.length => (family index).lifted (commonData vertex).positive
  have distinct : (List.ofFn items).Nodup := by
    rewrite [wordOriginal]
    exact Nodup.reverse (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))
  have actual := Metric.Sector.lifted_sum_open_of_cover (commonData vertex).positive family items factors
    factorPositive joined distinct selected selectedMember selectedInside unique
  dsimp only at actual
  rewrite [firstOriginal, lastOriginal] at actual
  let sourceReading := fun index : Fin order.corners.length =>
    Lifted.transport (sourceMaps index) (sourceFactorPositive index) parameterPositive
      ((native (order.corners[index.val]'index.isLt)).lifted
        (sourceData (order.corners[index.val]'index.isLt)).positive)
  have compared := Lifted.sum_congr parameterPositive indices sourceReading
    (fun index => Lifted.transport targetMap targetFactorPositive parameterPositive (commonReading index))
    (fun index _ => (column.sector_lifted_common parameterPositive (order.corners[index.val]'index.isLt)
      (link.atVertex index) (sourceMaps index) targetMap (sourceFactorPositive index) targetFactorPositive).symm)
  have reversed := (Lifted.sum_reverse parameterPositive
    (fun index => Lifted.transport targetMap targetFactorPositive parameterPositive (commonReading index)) indices).symm
  have sameWord := congrArg (Lifted.sum parameterPositive
    (fun index => Lifted.transport targetMap targetFactorPositive parameterPositive (commonReading index)))
      wordOriginal.symm
  have folded := Lifted.transport_sum targetMap targetFactorPositive (commonData vertex).positive.2
    parameterPositive commonReading (List.ofFn items)
  exact compared.trans (reversed.trans (sameWord.trans (folded.symm.trans
    (congrArg (Lifted.transport targetMap targetFactorPositive parameterPositive) actual))))

/-- The original open link's actual boundary opening retains its computed complete-turn correction.

The first boundary ray is the last original corner's outgoing ray; the
last boundary ray is the first corner's incoming ray. Their genuine common
Gram direction determines the half-open cut correction, retaining reflex
and coincident endpoint openings rather than imposing a half-turn.
-/
@[expose] def opening {gluing : Gluing owner} {checked : Incidence gluing}
    {vertex : Fin vertexCount} {order : LinkOrder owner} (link : VertexLink checked vertex order) :
    Lifted (commonData vertex).form.determinant :=
  let first := (column.sector link.last link.last_vertex).corner
  let last := (column.sector link.first link.first_vertex).corner
  let endpoint := (commonData vertex).form.direction (commonData vertex).positive first.left last.right
    first.vectors_nonzero.1 last.vectors_nonzero.2
  Lifted.compose (Lifted.positiveTurn (commonData vertex).positive.2 endpoint)
    (Lifted.integerTurns (commonData vertex).positive.2 (if Direction.Before Direction.one endpoint then 0 else 1))

/-- Genuine original open-fan coverage reads the same common-sector sum as its actual boundary opening.

The original native open-link law is specialized through its cached chart
parameter maps and the identity common parameter. Every complete native
lift and both true boundary rays are preserved; no opening, source or
charge equation is supplied.
-/
theorem open_link {gluing : Gluing owner} {checked : Incidence gluing}
    {vertex : Fin vertexCount} {order : LinkOrder owner} (link : VertexLink checked vertex order)
    {count : Nat} (items : Fin (count + 1) → Fin order.corners.length)
    (wordOriginal : List.ofFn items = (List.ofFn (fun index : Fin order.corners.length => index)).reverse)
    (factors : Fin count → Rational) (factorPositive : ∀ index, 0 < factors index)
    (joined : ∀ index : Fin count,
      (column.sector (order.corners[(items index.succ).val]'(items index.succ).isLt)
        (link.atVertex (items index.succ))).corner.left =
      scale (factors index)
        (column.sector (order.corners[(items index.castSucc).val]'(items index.castSucc).isLt)
          (link.atVertex (items index.castSucc))).corner.right)
    (selected : Fin order.corners.length) (selectedMember : selected ∈ List.ofFn items)
    (selectedInside :
      (column.sector (order.corners[selected.val]'selected.isLt) (link.atVertex selected)).Contains
        (column.sector (order.corners[(items 0).val]'(items 0).isLt) (link.atVertex (items 0))).corner.left)
    (unique : ∀ index ∈ List.ofFn items,
      (column.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).Contains
        (column.sector (order.corners[(items 0).val]'(items 0).isLt) (link.atVertex (items 0))).corner.left →
          index = selected) :
    Lifted.sum (commonData vertex).positive.2
      (fun index : Fin order.corners.length =>
        (column.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).lifted (commonData vertex).positive)
      (List.ofFn (fun index : Fin order.corners.length => index)) = column.opening link := by
  let identity := Pair.ParameterMap.identity (commonData vertex).form.determinant (by decide : (1 : Rational) ≠ 0)
  have identityPositive : 0 < identity.factor := by change (0 : Rational) < 1; decide
  let changes := fun index : Fin order.corners.length =>
    (column.sector_isometry_at (order.corners[index.val]'index.isLt) (link.atVertex index)).change
  let sourceMaps := fun index => (changes index).parameterMap
  have sourcePositive (index : Fin order.corners.length) : 0 < (sourceMaps index).factor := (changes index).positive
  have actual := column.native_open_link link items wordOriginal factors factorPositive joined
    selected selectedMember selectedInside unique (commonData vertex).positive.2 identity identityPositive
    sourceMaps sourcePositive
  have compared := Lifted.sum_congr (commonData vertex).positive.2
    (List.ofFn (fun index : Fin order.corners.length => index))
    (fun index =>
      (column.sector (order.corners[index.val]'index.isLt) (link.atVertex index)).lifted (commonData vertex).positive)
    (fun index => Lifted.transport (sourceMaps index) (sourcePositive index) (commonData vertex).positive.2
      ((native (order.corners[index.val]'index.isLt)).lifted
        (sourceData (order.corners[index.val]'index.isLt)).positive))
    (fun index _ => (column.sector_isometry_at (order.corners[index.val]'index.isLt) (link.atVertex index)).lifted
      (sourceData (order.corners[index.val]'index.isLt)).positive (commonData vertex).positive)
  exact compared.trans (actual.trans
    (Lifted.transport_identity (commonData vertex).form.determinant (by decide) (commonData vertex).positive.2 _))

/-- Actual native face excesses sum to the independently counted Euler turn on a closed common-chart atlas.

Each original vertex is calibrated from its checked link, positive ray
meetings and unique cut coverage. The cached chart isometries preserve all
native corner lifts through their independent positive parameter maps.
Original corner enumeration and incidence then derive the Euler coefficient;
no face-half-turn, curvature, Stokes or desired total is assumed.
-/
theorem closed_excess_euler {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (closed : ∀ vertex : Fin vertexCount, (orders vertex).closed = true)
    (next : (vertex : Fin vertexCount) → Fin (orders vertex).corners.length → Fin (orders vertex).corners.length)
    (nextOriginal : ∀ (vertex : Fin vertexCount) (index : Fin (orders vertex).corners.length),
      surface.incidence.predecessor ((orders vertex).corners[index.val]'index.isLt) =
        some ((orders vertex).corners[(next vertex index).val]'(next vertex index).isLt))
    (factors : (vertex : Fin vertexCount) → Fin (orders vertex).corners.length → Rational)
    (factorPositive : ∀ vertex index, 0 < factors vertex index)
    (joined : ∀ (vertex : Fin vertexCount) (index : Fin (orders vertex).corners.length),
      (column.sector ((orders vertex).corners[(next vertex index).val]'(next vertex index).isLt)
        ((surface.links vertex).atVertex (next vertex index))).corner.left =
      scale (factors vertex index)
        (column.sector ((orders vertex).corners[index.val]'index.isLt)
          ((surface.links vertex).atVertex index)).corner.right)
    (cuts : Fin vertexCount → Point Rational) (cutNonzero : ∀ vertex, cuts vertex ≠ ⟨0, 0⟩)
    (selected : (vertex : Fin vertexCount) → Fin (orders vertex).corners.length)
    (selectedInside : ∀ vertex,
      (column.sector ((orders vertex).corners[(selected vertex).val]'(selected vertex).isLt)
        ((surface.links vertex).atVertex (selected vertex))).Contains (cuts vertex))
    (unique : ∀ (vertex : Fin vertexCount) (index : Fin (orders vertex).corners.length),
      (column.sector ((orders vertex).corners[index.val]'index.isLt)
        ((surface.links vertex).atVertex index)).Contains (cuts vertex) → index = selected vertex)
    {parameter : Rational} (parameterPositive : 0 < parameter)
    (targetMaps : ∀ vertex, Pair.ParameterMap Rational (commonData vertex).form.determinant parameter)
    (targetFactorPositive : ∀ vertex, 0 < (targetMaps vertex).factor)
    (sourceMaps : ∀ corner, Pair.ParameterMap Rational (sourceData corner).form.determinant parameter)
    (sourceFactorPositive : ∀ corner, 0 < (sourceMaps corner).factor) :
    let reading (corner : Occurrence owner) :=
      Lifted.transport (sourceMaps corner) (sourceFactorPositive corner) parameterPositive
        ((native corner).lifted (sourceData corner).positive)
    Lifted.sum parameterPositive (fun face : Fin faceCount =>
      Lifted.compose (Lifted.sum parameterPositive reading (Occurrence.faceEnumeration owner face))
        (Lifted.halfTurn parameterPositive).inverse)
      (List.ofFn (fun face : Fin faceCount => face)) =
        Lifted.integerTurns parameterPositive owner.eulerCharacteristic := by
  intro reading
  have stars (vertex : Fin vertexCount) :
      Lifted.sum parameterPositive reading (orders vertex).corners = Lifted.fullTurn parameterPositive := by
    have actual := column.native_closed_link (surface.links vertex) (closed vertex) (next vertex)
      (nextOriginal vertex) (factors vertex) (factorPositive vertex) (joined vertex) (cuts vertex)
      (cutNonzero vertex) (selected vertex) (selectedInside vertex) (unique vertex)
      parameterPositive (targetMaps vertex) (targetFactorPositive vertex)
      (fun index => sourceMaps ((orders vertex).corners[index.val]'index.isLt))
      (fun index => sourceFactorPositive ((orders vertex).corners[index.val]'index.isLt))
    exact (Lifted.sum_getElem parameterPositive reading (orders vertex).corners).symm.trans actual
  have units (vertex : Fin vertexCount) :
      Lifted.multiple (Lifted.halfTurn parameterPositive)
        (Turning.Expression.unitWeight (orders := orders) vertex) = Lifted.fullTurn parameterPositive := by
    dsimp only [Turning.Expression.unitWeight]
    rewrite [closed vertex]
    change Lifted.compose (Lifted.compose (Lifted.zero parameterPositive) (Lifted.halfTurn parameterPositive))
      (Lifted.halfTurn parameterPositive) = Lifted.fullTurn parameterPositive
    rewrite [Lifted.zero_compose, Lifted.halfTurn_compose]
    rfl
  have vertexZero (vertex : Fin vertexCount) :
      Lifted.compose
        (Lifted.multiple (Lifted.halfTurn parameterPositive)
          (Turning.Expression.unitWeight (orders := orders) vertex))
        (Lifted.sum parameterPositive reading (orders vertex).corners).inverse = Lifted.zero parameterPositive := by
    rewrite [units vertex, stars vertex]
    exact Lifted.compose_inverse _
  have zeros := (Lifted.sum_congr parameterPositive (List.ofFn (fun vertex : Fin vertexCount => vertex))
    (fun vertex => Lifted.compose
      (Lifted.multiple (Lifted.halfTurn parameterPositive) (Turning.Expression.unitWeight (orders := orders) vertex))
      (Lifted.sum parameterPositive reading (orders vertex).corners).inverse)
    (fun _ => Lifted.zero parameterPositive) (fun vertex _ => vertexZero vertex)).trans
      (Lifted.sum_zero parameterPositive _)
  have inventory := Turning.corner_inventory_euler parameterPositive surface enumeration reading
  rewrite [zeros, Lifted.zero_compose] at inventory
  exact inventory

end Readback

include images inside commonInside coordinatesOriginal transitions targetData positive nativeBase charts in
/-- Transport the same original corner column through genuine pointwise pullback forms at its retained vertices.

Each equation concerns the supplied source and target metric datums at the
actual transition point. The original chart, physical vertex and cached
Jacobian derive the common-coordinate identification. The construction
adopts the original native forms, rays and corner fields without requiring
an identity between their symbolic rational-function owners.
-/
def ofPullbacks
    (forms : ∀ corner : Occurrence owner,
      (sourceData corner).form = (targetData corner).form.pullback (mapData corner).jacobian) :
    Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native) := by
  let changes : Changes (sourceData := sourceData) (commonData := commonData) (mapData := mapData) := .ofFn fun code =>
    let corner := Occurrence.ofCode owner code
    let datum := mapData corner
    let pulled := (sourceData corner).form
    Gram.Isometry.ofPullback datum.factor datum.factor_eq (positive corner) pulled
      ((forms corner).trans (congrArg (fun form => form.pullback datum.jacobian)
        (target_form (images := images) (inside := inside) (commonInside := commonInside)
          (coordinatesOriginal := coordinatesOriginal) (transitions := transitions)
          (targetData := targetData) (commonData := commonData) corner))) rfl
  let bank : CommonSectors (commonData := commonData) := .ofFn fun code =>
    let corner := Occurrence.ofCode owner code
    let retained := native corner
    let datum := mapData corner
    let mapped := Metric.Corner.transport (map := datum.invertible) (changes.get code) retained.corner
    let shift := displacement (transform datum.jacobian retained.base)
      (commonPoints corner.vertex)
    Metric.Sector.ofCorner (mapped.translate shift)
  refine ⟨changes, bank, ?_⟩
  intro code
  have entry := DependentVector.ofFn_get (fun code =>
    let corner := Occurrence.ofCode owner code
    let retained := native corner
    let datum := mapData corner
    let mapped := Metric.Corner.transport (map := datum.invertible) (changes.get code) retained.corner
    let shift := displacement (transform datum.jacobian retained.base)
      (commonPoints corner.vertex)
    Metric.Sector.ofCorner (mapped.translate shift)) code
  change bank.get code = _ at entry
  rewrite [entry]
  let corner := Occurrence.ofCode owner code
  let initial := transform (mapData corner).jacobian (native corner).base
  let center := commonPoints corner.vertex
  let shift := displacement initial center
  have base : Point.Affine.translationPoint shift.x shift.y initial = center := by
    apply Point.ext <;> dsimp only [shift, displacement, Point.Affine.translationPoint] <;> ring1
  refine ⟨base, ?_, nativeBase corner, rfl, rfl, rfl⟩
  exact (congrArg (commonPosition corner.vertex) base).trans
    ((congrArg (commonPosition corner.vertex) (coordinatesOriginal corner.vertex)).trans
      ((charts _).position_coordinates _ (commonInside _)))

include images inside commonInside coordinatesOriginal transitions targetData positive nativeBase charts
  sourceIdentities in
/-- Construct the original corner column by evaluating genuine coefficient identities on both retained domains.

The native metric remains independent of the symbolic pullback field.
The actual source and target caches give the pointwise pullback forms;
`ofPullbacks` then transports those same original corner fields.
-/
def ofTransitions : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
    (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
    (commonData := commonData) (native := native) :=
  ofPullbacks (images := images) (inside := inside) (commonInside := commonInside)
    (coordinatesOriginal := coordinatesOriginal) (transitions := transitions)
    (targetData := targetData) (commonData := commonData) (positive := positive)
    (nativeBase := nativeBase) (charts := charts) (fun corner =>
      (form_pullback (images := images) (inside := inside) (commonInside := commonInside)
        (coordinatesOriginal := coordinatesOriginal) (transitions := transitions)
        (mapData := mapData) (sourceData := sourceData) (targetData := targetData)
        (commonData := commonData) (sourceIdentities := sourceIdentities) corner).trans
          (congrArg (fun form => form.pullback (mapData corner).jacobian)
            (target_form (images := images) (inside := inside) (commonInside := commonInside)
              (coordinatesOriginal := coordinatesOriginal) (transitions := transitions)
              (targetData := targetData) (commonData := commonData) corner).symm))

/-- The common column reads the same supplied signed outgoing and negative incoming formal side jets.

The original derivative column stays indexed by its exact old curves.
Both start and stop parameters and the actual signed ray scales remain
supplied; no orientation or nonzero speed is inferred from preparation.
-/
theorem side_jets
    (cached : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    (curves : Fin faceCount → Fin 3 → RationalCurve)
    (differentials : ∀ face side, (curves face side).Differential)
    (starts stops : Fin faceCount → Fin 3 → Rational)
    (outgoingScale incomingScale : Occurrence owner → Rational)
    (rays : ∀ corner : Occurrence owner,
      (native corner).corner.left = scale (outgoingScale corner)
        (⟨((differentials corner.face corner.position).tangent (starts corner.face corner.position)).re,
          ((differentials corner.face corner.position).tangent (starts corner.face corner.position)).im⟩ :
          Point Rational) ∧
      (native corner).corner.right = scale (incomingScale corner)
        (⟨((differentials corner.face (Occurrence.previousPosition corner.position)).tangent
            (stops corner.face (Occurrence.previousPosition corner.position))).re,
          ((differentials corner.face (Occurrence.previousPosition corner.position)).tangent
            (stops corner.face (Occurrence.previousPosition corner.position))).im⟩ : Point Rational))
    (code : Fin (faceCount * 3)) :
    let corner := Occurrence.ofCode owner code
    (cached.2.val.get code).corner.left = transform (mapData corner).jacobian
      (scale (outgoingScale corner)
        (⟨((differentials corner.face corner.position).tangent (starts corner.face corner.position)).re,
          ((differentials corner.face corner.position).tangent (starts corner.face corner.position)).im⟩ :
          Point Rational)) ∧
      (cached.2.val.get code).corner.right = transform (mapData corner).jacobian
        (scale (incomingScale corner)
          (⟨((differentials corner.face (Occurrence.previousPosition corner.position)).tangent
              (stops corner.face (Occurrence.previousPosition corner.position))).re,
            ((differentials corner.face (Occurrence.previousPosition corner.position)).tangent
              (stops corner.face (Occurrence.previousPosition corner.position))).im⟩ : Point Rational)) := by
  have fields := cached.2.property code
  exact ⟨fields.2.2.2.1.trans (congrArg (transform (mapData _).jacobian) (rays _).1),
    fields.2.2.2.2.1.trans (congrArg (transform (mapData _).jacobian) (rays _).2)⟩

/-- Every original member of a validated link reads its own common physical vertex in the same retained column. -/
theorem link_base
    (cached : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    {gluing : Gluing owner} {checked : Incidence gluing}
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order) (corner : Occurrence owner)
    (member : corner ∈ order.corners) :
    (cached.2.val.get corner.code).base = commonPoints vertex ∧
      commonPosition vertex (cached.2.val.get corner.code).base = vertices vertex := by
  have fields := cached.2.property corner.code
  have same := (congrArg Occurrence.vertex (Occurrence.ofCode_code corner)).trans
    (link.member_vertex corner member)
  exact ⟨fields.1.trans (congrArg (fun vertex => commonPoints vertex) same),
    Eq.mp (congrArg (fun vertex => commonPosition vertex (cached.2.val.get corner.code).base = vertices vertex) same)
      fields.2.1⟩

/-- A closed common-chart selection retains an actual member of the original submitted link word. -/
abbrev Selection
    (cached : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    (order : LinkOrder owner) (direction : Point Rational) :=
  Plane.Sector.ClosedSelection
    (fun item : { corner : Occurrence owner // corner ∈ order.corners } =>
      (cached.2.val.get item.val.code).corner.left)
    (fun item : { corner : Occurrence owner // corner ∈ order.corners } =>
      (cached.2.val.get item.val.code).corner.right) direction

/-- Attach one saved localized face query to its original corner and the same retained common-sector column.

The finite three-label constructor is run only for the actual selected
face. The validated link supplies membership of that same corner. Its
closed numerical jets, true covectors, native velocity and pointwise
isometry give the retained common gates. Other faces need no ray data.
-/
def select
    (cached : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    {gluing : Gluing owner} {checked : Incidence gluing}
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order)
    {Covered : Ambient → Type v}
    {selected : ∀ point, Covered point → Fin faceCount}
    {incident : Fin faceCount → Bool} (point : Ambient)
    (localized : { query : Covered point // incident (selected point query) = true })
    (incidence : ∀ face, incident face = true →
      ∃ position : Fin 3, (⟨face, position⟩ : Occurrence owner).vertex = vertex)
    (slopes : Fin faceCount → Fin 2 → Rational)
    (closed : 0 ≤ slopes (selected point localized.val) 0 ∧ 0 ≤ slopes (selected point localized.val) 1)
    (commonVelocity : Point Rational) :
    let chosen := Occurrence.ofFaceVertex (selected point localized.val) vertex
      (incidence _ localized.property)
    let original := Occurrence.ofCode owner chosen.val.code
    (nativeVelocity : Point Rational) →
    (velocityOriginal : transform (mapData original).jacobian nativeVelocity = commonVelocity) →
    (coefficients : Fin 2 → Point Rational) → (firstSide lastSide : Fin 2) →
    (slopesOriginal : ∀ side, slopes (selected point localized.val) side =
      (coefficients side).x * nativeVelocity.x + (coefficients side).y * nativeVelocity.y) →
    (firstZero : (coefficients firstSide).x * (native original).corner.left.x +
      (coefficients firstSide).y * (native original).corner.left.y = 0) →
    (firstInward : 0 < (coefficients firstSide).x * (native original).corner.right.x +
      (coefficients firstSide).y * (native original).corner.right.y) →
    (lastZero : (coefficients lastSide).x * (native original).corner.right.x +
      (coefficients lastSide).y * (native original).corner.right.y = 0) →
    (lastInward : 0 < (coefficients lastSide).x * (native original).corner.left.x +
      (coefficients lastSide).y * (native original).corner.left.y) →
    { result : Selection cached order commonVelocity // result.val.val = chosen.val } := by
  dsimp only
  let chosen := Occurrence.ofFaceVertex (selected point localized.val) vertex
    (incidence _ localized.property)
  let original := Occurrence.ofCode owner chosen.val.code
  intro nativeVelocity velocityOriginal coefficients firstSide lastSide slopesOriginal
    firstZero firstInward lastZero lastInward
  have gate (side : Fin 2) : 0 ≤ slopes (selected point localized.val) side := by
    rcases Purelib.Data.Fin.Cases.bBackwardSampleFinTwoCases side with first | last
    · rewrite [first]
      exact closed.1
    · rewrite [last]
      exact closed.2
  have first := Plane.Sector.initial_gate_signs (native original).corner.left (native original).corner.right
    (coefficients firstSide) nativeVelocity (native original).orientation firstZero firstInward
  have last := Plane.Sector.terminal_gate_signs (native original).corner.left (native original).corner.right
    (coefficients lastSide) nativeVelocity (native original).orientation lastZero lastInward
  have nativeClosed :
      0 ≤ positionDeterminant (native original).corner.left nativeVelocity ∧
        0 ≤ positionDeterminant nativeVelocity (native original).corner.right :=
    ⟨first.1.mpr ((gate firstSide).trans_eq (slopesOriginal firstSide)),
    last.1.mpr ((gate lastSide).trans_eq (slopesOriginal lastSide))⟩
  have fields := cached.2.property chosen.val.code
  have unit (vector : Point Rational) : vector = ⟨1 * vector.x, 1 * vector.y⟩ :=
    Point.ext (Fraction.one_mul _).symm (Fraction.one_mul _).symm
  let change : Metric.Sector.Isometry (native original) (cached.2.val.get chosen.val.code) :=
    Metric.Sector.Isometry.ofRays (mapData original).invertible (cached.1.get chosen.val.code)
      1 1 (by decide) (by decide) (fields.2.2.2.1.trans (unit _)) (fields.2.2.2.2.1.trans (unit _))
  have commonClosed := (change.closed_gates nativeVelocity).mpr nativeClosed
  change 0 ≤ positionDeterminant (cached.2.val.get chosen.val.code).corner.left
      (transform (mapData original).jacobian nativeVelocity) ∧
    0 ≤ positionDeterminant (transform (mapData original).jacobian nativeVelocity)
      (cached.2.val.get chosen.val.code).corner.right at commonClosed
  rewrite [velocityOriginal] at commonClosed
  let item : { corner : Occurrence owner // corner ∈ order.corners } :=
    ⟨chosen.val, link.member_of_vertex chosen.val chosen.property.2⟩
  exact ⟨⟨item, commonClosed⟩, rfl⟩

/-- A completed selection agrees entirely with any retained value at the same original face and vertex. -/
theorem selection_eq
    (cached : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    (order : LinkOrder owner) (direction : Point Rational)
    (distinct : Occurrence.DistinctFaces owner) (face : Fin faceCount) (vertex : Fin vertexCount)
    (incident : ∃ position : Fin 3, (⟨face, position⟩ : Occurrence owner).vertex = vertex)
    (completed : { result : Selection cached order direction //
      result.val.val = (Occurrence.ofFaceVertex face vertex incident).val })
    (retained : Occurrence.AtFaceVertex owner face vertex)
    (other : Selection cached order direction) (otherOriginal : other.val.val = retained.val) :
    completed.val = other := by
  have corner := Occurrence.ofFaceVertex_factory distinct face vertex incident retained
  apply Subtype.ext
  apply Subtype.ext
  exact completed.property.trans ((congrArg Subtype.val corner).trans otherOriginal.symm)

/-- Every attached selected sector reads the same original physical vertex from its retained common column. -/
theorem selection_base
    (cached : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    {gluing : Gluing owner} {checked : Incidence gluing}
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order) (direction : Point Rational)
    (selected : Selection cached order direction) :
    (cached.2.val.get selected.val.val.code).base = commonPoints vertex ∧
      commonPosition vertex (cached.2.val.get selected.val.val.code).base = vertices vertex :=
  link_base cached link selected.val.val selected.val.property

/-- The completed original localizer payload keeps its exact original selected-face certificate. -/
abbrev LocalizedQuery (Covered : Ambient → Type v)
    (selected : ∀ point, Covered point → Fin faceCount) (incident : Fin faceCount → Bool) (point : Ambient) :=
  { query : Covered point // incident (selected point query) = true }

/-- Transporting the same whole saved payload to its retained point preserves its original selected face. -/
private theorem localized_point_index
    {Covered : Ambient → Type v} {selected : ∀ point, Covered point → Fin faceCount}
    {incident : Fin faceCount → Bool} (point target : Ambient) (same : point = target)
    (localized : LocalizedQuery Covered selected incident target) :
    selected point (Eq.mpr (congrArg (LocalizedQuery Covered selected incident) same) localized).val =
      selected target localized.val := by
  cases same
  rfl

variable {Covered : Ambient → Type v} {regions : Fin faceCount → Ambient → Prop}
  {selected : ∀ point, Covered point → Fin faceCount} {incident : Fin faceCount → Bool}
  {vertex : Fin vertexCount} {gluing : Gluing owner} {checked : Incidence gluing}
  {order : LinkOrder owner}
  (link : VertexLink checked vertex order)
  (ray : Rational → Point Rational) (extension : Rational) (extensionPositive : 0 < extension)
  (rayDomain : ∀ time : Rational, 0 ≤ time → time ≤ extension → commonDomain vertex (ray time))
  (centers variations : Fin faceCount → Rational) (nonnegative : ∀ index, 0 ≤ variations index)
  (margins : Chart.TangentCoverage.MarginRadii centers variations)
  (calibrated : Chart.TangentCoverage.Calibration extension margins)
  (coverage : ∀ point, commonRegion vertex point → Covered point)
  (coveredInside : ∀ point covered, regions (selected point covered) point)
  (gates : Fin faceCount → Ambient → Rational)
  (numerators denominators numeratorDerivatives denominatorDerivatives :
    Fin faceCount → CoordinatePolynomial)
  (interval : Interval.Bounds) (centerInside : interval.Contains 0)
  (queryInside : interval.Contains calibrated.val)
  (values : ∀ index, Quotient.Values
    (numerators index) (denominators index) (numeratorDerivatives index) (denominatorDerivatives index) interval)
  (floors : Fin faceCount → Rational) (floorPositive : ∀ index, 0 < floors index)
  (lower : ∀ index time, interval.Contains time → floors index ≤ (denominators index).eval time ^ 2)
  (rayBase : ray 0 = commonPoints vertex)
  (restrictions : ∀ index time, interval.Contains time →
    gates index (commonPosition vertex (ray time)) = (numerators index).eval time / (denominators index).eval time)
  (centersOriginal : ∀ index, centers index = gates index (commonPosition vertex (commonPoints vertex)))
  (variationsOriginal : ∀ index, variations index = Quotient.differenceBound
    (values index).numeratorBounds (values index).denominatorBounds (floors index))
  (negative : ∀ index, incident index = false → centers index < 0)
  (cellGates : ∀ index point, regions index point → 0 ≤ gates index point)
  (rowNumerators rowDenominators rowNumeratorDerivatives rowDenominatorDerivatives :
    Fin faceCount → Fin 2 → CoordinatePolynomial)
  (rowBounds : ∀ index side, Quotient.Values
    (rowNumerators index side) (rowDenominators index side)
    (rowNumeratorDerivatives index side) (rowDenominatorDerivatives index side) interval)
  (rowNumeratorOriginal : ∀ index side, rowNumeratorDerivatives index side =
    Derivative.derivative (rowNumerators index side))
  (rowDenominatorOriginal : ∀ index side, rowDenominatorDerivatives index side =
    Derivative.derivative (rowDenominators index side))
  (rowFloors : Fin faceCount → Fin 2 → Rational) (rowFloorPositive : ∀ index side, 0 < rowFloors index side)
  (rowLower : ∀ index side time, interval.Contains time →
    rowFloors index side ≤ (rowDenominators index side).eval time ^ 2)
  (slopes errors : Fin faceCount → Fin 2 → Rational)
  (slopesOriginal : ∀ index side, slopes index side =
    ((rowNumeratorDerivatives index side).eval 0 * (rowDenominators index side).eval 0 -
      (rowNumerators index side).eval 0 * (rowDenominatorDerivatives index side).eval 0) /
        (rowDenominators index side).eval 0 ^ 2)
  (errorsOriginal : ∀ index side, errors index side = Quotient.remainderBound
    (rowBounds index side).numeratorBounds (rowBounds index side).denominatorBounds
    (rowBounds index side).numeratorDerivativeBounds (rowBounds index side).denominatorDerivativeBounds
    (rowBounds index side).numeratorTaylor (rowBounds index side).denominatorTaylor (rowFloors index side))
  (rowZero : ∀ index, incident index = true → ∀ side, (rowNumerators index side).eval 0 = 0)
  (rowGateInside : ∀ index, incident index = true → regions index (commonPosition vertex (ray calibrated.val)) →
    0 ≤ (rowNumerators index 0).eval calibrated.val / (rowDenominators index 0).eval calibrated.val ∧
      0 ≤ (rowNumerators index 1).eval calibrated.val / (rowDenominators index 1).eval calibrated.val)
  (savedRadii : Purelib.Data.Vector Rational faceCount)
  (savedRadiiOriginal : savedRadii = Chart.radii slopes errors)
  (domainRadius : Rational) (domainRadiusPositive : 0 < domainRadius)
  (extensionOriginal : extension = Chart.step domainRadius savedRadii)
  (incidence : ∀ face, incident face = true →
    ∃ position : Fin 3, (⟨face, position⟩ : Occurrence owner).vertex = vertex)

/-- Adopt one completed calibrated query into its original corner and retained pointwise common-sector column.

The whole original localized payload is transported only along its saved
physical-point equation. Its original quotient and calibration readbacks
pay the closed jets. The data path reads that same query point and selected
face once, then runs the original three-label corner constructor once;
no localization, physical position, ray or numerical cache is recomputed.
-/
def adoptLocalized
    (cached : Column (points := points) (vertices := vertices) (commonPoints := commonPoints)
      (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
      (commonData := commonData) (native := native))
    (saved : Option (Covered (commonPosition vertex (ray calibrated.val))))
    (point : Ambient) (pointOriginal : point = commonPosition vertex (ray calibrated.val))
    (localized : LocalizedQuery Covered selected incident (commonPosition vertex (ray calibrated.val)))
    (localizedOriginal : localized = Chart.localize (chart := charts vertex) (extension := extension)
        (extensionPositive := extensionPositive) (rayDomain := rayDomain)
        (centers := centers) (variations := variations)
      (nonnegative := nonnegative) (margins := margins) (calibrated := calibrated) (coverage := coverage)
      (coveredInside := coveredInside) (incident := incident) (gates := gates) (numerators := numerators)
      (denominators := denominators) (numeratorDerivatives := numeratorDerivatives)
      (denominatorDerivatives := denominatorDerivatives) (interval := interval) (centerInside := centerInside)
      (queryInside := queryInside) (values := values) (floors := floors) (floorPositive := floorPositive)
      (lower := lower) (rayBase := rayBase) (restrictions := restrictions) (centersOriginal := centersOriginal)
      (variationsOriginal := variationsOriginal) (negative := negative) (cellGates := cellGates) saved)
    (commonVelocity : Point Rational) :
    let adopted := Eq.mpr (congrArg (LocalizedQuery Covered selected incident) pointOriginal) localized
    let chosen := Occurrence.ofFaceVertex (selected point adopted.val) vertex
      (incidence _ adopted.property)
    let original := Occurrence.ofCode owner chosen.val.code
    (nativeVelocity : Point Rational) →
    (velocityOriginal : transform (mapData original).jacobian nativeVelocity = commonVelocity) →
    (coefficients : Fin 2 → Point Rational) → (firstSide lastSide : Fin 2) →
    (slopesOriginal : ∀ side, slopes (selected point adopted.val) side =
      (coefficients side).x * nativeVelocity.x + (coefficients side).y * nativeVelocity.y) →
    (firstZero : (coefficients firstSide).x * (native original).corner.left.x +
      (coefficients firstSide).y * (native original).corner.left.y = 0) →
    (firstInward : 0 < (coefficients firstSide).x * (native original).corner.right.x +
      (coefficients firstSide).y * (native original).corner.right.y) →
    (lastZero : (coefficients lastSide).x * (native original).corner.right.x +
      (coefficients lastSide).y * (native original).corner.right.y = 0) →
    (lastInward : 0 < (coefficients lastSide).x * (native original).corner.left.x +
      (coefficients lastSide).y * (native original).corner.left.y) →
    { result : Selection cached order commonVelocity // result.val.val = chosen.val } := by
  dsimp only
  let adopted := Eq.mpr (congrArg (LocalizedQuery Covered selected incident) pointOriginal) localized
  let chosen := Occurrence.ofFaceVertex (selected point adopted.val) vertex (incidence _ adopted.property)
  let original := Occurrence.ofCode owner chosen.val.code
  intro nativeVelocity velocityOriginal coefficients firstSide lastSide rowSlopes
    firstZero firstInward lastZero lastInward
  have atFactory := Chart.localized_closed_gates
    (chart := charts vertex) (extension := extension) (extensionPositive := extensionPositive)
    (rayDomain := rayDomain) (centers := centers) (variations := variations) (nonnegative := nonnegative)
    (margins := margins) (calibrated := calibrated) (coverage := coverage) (coveredInside := coveredInside)
    (incident := incident) (gates := gates) (numerators := numerators) (denominators := denominators)
    (numeratorDerivatives := numeratorDerivatives) (denominatorDerivatives := denominatorDerivatives)
    (interval := interval) (centerInside := centerInside) (queryInside := queryInside) (values := values)
    (floors := floors) (floorPositive := floorPositive) (lower := lower) (rayBase := rayBase)
    (restrictions := restrictions) (centersOriginal := centersOriginal) (variationsOriginal := variationsOriginal)
    (negative := negative) (cellGates := cellGates) (rowNumerators := rowNumerators)
    (rowDenominators := rowDenominators) (rowNumeratorDerivatives := rowNumeratorDerivatives)
    (rowDenominatorDerivatives := rowDenominatorDerivatives) (rowBounds := rowBounds)
    (rowNumeratorOriginal := rowNumeratorOriginal) (rowDenominatorOriginal := rowDenominatorOriginal)
    (rowFloors := rowFloors) (rowFloorPositive := rowFloorPositive) (rowLower := rowLower)
    (slopes := slopes) (errors := errors) (slopesOriginal := slopesOriginal) (errorsOriginal := errorsOriginal)
    (rowZero := rowZero) (rowGateInside := rowGateInside) (savedRadii := savedRadii)
    (savedRadiiOriginal := savedRadiiOriginal) (domainRadius := domainRadius)
    (domainRadiusPositive := domainRadiusPositive) (extensionOriginal := extensionOriginal) saved
  have atOriginal :
      0 ≤ slopes (selected _ localized.val) 0 ∧ 0 ≤ slopes (selected _ localized.val) 1 :=
    Eq.mpr (congrArg (fun completed : LocalizedQuery Covered selected incident
        (commonPosition vertex (ray calibrated.val)) =>
      0 ≤ slopes (selected _ completed.val) 0 ∧ 0 ≤ slopes (selected _ completed.val) 1) localizedOriginal) atFactory
  have index := localized_point_index point _ pointOriginal localized
  have closed : 0 ≤ slopes (selected point adopted.val) 0 ∧ 0 ≤ slopes (selected point adopted.val) 1 :=
    Eq.mpr (congrArg (fun face => 0 ≤ slopes face 0 ∧ 0 ≤ slopes face 1) index) atOriginal
  exact select cached link point adopted incidence slopes closed commonVelocity nativeVelocity
    velocityOriginal coefficients firstSide lastSide rowSlopes firstZero firstInward lastZero lastInward

end Column

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex

end

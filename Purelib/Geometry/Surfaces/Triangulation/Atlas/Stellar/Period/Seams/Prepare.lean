module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Accuracy.Dyadic
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams.Jacobian
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams.Residual
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period.Boundary.Admission
import Purelib.Data.Vector.Dependent.Parallel
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric

/-! # Prepare the actual signed seam bounds of the original period mesh -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces (PeriodSamples)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {prepared : mesh.FacePeriodPreparation depth} {ready : ∀ face, prepared.ReadyAt face}

/-- One retained original boundary metric admission for every accepted chart polygon. -/
public abbrev BoundaryAdmissions (prepared : mesh.FacePeriodPreparation depth) (_ready : ∀ face, prepared.ReadyAt face)
    :=
  DependentVector fun face : Fin faces =>
    (charts.observed (mesh.source face)).Admission (mesh.triangles face).boundaryDomain

/-- Obtain the original boundary admissions in parallel from the same saved physical square banks. -/
@[noinline] public def boundaryAdmissions (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) : BoundaryAdmissions prepared ready :=
  DependentVector.ofFnParallelWith 8 fun face =>
    let source := prepared.sources face (ready face)
    (mesh.triangles face).boundaryAdmission source.1 source.2

set_option genInjectivity false in
/-- One original side's metric admission and uniform weighted geodesic bounds. -/
public structure SideBounds (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face)
    (corner : Corner mesh.owner) where
  /-- The original face's retained boundary metric, covering its whole original directed side. -/
  admission : (charts.observed (mesh.source corner.face)).Admission (mesh.triangles corner.face).boundaryDomain
  /-- The original side's magnitude and slope, using the same metric and actual directed unit clock. -/
  geodesic : (mesh.triangles corner.face).EdgeGeodesicBounds
    (prepared.sources corner.face (ready corner.face)).2.connection corner.position

/-- Compute the original side's bounds from its already stored source-face admission. -/
@[noinline] public def sideBounds (admissions : BoundaryAdmissions prepared ready) (corner : Corner mesh.owner) :
    SideBounds prepared ready corner :=
  let triangle := mesh.triangles corner.face
  let checked := admissions.get corner.face
  let sources := (prepared.sources corner.face (ready corner.face)).2
  ⟨checked, triangle.edgeGeodesicBoundsOn checked sources.connection corner.position triangle.enclosure
    (fun point member => triangle.enclosed point (triangle.boundaryDomain_contains point member))
    (triangle.edge_mem_boundaryDomain corner.position)⟩

namespace SideBounds

variable {first last : Corner mesh.owner}

/-- The actual original metric stays admitted at every original unit time. -/
public theorem admittedAt (saved : SideBounds prepared ready first) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (charts.observed (mesh.source first.face)).Admitted ((mesh.triangles first.face).edge first.position time) :=
  saved.admission.admitted _ ((mesh.triangles first.face).edge_mem_boundaryDomain first.position time lower upper)

/-- The two original determinants and the Euclidean period reference share this positive band. -/
public def band (source : SideBounds prepared ready first) (target : SideBounds prepared ready last) :
    Interval.Bounds :=
  ⟨min 1 (min source.admission.determinantLower target.admission.determinantLower),
    max 1 (max source.geodesic.determinantUpper target.geodesic.determinantUpper),
    (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩

/-- Both original metric floors give strict positivity on the shared band's lower endpoint. -/
public theorem band_positive (source : SideBounds prepared ready first) (target : SideBounds prepared ready last) :
    0 < (source.band target).lower := by
  unfold band
  exact Basic.lt_min (by decide +kernel)
    (Basic.lt_min source.admission.determinant.property.1 target.admission.determinant.property.1)

/-- The shared band contains the original Euclidean period reference. -/
public theorem band_unit (source : SideBounds prepared ready first) (target : SideBounds prepared ready last) :
    (source.band target).Contains 1 := by
  unfold band
  exact ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩

private theorem determinantInside (saved : SideBounds prepared ready first) (domain : Interval.Bounds)
    (floor : domain.lower ≤ saved.admission.determinantLower)
    (ceiling : saved.geodesic.determinantUpper ≤ domain.upper)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    domain.Contains (((charts.observed (mesh.source first.face)).formAt
      ((mesh.triangles first.face).edge first.position time)).determinant) :=
  ⟨floor.trans (saved.admission.determinant.property.2 _
      ((mesh.triangles first.face).edge_mem_boundaryDomain first.position time lower upper)),
    (saved.geodesic.determinant_le time lower upper).trans ceiling⟩

/-- The first original directed determinant belongs to the shared band. -/
public theorem first_inside (source : SideBounds prepared ready first) (target : SideBounds prepared ready last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (source.band target).Contains (((charts.observed (mesh.source first.face)).formAt
      ((mesh.triangles first.face).edge first.position time)).determinant) := by
  apply source.determinantInside
  · unfold band
    exact (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  · unfold band
    exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  · exact lower
  · exact upper

/-- The second original directed determinant belongs to the same shared band. -/
public theorem last_inside (source : SideBounds prepared ready first) (target : SideBounds prepared ready last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (source.band target).Contains (((charts.observed (mesh.source last.face)).formAt
      ((mesh.triangles last.face).edge last.position time)).determinant) := by
  apply target.determinantInside
  · unfold band
    exact (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  · unfold band
    exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)
  · exact lower
  · exact upper

end SideBounds

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

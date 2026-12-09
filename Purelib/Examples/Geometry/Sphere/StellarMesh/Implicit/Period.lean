module

public import Purelib.Examples.Geometry.Sphere.StellarMesh.Implicit
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Accuracy
-- The comparison keeps exactly the native cell fold of squareCurvature.
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Period
-- The final theorem keeps the original normalization and physical boundary folds.
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Period.Samples
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mesh
import Purelib.Data.List.Map

/-! # Original finite sphere period samples from the sparse equation -/

namespace Purelib.Examples.Geometry.Sphere.StellarMesh

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodObservation)
open Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface (SquareCell squareCells squareCurvature)
open Purelib.Geometry.Space
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces (PeriodSamples)
open Purelib.Geometry.Triangles
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation

variable {vertices faces metricDepth : Nat} {supplied : Stellar.Mesh Octahedron.owner charts vertices faces}
  {prepared : supplied.FacePeriodPreparation metricDepth} {ready : ∀ face, prepared.ReadyAt face}
  {grid clock : Quadrature}

/-- Evaluate the equation's actual Gaussian scalar at the original physical chart sample.

The square uses the same chart parameter, signed Jacobian, compact
metric determinant and rational period weight as the existing reader.
-/
private def equationSquareSample (face : Fin faces) (region : Region (supplied.triangles face).boundaryLoop)
    (grid : Quadrature) (cell : SquareCell region.triangles) (tag : Canonical) : Rational :=
  let native : Point Rational := ⟨tag.re, tag.im⟩
  let square := region.surface.squareMap cell
  let parameter := square.eval native
  let position := charts.position (supplied.source face) parameter
  let jacobian := (RationalMap.Expressions.ofMap square).determinant.eval (environment native)
  let determinant := (charts.observed (supplied.source face)).determinant.eval (environment parameter)
  (Sphere.gaussian (Sphere.environment position) * jacobian) * grid.density determinant

/-- Read the equation-differentiated Gaussian samples at every original native tag of this accepted face.

The original checked face bank selects its square inventory and the same
two auxiliary and native grids.
-/
public def equationFaceArea (prepared : supplied.FacePeriodPreparation metricDepth)
    (ready : ∀ face, prepared.ReadyAt face) (grid clock : Quadrature) (face : Fin faces) : Rational :=
  let region := (prepared.sources face (ready face)).1
  let native := Mesh.uniform Box.unit clock.depth
  ((squareCells region.triangles).map (fun cell => native.reading (equationSquareSample face region grid cell))).sum

/-- Each original area observation equals the equation-differentiated fold at its own tags and weights.

The retained face observations identify the supplied grids. The original
square admission justifies replacing the sampled chart curvature at each
actual tag with the equation's curvature at the same ambient point.
-/
public theorem equationFaceArea_eq (reading : FacePeriodPreparation.Reading prepared ready grid clock)
    (face : Fin faces) :
    equationFaceArea prepared ready grid clock face = (reading.observations.get face).totals.area := by
  let saved := prepared.sources face (ready face)
  let region := saved.1
  let sources := saved.2
  let maps := fun cell => RationalMap.Expressions.ofMap (region.surface.squareMap cell)
  have original := (congrArg (fun observations : prepared.Observations ready grid clock => observations.get face)
    reading.observationsOriginal).trans (prepared.observe_original ready grid clock face)
  rw [original]
  let observed := PeriodObservation.observeFrom sources grid clock grid.depth clock.depth rfl rfl
  change equationFaceArea prepared ready grid clock face = observed.totals.area
  rw [observed.totals.area_eq]
  change equationFaceArea prepared ready grid clock face =
    region.surface.readSquareCurvature sources.curvature grid clock
  rw [region.surface.readSquareCurvature_eq maps sources.curvature grid clock]
  unfold equationFaceArea squareCurvature
  apply congrArg List.sum
  apply Map.map_congr_left
  intro cell _
  apply Mesh.reading_congr
  intro tag member
  let native : Point Rational := ⟨tag.re, tag.im⟩
  let parameter := (region.surface.squareMap cell).eval native
  have inside : BarycentricSquare.Domain native := member
  have image : region.surface.squareImage cell parameter := ⟨native, inside, rfl⟩
  have admitted := (sources.admission cell).admitted parameter image
  have scalar := chart_gaussian_eq_equation supplied face parameter sources.curvature admitted
  dsimp only [equationSquareSample, Period.mappedCurvature, maps]
  rw [scalar]

/-- The signed equation reading uses the same original area normalizer and physical boundary observations. -/
public def equationTotal (reading : FacePeriodPreparation.Reading prepared ready grid clock) : Rational :=
  ((List.ofFn fun face : Fin faces => face).map fun face =>
    equationFaceArea prepared ready grid clock face / (reading.observations.get face).period).sum +
    reading.samples.smooth + reading.samples.corners

/-- The original reader has exactly the same signed finite total as the original equation samples. -/
public theorem equationTotal_eq (reading : FacePeriodPreparation.Reading prepared ready grid clock) :
    equationTotal reading = reading.samples.total := by
  unfold equationTotal PeriodSamples.total PeriodSamples.area
  apply congrArg (fun area => area + reading.samples.smooth + reading.samples.corners)
  apply congrArg List.sum
  apply Map.map_congr_left
  intro face _
  exact congrArg (fun area => area / (reading.observations.get face).period) (equationFaceArea_eq reading face)

/-- A paid original sphere request pays the same equation reading against the independently counted Euler value two. -/
public theorem equationTotal_paid {refinements : Nat}
    {prepared : (mesh refinements).FacePeriodPreparation metricDepth} {ready : ∀ face, prepared.ReadyAt face}
    {request : Request} (paid : FacePeriodPreparation.PaidReading prepared ready request) :
    (equationTotal paid.reading - 2) ^ 2 < request.targetSq := by
  rw [equationTotal_eq]
  have original := paid.paid
  rw [euler refinements] at original
  exact original

end Purelib.Examples.Geometry.Sphere.StellarMesh

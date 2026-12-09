module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Faces
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period.Boundary
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Period.Samples
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Vector.Dependent.Parallel
import Purelib.Tactic.Ring

/-! # Assembling the original rational samples of a prepared chart mesh -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodObservation)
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

set_option genInjectivity false in
/-- The original finite observations and their grouped original directed boundary contributions.

The stored observations retain the shared period and native subdivision.
An original outgoing side or vertex is read from its cached boundary
groups, with the actual directed slot clocks as their source.
-/
public structure Reading (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (grid clock : Quadrature) where
  /-- The exact original area, boundary and corner observations on each face. -/
  observations : prepared.Observations ready grid clock
  /-- The observations come from the original checked face banks and both supplied grids. -/
  observationsOriginal : observations = prepared.observe ready grid clock
  /-- The actual three side and vertex groups of those same observations. -/
  boundary : DependentVector fun face : Fin faces => Triangle.BoundaryReading (observations.get face)
  /-- Each cached boundary group uses the same original observation. -/
  boundaryOriginal : ∀ face, boundary.get face = Triangle.readBoundary (observations.get face)

/-- Read the original area and boundary of every mesh face once in parallel at the given shared grids. -/
@[noinline] public def read (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face)
    (grid clock : Quadrature) : Reading prepared ready grid clock :=
  let observations := prepared.observe ready grid clock
  let group (face : Fin faces) : Triangle.BoundaryReading (observations.get face) :=
    Triangle.readBoundary (observations.get face)
  ⟨observations, rfl, DependentVector.ofFnParallelWith 8 group, DependentVector.ofFnParallelWith_get 8 group⟩

/-- Read every mesh face in parallel reusing certified precomputed face areas without recomputing area quadrature. -/
@[noinline] public def readWithAreas (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (grid clock : Quadrature) (areas : Fin faces → Rational)
    (areasEq : ∀ face,
      let pair := prepared.sources face (ready face)
      areas face = pair.1.surface.readSquareCurvatureOfAdmissions pair.2.curvature pair.2.admission
        pair.2.constantGaussian grid clock) : Reading prepared ready grid clock :=
  let observations := prepared.observeWithAreas ready grid clock areas areasEq
  let group (face : Fin faces) : Triangle.BoundaryReading (observations.get face) :=
    Triangle.readBoundary (observations.get face)
  ⟨observations, prepared.observeWithAreas_eq ready grid clock areas areasEq,
    DependentVector.ofFnParallelWith 8 group, DependentVector.ofFnParallelWith_get 8 group⟩

namespace Reading

variable {grid clock : Quadrature}

/-- Select the original curvature, directed side and interior sector at each actual mesh occurrence.

An interior sector of a positively oriented triangle is half a turn minus
its measured exterior turn. The actual ordered link assembles these into
the physical exterior turns, including reentrant vertices.
-/
@[expose] public def samples (saved : Reading prepared ready grid clock) : PeriodSamples mesh.surface where
  curvature face := let observed := saved.observations.get face; observed.totals.area / observed.period
  geodesic corner := (saved.boundary.get corner.face).side corner.position
  sector corner := 1 / 2 - (saved.boundary.get corner.face).corner corner.position

/-- The signed original face residual is the same local polygon total minus one full turn.

Inserted straight-side joins have already been discharged by the original
boundary grouping. The three sectors take the place of the three measured
exterior turns without moving the area or smooth observations.
-/
public theorem faceResidual_eq (saved : Reading prepared ready grid clock) (face : Fin faces) :
    saved.samples.faceResidual face = (saved.observations.get face).total - 1 := by
  let observed := saved.observations.get face
  let boundary := saved.boundary.get face
  have smooth := boundary.side_sum
  have corners := boundary.corner_sum
  unfold PeriodSamples.faceResidual
  change observed.totals.area / observed.period + (boundary.side 0 + (boundary.side 1 + (boundary.side 2 + 0))) +
      1 / 2 -
    ((1 / 2 - boundary.corner 0) + ((1 / 2 - boundary.corner 1) + ((1 / 2 - boundary.corner 2) + 0))) =
      observed.total - 1
  calc
    _ = observed.totals.area / observed.period + (boundary.side 0 + boundary.side 1 + boundary.side 2) +
        (boundary.corner 0 + boundary.corner 1 + boundary.corner 2) - 2 * (1 / 2) := by ring1
    _ = _ := by
      rw [show (2 : Rational) * (1 / 2) = 1 by decide +kernel, smooth, corners, PeriodObservation.total]
      simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Check the original three signed atlas readings against the independent Euler count at this finite attempt. -/
public def check (saved : Reading prepared ready grid clock) (request : Request) :
    saved.samples.Payment request :=
  saved.samples.check request

end Reading

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Reading
public import Purelib.Geometry.Rational.Polygon.Vertical.Period.Reader
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Period.Samples.Budget
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Common observation depths for the original face residuals of a chart mesh -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces (PeriodSamples)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodSources)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}
  {prepared : mesh.FacePeriodPreparation depth} {ready : ∀ face, prepared.ReadyAt face} {target : Request}

/-- The original local polygon depth selections at all the retained mesh faces. -/
public abbrev GridCutoffs (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face)
    (target : Request) :=
  DependentVector fun face => PeriodSources.GridCutoffs (prepared.sources face (ready face)).2 target

/-- Prepare the original local face schedules once for the selected error budget. -/
@[noinline] public def gridCutoffs (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face)
    (target : Request) : GridCutoffs prepared ready target :=
  DependentVector.ofFn fun face => PeriodSources.gridCutoffs (prepared.sources face (ready face)).2 target

/-- Schedule every actual face against its share of the common global error request. -/
public def localGridCutoffs (prepared : mesh.FacePeriodPreparation depth) (ready : ∀ face, prepared.ReadyAt face)
    (request : Request) : GridCutoffs prepared ready (PeriodSamples.localRequest mesh.surface request) :=
  prepared.gridCutoffs ready (PeriodSamples.localRequest mesh.surface request)

namespace GridCutoffs

/-- Take the largest retained face period depth. -/
public def period (cutoffs : GridCutoffs prepared ready target) : Nat :=
  cutoffs.maximum fun _ row => row.period

/-- The supplied shared grid meets the original period requirement of each face. -/
public theorem period_le (cutoffs : GridCutoffs prepared ready target) (grid : Quadrature)
    (enough : cutoffs.period ≤ grid.depth) (face : Fin faces) :
    (cutoffs.get face).period ≤ grid.depth :=
  (DependentVector.get_le_maximum (fun _ row => row.period) cutoffs face).trans enough

/-- The native cutoffs at this actual shared auxiliary grid, with the original signed face payments. -/
public abbrev NativeRows (cutoffs : GridCutoffs prepared ready target) (grid : Quadrature)
    (enough : cutoffs.period ≤ grid.depth) :=
  DependentVector fun face => type_of% ((cutoffs.get face).native grid (cutoffs.period_le grid enough face))

/-- Compute every native depth once at this same actual shared Euclidean period grid. -/
@[noinline] public def native (cutoffs : GridCutoffs prepared ready target) (grid : Quadrature)
    (enough : cutoffs.period ≤ grid.depth) : cutoffs.NativeRows grid enough :=
  DependentVector.ofFn fun face => (cutoffs.get face).native grid (cutoffs.period_le grid enough face)

namespace NativeRows

variable {cutoffs : GridCutoffs prepared ready target} {grid clock : Quadrature}
  {enough : cutoffs.period ≤ grid.depth}

/-- The largest native depth requirement among the same original observed faces. -/
public def minimum (needs : cutoffs.NativeRows grid enough) : Nat :=
  needs.maximum fun _ row => row.val

/-- Every independently checked local face discrepancy pays the request on the shared chosen grids.

The local Euler term is read from that same actual polygon decomposition.
This bound applies at every native depth above the retained maximum.
-/
public theorem paid (needs : cutoffs.NativeRows grid enough) (fine : needs.minimum ≤ clock.depth)
    (reading : Reading prepared ready grid clock) (face : Fin faces) :
    let region := (prepared.sources face (ready face)).1
    ((reading.observations.get face).total - (region.triangles.mesh.triangulation.eulerCharacteristic : Rational)) ^ 2 <
      target.targetSq := by
  have selected := (DependentVector.get_le_maximum (fun _ row => row.val) needs face).trans fine
  have paid := (needs.get face).property clock selected
  rw [reading.observationsOriginal, prepared.observe_original]
  exact _root_.Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodObservation.paid _ target paid.1 paid.2

/-- A face observed on the shared scheduled grids pays its original signed local residual.

The retained vertical decomposition is independently checked to have disk
Euler count. The same original sampled total then equals the atlas's
local face residual after subtraction of one.
-/
public theorem paid_faceResidual {request : Request}
    {cutoffs : GridCutoffs prepared ready (PeriodSamples.localRequest mesh.surface request)}
    {enough : cutoffs.period ≤ grid.depth} (needs : cutoffs.NativeRows grid enough)
    (fine : needs.minimum ≤ clock.depth) (reading : Reading prepared ready grid clock) (face : Fin faces)
    (disk : (prepared.sources face (ready face)).1.triangles.mesh.triangulation.eulerCharacteristic = 1) :
    Fraction.abs (reading.samples.faceResidual face) ≤ PeriodSamples.localAllowance mesh.surface request := by
  have result := needs.paid fine reading face
  dsimp only at result
  rw [PeriodSamples.localRequest_targetSq] at result
  rw [disk] at result
  have castOne : ((1 : Int) : Rational) = 1 := by decide +kernel
  rw [castOne] at result
  rw [reading.faceResidual_eq]
  apply Arithmetic.le_of_sq_le_sq_direct (PeriodSamples.localAllowance_positive mesh.surface request).le
  rw [Bounds.Abs.abs_sq_direct]
  exact result.le

end NativeRows

end GridCutoffs

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

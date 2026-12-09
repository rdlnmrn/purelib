module

public import Purelib.Approximation.Gaussian.Observation.Transcript
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Period.Samples.Budget
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Reading
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Grids
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Task.Parallel.Blocks
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period.Euler

/-! # Shared accuracy selection for the original chart mesh observations -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Nat.Order (le_max_left le_max_right)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces (PeriodSamples)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces depth : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  {mesh : Mesh original charts vertices faces}

set_option genInjectivity false in
/-- Finite accuracy cutoffs for the original seams and closed vertices of an admitted mesh.

The period depth permits every original determinant comparison, including
the chart factors. At any actual period grid that meets this depth, the
native depth pays the retained paired sides and closed links on that grid.
-/
public structure BoundaryCutoffs (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (request : Request) where
  /-- The minimal retained shared auxiliary period depth. -/
  period : Nat
  /-- Compute one native stage at this exact auxiliary grid with both original boundary guarantees. -/
  native : ∀ grid : Quadrature, period ≤ grid.depth → {minimum : Nat //
    ∀ clock : Quadrature, minimum ≤ clock.depth → ∀ reading : Reading prepared ready grid clock,
      (∀ pair ∈ mesh.surface.incidence.internalCornerPairs,
        Fraction.abs (reading.samples.seamResidual pair) ≤ PeriodSamples.localAllowance mesh.surface request) ∧
      (∀ vertex ∈ mesh.surface.interiorVertices,
        Fraction.abs (reading.samples.vertexDefect vertex) ≤ PeriodSamples.localAllowance mesh.surface request)}

set_option genInjectivity false in
/-- The actual shared grids and original observations at one paid atlas request. -/
public structure PaidReading (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (request : Request) where
  /-- The common auxiliary period grid used by all original chart readings. -/
  period : Quadrature
  /-- The common native cell and clock grid used by all original chart readings. -/
  native : Quadrature
  /-- The original chart readings selected on the same two retained grids. -/
  reading : Reading prepared ready period native
  /-- The actual atlas discrepancy meets the supplied positive squared-error request. -/
  paid : (reading.samples.total - (mesh.owner.eulerCharacteristic : Rational)) ^ 2 < request.targetSq

/-- Choose and reuse the original shared finite grids once a coarse grid has not paid the request.

The three kinds of residual receive equal absolute shares counted from the
original incidence. The face and boundary schedules use the same auxiliary
grid before their native requirements are combined. Each observation is
taken once at the selected shared grid, with the original owner retained.
-/
@[noinline] private def selectFromCutoffs (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (request : Request)
    (boundary : BoundaryCutoffs prepared ready request) : PaidReading prepared ready request := by
  let faceCutoffs := prepared.localGridCutoffs ready request
  let periodDepth := Nat.max faceCutoffs.period boundary.period
  let grid := Quadrature.build periodDepth
  have facesPeriod : faceCutoffs.period ≤ grid.depth :=
    (le_max_left _ _).trans_eq (Quadrature.build_depth periodDepth).symm
  have boundaryPeriod : boundary.period ≤ grid.depth :=
    (le_max_right _ _).trans_eq (Quadrature.build_depth periodDepth).symm
  let facesNative := faceCutoffs.native grid facesPeriod
  let boundaryNative := boundary.native grid boundaryPeriod
  let nativeDepth := Nat.max facesNative.minimum boundaryNative.val
  let clock := Quadrature.build nativeDepth
  let reading := prepared.read ready grid clock
  have facesFine : facesNative.minimum ≤ clock.depth :=
    (le_max_left _ _).trans_eq (Quadrature.build_depth nativeDepth).symm
  have boundaryFine : boundaryNative.val ≤ clock.depth :=
    (le_max_right _ _).trans_eq (Quadrature.build_depth nativeDepth).symm
  have parts := boundaryNative.property clock boundaryFine reading
  have paidFaces (face : Fin faces) :
      Fraction.abs (reading.samples.faceResidual face) ≤ PeriodSamples.localAllowance mesh.surface request :=
    facesNative.paid_faceResidual facesFine reading face
      ((mesh.triangles face).euler_eq_one (prepared.sources face (ready face)).2)
  exact ⟨grid, clock, reading, reading.samples.discrepancy_sq_lt_of_local request paidFaces parts.1 parts.2⟩

/-- Try the exact signed discrepancy from the independent Euler count on one small shared mesh.

For closed meshes, compute each face's area once and check the area-only Euler discrepancy first;
failed stages skip all boundary observations, and a passing stage reuses the cached areas directly.
-/
@[noinline] private def tryDepth (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (request : Request) (stage : Nat) :
    Option (PaidReading prepared ready request) :=
  let grid := Quadrature.build stage
  if mesh.surface.incidence.boundaryCorners.isEmpty && mesh.surface.boundaryVertices.isEmpty then
    let areaFn (face : Fin faces) : Rational :=
      let pair := prepared.sources face (ready face)
      pair.1.surface.readSquareCurvatureOfAdmissions pair.2.curvature pair.2.admission
        pair.2.constantGaussian grid grid
    let faceIndices := List.ofFn fun face : Fin faces => face
    let areaList := Purelib.Data.Task.Parallel.mapBlocks 8 areaFn faceIndices
    have areaListEq : areaList = List.ofFn areaFn :=
      (Purelib.Data.Task.Parallel.mapBlocks_eq 8 areaFn faceIndices).trans
        Purelib.Data.List.OfFn.Basic.map_ofFn
    let areaArr := areaList.toArray
    have areaSize : areaArr.size = faces := by
      change areaList.length = faces
      rw [areaListEq]
      exact Purelib.Data.List.OfFn.Basic.length_ofFn
    let period := grid.fullTurnDenominator
    let totalArea := (areaList.map fun a => a / period).sum
    if (totalArea - (mesh.owner.eulerCharacteristic : Rational)) ^ 2 < request.targetSq then
      let areaGet (face : Fin faces) : Rational :=
        areaArr[face.val]'(Nat.lt_of_lt_of_eq face.isLt areaSize.symm)
      have areasEq (face : Fin faces) :
          let pair := prepared.sources face (ready face)
          areaGet face = pair.1.surface.readSquareCurvatureOfAdmissions pair.2.curvature pair.2.admission
            pair.2.constantGaussian grid grid := by
        change areaList[face.val]'(Nat.lt_of_lt_of_eq face.isLt areaSize.symm) = areaFn face
        exact (getElem_congr areaListEq rfl _).trans
          (Purelib.Data.List.OfFn.Basic.getElem_ofFn areaFn face _)
      let reading := prepared.readWithAreas ready grid grid areaGet areasEq
      if actual : (reading.samples.total - (mesh.owner.eulerCharacteristic : Rational)) ^ 2 < request.targetSq then
        some ⟨grid, grid, reading, actual⟩
      else none
    else none
  else
    let reading := prepared.read ready grid grid
    if actual : (reading.samples.total - (mesh.owner.eulerCharacteristic : Rational)) ^ 2 < request.targetSq then
      some ⟨grid, grid, reading, actual⟩
    else none

/-- Read the paid original atlas using small exact checks or the certified finite cutoffs.

Each small grid tests the exact total of the original signed data, so
cancellation between its retained residuals can pay the request.
If the exact checks leave the request inconclusive, the original
per-occurrence cutoffs choose both grids. Only the fallback computes
the combined retained cutoff schedule.
-/
@[noinline] public def selectPaid (prepared : mesh.FacePeriodPreparation depth)
    (ready : ∀ face, prepared.ReadyAt face) (request : Request)
    (boundary : Thunk (BoundaryCutoffs prepared ready request)) : PaidReading prepared ready request :=
  match [2, 3, 4, 5].findSome? (tryDepth prepared ready request) with
  | some paid => paid
  | none => selectFromCutoffs prepared ready request boundary.get

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh.FacePeriodPreparation

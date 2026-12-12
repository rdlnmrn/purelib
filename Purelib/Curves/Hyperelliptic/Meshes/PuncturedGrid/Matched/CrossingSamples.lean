module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedAreaRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedPerimeters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedSides
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedNumerics
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedEndpointBounds
import Purelib.Integration.Path.EndpointJump
public import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedChords
public import Purelib.Curves.Hyperelliptic.Integration.RectangularMatchedJumps
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingRequests
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Integration.Rectangular.RectangularRefinementSigns
public import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedFaceLocations
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Curves.Hyperelliptic.Integration.RectangularMatchedPerimeter

open Purelib.Integration.Periods

open Purelib.Data.Gaussian

public section

/-! Samples retain both actual path areas and endpoint corrections for every
prepared match. Certified nonmatches contribute exactly zero. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingSamples

open Purelib
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingRequests
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedAreaRequest
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedPerimeters
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
open Purelib.Data.Rat
open Purelib.Data.Vector
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Integration.Readings.RectangularObservationAssembly
open Purelib.Topology.Polygon

attribute [local congr] Algebra.FiniteSum.Fin.sumFin_congr

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Roots.SquareRoot.Grid.LiftedVertices (VertexBank)
open Purelib.Roots.SquareRoot.Grid (RootEdgeBank)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh (LiftedMesh)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes (RegularMeshes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (CommonCuts Preflights
  Numerics)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest (TwoSheetRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedSides (HorizontalCrossing VerticalCrossing)
open _root_.Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched (CrossingBank)
open _root_.Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingBank (HorizontalOutcome
  VerticalOutcome)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingRequests (HorizontalPrepared VerticalPrepared)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedAreaRequest.HorizontalCrossing
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedAreaRequest.VerticalCrossing
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (DomainPrimitives)
open Purelib.Integration.Readings.RectangularObservationAssembly.ObservationMesh (ClippedAssembly)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh (MatchedHorizontalSide
  MatchedVerticalSide)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {vertices :
    VertexBank bank.grid} {edges :
    RootEdgeBank frames}
  {faces : PuncturedFaces bank} {domains :
    FaceDomainBank frames faces.regulars}
  {cuts : CommonCuts domains}
    {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    Preflights domains sheet}
    {target : Rational}
  {mesh : LiftedMesh vertices edges faces}
  {firstPosition : Fin faces.regulars.length} {firstSheet : Fin 2}

variable {request : TwoSheetRequest (fun sheet
  => RegularMeshes.build domains cuts sheet
  coarseDepth) fixed target}

open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
variable {i j : Fin genus} {firstParent secondParent : Fin 2} {tolerance : Rational} {floor
  stage : Nat}
  {first : mesh.LocatedFace firstPosition firstSheet} {nextPosition : Fin faces.regulars.length}

namespace HorizontalPrepared

/-- The two actual differential values on the first retained horizontal trace, read from its original anchor and offset
cache. -/
@[expose] def leftValues {joined : LiftedSides.HorizontalCrossing request first nextPosition false false}
    (allocated : HorizontalCrossing.AreaRequest joined (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor)
    (cache : Numerics domains stage) (vertex : Fin (allocated.trace.vertices.rest.length + 1)) :
      PrimitivePoint :=
  ⟨(allocated.trace.leftReadings (cache.atDomain firstPosition (firstSheet) i).anchors
      (cache.atDomain firstPosition (firstSheet) i).offsets).values vertex,
    (allocated.trace.leftReadings (cache.atDomain firstPosition (firstSheet) j).anchors
      (cache.atDomain firstPosition (firstSheet) j).offsets).values vertex⟩

/-- The two actual differential values on the neighboring retained horizontal trace and its arriving sheet. -/
@[expose] def rightValues {joined : LiftedSides.HorizontalCrossing request first nextPosition false false}
    (allocated : HorizontalCrossing.AreaRequest joined (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor)
    (cache : Numerics domains stage) (vertex : Fin (allocated.trace.vertices.rest.length + 1)) :
      PrimitivePoint :=
  ⟨(allocated.trace.rightReadings (cache.atDomain nextPosition (joined.crossing.next.sheet) i).anchors
      (cache.atDomain nextPosition (joined.crossing.next.sheet) i).offsets).values vertex,
    (allocated.trace.rightReadings (cache.atDomain nextPosition (joined.crossing.next.sheet) j).anchors
      (cache.atDomain nextPosition (joined.crossing.next.sheet) j).offsets).values vertex⟩

/-- The two actual centered path samples for a matched horizontal crossing, or the unit value for certified separation.
-/
@[expose] def Sample {outcome : HorizontalOutcome request first nextPosition}
    (prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome) (cache :
      Numerics domains stage) : Type :=
  match prepared with
  | .matched allocated => CenteredBilinearPath.Sample
    (leftValues allocated cache) ×
      CenteredBilinearPath.Sample
        (rightValues allocated
        cache)
  | .separated _ => Unit

/-- Acquire both retained horizontal path samples for a match, preserving the unit result for a certified separation. -/
@[expose] def Sample.build {outcome : HorizontalOutcome request first nextPosition}
    (prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome) (cache :
      Numerics domains stage) :
      Sample prepared cache :=
  match prepared with
  | .matched allocated => ⟨CenteredBilinearPath.Sample.build
    (leftValues allocated cache),
      CenteredBilinearPath.Sample.build
        (rightValues allocated
        cache)⟩
  | .separated _ => ()

/-- The actual path-area difference minus its retained endpoint correction, with zero for separation. -/
@[expose] def Sample.residual {outcome : HorizontalOutcome request first nextPosition}
    {prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome} {cache :
      Numerics domains stage}
    (sample : Sample prepared
      cache) : Basic.Canonical := by
  cases prepared with
  | matched allocated => exact (sample.1.originalArea - sample.2.originalArea) - (sample.1.endpoint - sample.2.endpoint)
  | separated _ => exact 0

/-- The paid original horizontal request bounds the squared norm of the retained centered residual. -/
theorem Sample.bound {outcome : HorizontalOutcome request first nextPosition}
    {prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome} {cache :
      Numerics domains stage}
    (sample : Sample prepared
      cache) (positive : 0 < tolerance)
    (later : HorizontalPrepared.index _ _ _ _ _ _ prepared ≤ stage) :
    Norm.Basic.normSq
      (Sample.residual sample) ≤
      tolerance := by
  cases prepared with
  | matched allocated =>
      obtain ⟨left, right⟩ := sample
      exact (allocated.accuracy.accurate later
        (cache.atDomain firstPosition firstSheet i) (cache.atDomain nextPosition _ i)
        (cache.atDomain firstPosition firstSheet j) (cache.atDomain nextPosition _ j) left right).le
  | separated obstruction =>
      simpa only [Sample.residual,
        Norm.Basic.normSq_zero, -eq_self, -iff_self] using positive.le

/-- The actual area difference of the two retained horizontal paths, with zero for separation. -/
@[expose] def Sample.areaDifference {outcome : HorizontalOutcome request first nextPosition}
    {prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome} {cache :
      Numerics domains stage}
    (sample : Sample prepared
      cache) : Basic.Canonical := by
  cases prepared with
  | matched allocated => exact sample.1.originalArea - sample.2.originalArea
  | separated _ => exact 0

/-- The difference of the two retained endpoint determinants, with zero for separation. -/
@[expose] def Sample.endpointDifference {outcome : HorizontalOutcome request first nextPosition}
    {prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome} {cache :
      Numerics domains stage}
    (sample : Sample prepared
      cache) : Basic.Canonical := by
  cases prepared with
  | matched allocated => exact sample.1.endpoint - sample.2.endpoint
  | separated _ => exact 0

/-- The retained residual is the actual area difference minus the endpoint determinant difference. -/
theorem Sample.residual_eq {outcome : HorizontalOutcome request first nextPosition}
    {prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome} {cache :
      Numerics domains stage}
    (sample : Sample prepared
      cache) :
    Sample.residual sample =
      Sample.areaDifference sample
      - Sample.endpointDifference
      sample := by
  cases prepared with
  | matched allocated => rfl
  | separated _ => exact (sub_self _).symm

/-- The sampled horizontal area difference reads the actual top and bottom perimeter contributions of the retained
clipped assemblies. -/
theorem Sample.areaDifference_eq_perimeters
    {joined : LiftedSides.HorizontalCrossing request first nextPosition false false}
    {allocated : HorizontalCrossing.AreaRequest joined (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor}
    {cache : Numerics domains stage} (sample :
      Sample (.matched allocated)
      cache)
    (leftAssembly : ClippedAssembly
      ((request.entries.get firstSheet).meshes.entries.get firstPosition)
      (fun column row point =>
        ⟨(cache.atDomain firstPosition firstSheet i).anchors.alignedValue (cache.atDomain firstPosition firstSheet
          i).offsets column row point,
          (cache.atDomain firstPosition firstSheet j).anchors.alignedValue (cache.atDomain firstPosition firstSheet
            j).offsets column row point⟩))
    (rightAssembly : ClippedAssembly
      ((request.entries.get (joined.crossing.next.sheet)).meshes.entries.get nextPosition)
      (fun column row point =>
        ⟨(cache.atDomain nextPosition (joined.crossing.next.sheet) i).anchors.alignedValue (cache.atDomain nextPosition
          (joined.crossing.next.sheet) i).offsets column row point,
          (cache.atDomain nextPosition (joined.crossing.next.sheet) j).anchors.alignedValue (cache.atDomain nextPosition
            (joined.crossing.next.sheet) j).offsets column row point⟩))
    (leftPerimeter : leftAssembly.Perimeter) (rightPerimeter : rightAssembly.Perimeter) :
    Sample.areaDifference sample =
      leftPerimeter.top - rightPerimeter.bottom := by
  let leftValue := fun column row point => (⟨(cache.atDomain firstPosition firstSheet i).anchors.alignedValue
      (cache.atDomain firstPosition firstSheet i).offsets column row point,
    (cache.atDomain firstPosition firstSheet j).anchors.alignedValue
      (cache.atDomain firstPosition firstSheet j).offsets column row point⟩ : PrimitivePoint)
  let rightValue := fun column row point => (⟨(cache.atDomain nextPosition (joined.crossing.next.sheet)
    i).anchors.alignedValue
      (cache.atDomain nextPosition (joined.crossing.next.sheet) i).offsets column row point,
    (cache.atDomain nextPosition (joined.crossing.next.sheet) j).anchors.alignedValue
      (cache.atDomain nextPosition (joined.crossing.next.sheet) j).offsets column row point⟩ : PrimitivePoint)
  have leftArea : sample.1.originalArea = leftPerimeter.top := by
    rw [sample.1.originalArea_eq]
    have readback := allocated.trace.left_area_eq_top leftValue leftAssembly leftPerimeter
      ((request.entries.get firstSheet).meshes.entries.get firstPosition).y_last.symm
    unfold CenteredBilinearPath.area at readback ⊢
    simp only [leftValues,
      allocated.trace.leftReadings_value, -eq_self, -iff_self]
    exact readback
  have rightArea : sample.2.originalArea = rightPerimeter.bottom := by
    rw [sample.2.originalArea_eq]
    have readback := allocated.trace.right_area rightValue
    have depthEq : ((request.entries.get firstSheet).meshes.entries.get firstPosition).depth =
        ((request.entries.get joined.crossing.next.sheet).meshes.entries.get nextPosition).depth := by
      rw [request.mesh_depth, request.mesh_depth]
    have depthReadback := congrArg (joined.side.rightArea rightValue) depthEq
    rw [depthReadback, joined.side.right_boundary_eq_bottom rightValue rightAssembly rightPerimeter
      (HorizontalCrossing.adjacent joined |>.trans
        ((request.entries.get joined.crossing.next.sheet).meshes.entries.get nextPosition).y_first.symm)] at readback
    unfold CenteredBilinearPath.area at readback ⊢
    simp only [rightValues,
      allocated.trace.rightReadings_value, -eq_self, -iff_self]
    exact readback
  change sample.1.originalArea - sample.2.originalArea = _
  rw [leftArea, rightArea]

/-- Canonical endpoint determinant difference; the sample retains the computed value. -/
@[expose] def endpointSpecification {outcome : HorizontalOutcome request first nextPosition}
    (prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome) (cache : Numerics domains stage) :
        Basic.Canonical := by
  cases prepared with
  | @matched joined allocated =>
      exact joined.side.leftChord (fun column row point =>
        ⟨(cache.atDomain firstPosition firstSheet i).anchors.alignedValue
            (cache.atDomain firstPosition firstSheet i).offsets column row point,
          (cache.atDomain firstPosition firstSheet j).anchors.alignedValue
            (cache.atDomain firstPosition firstSheet j).offsets column row point⟩) -
        joined.side.rightChord (fun column row point =>
        ⟨(cache.atDomain nextPosition _ i).anchors.alignedValue
            (cache.atDomain nextPosition _ i).offsets column row point,
          (cache.atDomain nextPosition _ j).anchors.alignedValue
            (cache.atDomain nextPosition _ j).offsets column row point⟩)
  | separated _ => exact 0

/-- The retained endpoint determinant difference equals the chord difference of the actual matched side. -/
theorem Sample.endpointDifference_eq_specification {outcome : HorizontalOutcome request first nextPosition}
    {prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared
      cache) :
      Sample.endpointDifference
      sample =
      endpointSpecification
      prepared cache := by
  cases prepared with
  | @matched joined allocated =>
      unfold
        Sample.endpointDifference
        HorizontalPrepared.endpointSpecification
      apply congrArg₂ (fun left right : Basic.Canonical => left - right)
      · apply allocated.trace.left_endpoint_eq_chord
        intro vertex
        simp only [leftValues,
          allocated.trace.leftReadings_value, -eq_self, -iff_self]
        rfl
      · apply allocated.trace.right_endpoint_eq_chord
        intro vertex
        simp only [rightValues,
          allocated.trace.rightReadings_value, -eq_self, -iff_self]
        rfl
  | separated obstruction => rfl

/-- The endpoint jump of the two retained path samples, with zero for separation. -/
@[expose] def Sample.endpointJump {outcome : HorizontalOutcome request first nextPosition}
    {prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared
      cache) : Basic.Canonical := by
  cases prepared with
  | matched allocated => exact sample.1.endpointJump sample.2
  | separated _ => exact 0

/-- The actual matched horizontal side jump read from the retained anchor and offset caches, with zero for separation.
-/
@[expose] def jumpSpecification {outcome : HorizontalOutcome request first nextPosition}
    (prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome) (cache : Numerics domains stage) :
        Basic.Canonical := by
  cases prepared with
  | @matched joined allocated =>
      exact joined.side.jump (fun column row point =>
        ⟨(cache.atDomain firstPosition firstSheet i).anchors.alignedValue
            (cache.atDomain firstPosition firstSheet i).offsets column row point,
          (cache.atDomain firstPosition firstSheet j).anchors.alignedValue
            (cache.atDomain firstPosition firstSheet j).offsets column row point⟩) (fun column row point =>
        ⟨(cache.atDomain nextPosition _ i).anchors.alignedValue
            (cache.atDomain nextPosition _ i).offsets column row point,
          (cache.atDomain nextPosition _ j).anchors.alignedValue
            (cache.atDomain nextPosition _ j).offsets column row point⟩)
  | separated _ => exact 0

/-- The retained sample jump reads the actual matched-side jump specification. -/
theorem Sample.endpointJump_eq_specification {outcome : HorizontalOutcome request first nextPosition}
    {prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared
      cache) :
      Sample.endpointJump
      sample =
      jumpSpecification
      prepared cache := by
  cases prepared with
  | @matched joined allocated =>
      unfold Sample.endpointJump
        HorizontalPrepared.jumpSpecification
      apply allocated.trace.endpointJump_eq
      · intro vertex
        simp only [leftValues,
          allocated.trace.leftReadings_value, -eq_self, -iff_self]
        rfl
      · intro vertex
        simp only [rightValues,
          allocated.trace.rightReadings_value, -eq_self, -iff_self]
        rfl
  | separated obstruction => rfl

/-- The retained endpoint increment error between the two actual path samples, with zero for separation. -/
@[expose] def Sample.endpointIncrementError {outcome : HorizontalOutcome request first nextPosition}
    {prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared
      cache) : Basic.Canonical := by
  cases prepared with
  | matched allocated => exact sample.1.endpointIncrementError sample.2
  | separated _ => exact 0

/-- The actual endpoint determinant difference splits into the retained jump and endpoint increment error. -/
theorem Sample.endpointDifference_eq_jump {outcome : HorizontalOutcome request first nextPosition}
    {prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared
      cache) :
    Sample.endpointDifference
      sample = Sample.endpointJump
      sample +
      Sample.endpointIncrementError
      sample := by
  cases prepared with
  | matched allocated => exact sample.1.endpoint_difference sample.2
  | separated obstruction => exact (add_zero _).symm

/-- At the paid stage, normalized horizontal readings bound the area difference minus the retained endpoint jump by four
times the tolerance. -/
theorem Sample.normalized_jump_bound {outcome : HorizontalOutcome request first nextPosition}
    {prepared : CrossingRequests.HorizontalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared
      cache.normalize) (positive : 0 < tolerance)
    (later : HorizontalPrepared.index _ _ _ _ _ _ prepared ≤ stage) :
    Norm.Basic.normSq
      (Sample.areaDifference sample
      - Sample.endpointJump sample)
      ≤ 4 * tolerance := by
  cases prepared with
  | @matched joined allocated =>
      have firstZero : (cache.normalize.atDomain nextPosition joined.crossing.next.sheet i).corners.values 0 = 0 := by
        rw [cache.normalize_atDomain]
        exact (cache.atDomain nextPosition joined.crossing.next.sheet i).normalize_origin
      have secondZero : (cache.normalize.atDomain nextPosition joined.crossing.next.sheet j).corners.values 0 = 0 := by
        rw [cache.normalize_atDomain]
        exact (cache.atDomain nextPosition joined.crossing.next.sheet j).normalize_origin
      exact (allocated.jump_accurate_of_zero later
        (cache.normalize.atDomain firstPosition firstSheet i) (cache.normalize.atDomain nextPosition
          joined.crossing.next.sheet i)
        (cache.normalize.atDomain firstPosition firstSheet j) (cache.normalize.atDomain nextPosition
          joined.crossing.next.sheet j)
        firstZero secondZero sample.1 sample.2).le
  | separated obstruction =>
      change Norm.Basic.normSq (0 - 0) ≤ 4 * tolerance
      rw [Basic.sub_zero, Norm.Basic.normSq_zero]
      exact Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) positive.le

end HorizontalPrepared

namespace VerticalPrepared

/-- The two actual differential values on the first retained vertical trace, read from its original anchor and offset
cache. -/
@[expose] def leftValues {joined : LiftedSides.VerticalCrossing request first nextPosition false false}
    (allocated : VerticalCrossing.AreaRequest joined (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor)
    (cache : Numerics domains stage) (vertex : Fin (allocated.trace.vertices.rest.length + 1)) :
      PrimitivePoint :=
  ⟨(allocated.trace.leftReadings (cache.atDomain firstPosition (firstSheet) i).anchors
      (cache.atDomain firstPosition (firstSheet) i).offsets).values vertex,
    (allocated.trace.leftReadings (cache.atDomain firstPosition (firstSheet) j).anchors
      (cache.atDomain firstPosition (firstSheet) j).offsets).values vertex⟩

/-- The two actual differential values on the neighboring retained vertical trace and its arriving sheet. -/
@[expose] def rightValues {joined : LiftedSides.VerticalCrossing request first nextPosition false false}
    (allocated : VerticalCrossing.AreaRequest joined (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor)
    (cache : Numerics domains stage) (vertex : Fin (allocated.trace.vertices.rest.length + 1)) :
      PrimitivePoint :=
  ⟨(allocated.trace.rightReadings (cache.atDomain nextPosition (joined.crossing.next.sheet) i).anchors
      (cache.atDomain nextPosition (joined.crossing.next.sheet) i).offsets).values vertex,
    (allocated.trace.rightReadings (cache.atDomain nextPosition (joined.crossing.next.sheet) j).anchors
      (cache.atDomain nextPosition (joined.crossing.next.sheet) j).offsets).values vertex⟩

/-- The two actual centered path samples for a matched vertical crossing, or the unit value for certified separation. -/
@[expose] def Sample {outcome : VerticalOutcome request first nextPosition}
    (prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome) (cache :
      Numerics domains stage) : Type :=
  match prepared with
  | .matched allocated => CenteredBilinearPath.Sample
    (leftValues allocated cache) ×
      CenteredBilinearPath.Sample
        (rightValues allocated cache)
  | .separated _ => Unit

/-- Acquire both retained vertical path samples for a match, preserving the unit result for a certified separation. -/
@[expose] def Sample.build {outcome : VerticalOutcome request first nextPosition}
    (prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome) (cache :
      Numerics domains stage) :
      Sample prepared cache :=
  match prepared with
  | .matched allocated => ⟨CenteredBilinearPath.Sample.build
    (leftValues allocated cache),
      CenteredBilinearPath.Sample.build
        (rightValues allocated
        cache)⟩
  | .separated _ => ()

/-- The actual path-area difference minus its retained endpoint correction, with zero for separation. -/
@[expose] def Sample.residual {outcome : VerticalOutcome request first nextPosition}
    {prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome} {cache :
      Numerics domains stage}
    (sample : Sample prepared cache)
      : Basic.Canonical := by
  cases prepared with
  | matched allocated => exact (sample.1.originalArea - sample.2.originalArea) - (sample.1.endpoint - sample.2.endpoint)
  | separated _ => exact 0

/-- The paid original vertical request bounds the squared norm of the retained centered residual. -/
theorem Sample.bound {outcome : VerticalOutcome request first nextPosition}
    {prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome} {cache :
      Numerics domains stage}
    (sample : Sample prepared cache)
      (positive : 0 < tolerance)
    (later : VerticalPrepared.index _ _ _ _ _ _ prepared ≤ stage) :
    Norm.Basic.normSq
      (Sample.residual sample) ≤
      tolerance := by
  cases prepared with
  | matched allocated =>
      obtain ⟨left, right⟩ := sample
      exact (allocated.accuracy.accurate later
        (cache.atDomain firstPosition firstSheet i) (cache.atDomain nextPosition _ i)
        (cache.atDomain firstPosition firstSheet j) (cache.atDomain nextPosition _ j) left right).le
  | separated obstruction =>
      simpa only [Sample.residual,
        Norm.Basic.normSq_zero, -eq_self, -iff_self] using positive.le

/-- The actual area difference of the two retained vertical paths, with zero for separation. -/
@[expose] def Sample.areaDifference {outcome : VerticalOutcome request first nextPosition}
    {prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome} {cache :
      Numerics domains stage}
    (sample : Sample prepared cache)
      : Basic.Canonical := by
  cases prepared with
  | matched allocated => exact sample.1.originalArea - sample.2.originalArea
  | separated _ => exact 0

/-- The difference of the two retained endpoint determinants, with zero for separation. -/
@[expose] def Sample.endpointDifference {outcome : VerticalOutcome request first nextPosition}
    {prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome} {cache :
      Numerics domains stage}
    (sample : Sample prepared cache)
      : Basic.Canonical := by
  cases prepared with
  | matched allocated => exact sample.1.endpoint - sample.2.endpoint
  | separated _ => exact 0

/-- The retained residual is the actual area difference minus the endpoint determinant difference. -/
theorem Sample.residual_eq {outcome : VerticalOutcome request first nextPosition}
    {prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor outcome} {cache :
      Numerics domains stage}
    (sample : Sample prepared cache)
      :
    Sample.residual sample =
      Sample.areaDifference sample -
      Sample.endpointDifference
      sample := by
  cases prepared with
  | matched allocated => rfl
  | separated _ => exact (sub_self _).symm

/-- The sampled vertical area difference reads the actual right and left perimeter contributions of the retained clipped
assemblies. -/
theorem Sample.areaDifference_eq_perimeters
    {joined : LiftedSides.VerticalCrossing request first nextPosition false false}
    {allocated : VerticalCrossing.AreaRequest joined (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) firstParent secondParent tolerance floor}
    {cache : Numerics domains stage} (sample :
      Sample (.matched allocated)
      cache)
    (leftAssembly : ClippedAssembly
      ((request.entries.get firstSheet).meshes.entries.get firstPosition)
      (fun column row point =>
        ⟨(cache.atDomain firstPosition firstSheet i).anchors.alignedValue (cache.atDomain firstPosition firstSheet
          i).offsets column row point,
          (cache.atDomain firstPosition firstSheet j).anchors.alignedValue (cache.atDomain firstPosition firstSheet
            j).offsets column row point⟩))
    (rightAssembly : ClippedAssembly
      ((request.entries.get (joined.crossing.next.sheet)).meshes.entries.get nextPosition)
      (fun column row point =>
        ⟨(cache.atDomain nextPosition (joined.crossing.next.sheet) i).anchors.alignedValue (cache.atDomain nextPosition
          (joined.crossing.next.sheet) i).offsets column row point,
          (cache.atDomain nextPosition (joined.crossing.next.sheet) j).anchors.alignedValue (cache.atDomain nextPosition
            (joined.crossing.next.sheet) j).offsets column row point⟩))
    (leftPerimeter : leftAssembly.Perimeter) (rightPerimeter : rightAssembly.Perimeter) :
    Sample.areaDifference sample =
      leftPerimeter.right - rightPerimeter.left := by
  let leftValue := fun column row point => (⟨(cache.atDomain firstPosition firstSheet i).anchors.alignedValue
      (cache.atDomain firstPosition firstSheet i).offsets column row point,
    (cache.atDomain firstPosition firstSheet j).anchors.alignedValue
      (cache.atDomain firstPosition firstSheet j).offsets column row point⟩ : PrimitivePoint)
  let rightValue := fun column row point => (⟨(cache.atDomain nextPosition (joined.crossing.next.sheet)
    i).anchors.alignedValue
      (cache.atDomain nextPosition (joined.crossing.next.sheet) i).offsets column row point,
    (cache.atDomain nextPosition (joined.crossing.next.sheet) j).anchors.alignedValue
      (cache.atDomain nextPosition (joined.crossing.next.sheet) j).offsets column row point⟩ : PrimitivePoint)
  have leftArea : sample.1.originalArea = leftPerimeter.right := by
    rw [sample.1.originalArea_eq]
    have readback := allocated.trace.left_area_eq_right leftValue leftAssembly leftPerimeter
      ((request.entries.get firstSheet).meshes.entries.get firstPosition).x_last.symm
    unfold CenteredBilinearPath.area at readback ⊢
    simp only [leftValues,
      allocated.trace.leftReadings_value, -eq_self, -iff_self]
    exact readback
  have rightArea : sample.2.originalArea = rightPerimeter.left := by
    rw [sample.2.originalArea_eq]
    have readback := allocated.trace.right_area rightValue
    have depthEq : ((request.entries.get firstSheet).meshes.entries.get firstPosition).depth =
        ((request.entries.get joined.crossing.next.sheet).meshes.entries.get nextPosition).depth := by
      rw [request.mesh_depth, request.mesh_depth]
    have depthReadback := congrArg (joined.side.rightArea rightValue) depthEq
    rw [depthReadback, joined.side.right_boundary_eq_left rightValue rightAssembly rightPerimeter
      (VerticalCrossing.adjacent joined |>.trans
        ((request.entries.get joined.crossing.next.sheet).meshes.entries.get nextPosition).x_first.symm)] at readback
    unfold CenteredBilinearPath.area at readback ⊢
    simp only [rightValues,
      allocated.trace.rightReadings_value, -eq_self, -iff_self]
    exact readback
  change sample.1.originalArea - sample.2.originalArea = _
  rw [leftArea, rightArea]

/-- Canonical endpoint determinant difference; the sample retains the computed value. -/
@[expose] def endpointSpecification {outcome : VerticalOutcome request first nextPosition}
    (prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome) (cache : Numerics domains stage) :
        Basic.Canonical := by
  cases prepared with
  | @matched joined allocated =>
      exact joined.side.leftChord (fun column row point =>
        ⟨(cache.atDomain firstPosition firstSheet i).anchors.alignedValue
            (cache.atDomain firstPosition firstSheet i).offsets column row point,
          (cache.atDomain firstPosition firstSheet j).anchors.alignedValue
            (cache.atDomain firstPosition firstSheet j).offsets column row point⟩) -
        joined.side.rightChord (fun column row point =>
        ⟨(cache.atDomain nextPosition _ i).anchors.alignedValue
            (cache.atDomain nextPosition _ i).offsets column row point,
          (cache.atDomain nextPosition _ j).anchors.alignedValue
            (cache.atDomain nextPosition _ j).offsets column row point⟩)
  | separated _ => exact 0

/-- The retained endpoint determinant difference equals the chord difference of the actual matched side. -/
theorem Sample.endpointDifference_eq_specification {outcome : VerticalOutcome request first nextPosition}
    {prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared cache)
      :
      Sample.endpointDifference
      sample =
      endpointSpecification
      prepared cache := by
  cases prepared with
  | @matched joined allocated =>
      unfold
        Sample.endpointDifference
        VerticalPrepared.endpointSpecification
      apply congrArg₂ (fun left right : Basic.Canonical => left - right)
      · apply allocated.trace.left_endpoint_eq_chord
        intro vertex
        simp only [leftValues,
          allocated.trace.leftReadings_value, -eq_self, -iff_self]
        rfl
      · apply allocated.trace.right_endpoint_eq_chord
        intro vertex
        simp only [rightValues,
          allocated.trace.rightReadings_value, -eq_self, -iff_self]
        rfl
  | separated obstruction => rfl

/-- The endpoint jump of the two retained path samples, with zero for separation. -/
@[expose] def Sample.endpointJump {outcome : VerticalOutcome request first nextPosition}
    {prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared cache)
      : Basic.Canonical := by
  cases prepared with
  | matched allocated => exact sample.1.endpointJump sample.2
  | separated _ => exact 0

/-- The actual matched vertical side jump read from the retained anchor and offset caches, with zero for separation. -/
@[expose] def jumpSpecification {outcome : VerticalOutcome request first nextPosition}
    (prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome) (cache : Numerics domains stage) :
        Basic.Canonical := by
  cases prepared with
  | @matched joined allocated =>
      exact joined.side.jump (fun column row point =>
        ⟨(cache.atDomain firstPosition firstSheet i).anchors.alignedValue
            (cache.atDomain firstPosition firstSheet i).offsets column row point,
          (cache.atDomain firstPosition firstSheet j).anchors.alignedValue
            (cache.atDomain firstPosition firstSheet j).offsets column row point⟩) (fun column row point =>
        ⟨(cache.atDomain nextPosition _ i).anchors.alignedValue
            (cache.atDomain nextPosition _ i).offsets column row point,
          (cache.atDomain nextPosition _ j).anchors.alignedValue
            (cache.atDomain nextPosition _ j).offsets column row point⟩)
  | separated _ => exact 0

/-- The retained sample jump reads the actual matched-side jump specification. -/
theorem Sample.endpointJump_eq_specification {outcome : VerticalOutcome request first nextPosition}
    {prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared cache)
      : Sample.endpointJump
      sample =
      jumpSpecification
      prepared cache := by
  cases prepared with
  | @matched joined allocated =>
      unfold Sample.endpointJump
        VerticalPrepared.jumpSpecification
      apply allocated.trace.endpointJump_eq
      · intro vertex
        simp only [leftValues,
          allocated.trace.leftReadings_value, -eq_self, -iff_self]
        rfl
      · intro vertex
        simp only [rightValues,
          allocated.trace.rightReadings_value, -eq_self, -iff_self]
        rfl
  | separated obstruction => rfl

/-- The retained endpoint increment error between the two actual path samples, with zero for separation. -/
@[expose] def Sample.endpointIncrementError {outcome : VerticalOutcome request first nextPosition}
    {prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared cache)
      : Basic.Canonical := by
  cases prepared with
  | matched allocated => exact sample.1.endpointIncrementError sample.2
  | separated _ => exact 0

/-- The actual endpoint determinant difference splits into the retained jump and endpoint increment error. -/
theorem Sample.endpointDifference_eq_jump {outcome : VerticalOutcome request first nextPosition}
    {prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared cache)
      :
    Sample.endpointDifference sample
      = Sample.endpointJump sample +
      Sample.endpointIncrementError
      sample := by
  cases prepared with
  | matched allocated => exact sample.1.endpoint_difference sample.2
  | separated obstruction => exact (add_zero _).symm

/-- At the paid stage, normalized vertical readings bound the area difference minus the retained endpoint jump by four
times the tolerance. -/
theorem Sample.normalized_jump_bound {outcome : VerticalOutcome request first nextPosition}
    {prepared : CrossingRequests.VerticalPrepared (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j)
      firstParent secondParent tolerance floor outcome} {cache : Numerics domains stage}
    (sample : Sample prepared
      cache.normalize) (positive : 0 < tolerance)
    (later : VerticalPrepared.index _ _ _ _ _ _ prepared ≤ stage) :
    Norm.Basic.normSq
      (Sample.areaDifference sample -
      Sample.endpointJump sample) ≤ 4
      * tolerance := by
  cases prepared with
  | @matched joined allocated =>
      have firstZero : (cache.normalize.atDomain nextPosition joined.crossing.next.sheet i).corners.values 0 = 0 := by
        rw [cache.normalize_atDomain]
        exact (cache.atDomain nextPosition joined.crossing.next.sheet i).normalize_origin
      have secondZero : (cache.normalize.atDomain nextPosition joined.crossing.next.sheet j).corners.values 0 = 0 := by
        rw [cache.normalize_atDomain]
        exact (cache.atDomain nextPosition joined.crossing.next.sheet j).normalize_origin
      exact (allocated.jump_accurate_of_zero later
        (cache.normalize.atDomain firstPosition firstSheet i) (cache.normalize.atDomain nextPosition
          joined.crossing.next.sheet i)
        (cache.normalize.atDomain firstPosition firstSheet j) (cache.normalize.atDomain nextPosition
          joined.crossing.next.sheet j)
        firstZero secondZero sample.1 sample.2).le
  | separated obstruction =>
      change Norm.Basic.normSq (0 - 0) ≤ 4 * tolerance
      rw [Basic.sub_zero, Norm.Basic.normSq_zero]
      exact Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) positive.le

end VerticalPrepared

namespace CrossingRequests
variable {retained : CrossingBank request mesh}
  (allocated : CrossingRequests
    (PeriodMatrix.standardDifferential i)
    (PeriodMatrix.standardDifferential j)
    firstParent secondParent tolerance floor retained)
  (cache : Numerics domains stage)

/-- The complete retained horizontal and vertical crossing sample banks.

Every matched pair carries both actual path samples; every certified separation keeps its original zero contribution. -/
structure Samples where
  /-- The actual horizontal samples indexed by original face, sheet and neighboring face. -/ horizontal :
    DependentVector (fun a : Fin faces.regulars.length =>
    DependentVector (fun b : Fin 2 => DependentVector (fun c : Fin faces.regulars.length =>
      HorizontalPrepared.Sample
        (((allocated.horizontal.get a).get b).get c) cache)))
  /-- The actual vertical samples indexed by original face, sheet and neighboring face. -/ vertical :
    DependentVector (fun a : Fin faces.regulars.length =>
    DependentVector (fun b : Fin 2 => DependentVector (fun c : Fin faces.regulars.length =>
      VerticalPrepared.Sample
        (((allocated.vertical.get a).get b).get c) cache)))

constructive_injectivity Samples

/-- Acquire the two complete crossing sample banks on the supplied original numerical cache. -/
@[expose] def Samples.build : Samples
  allocated cache :=
  ⟨DependentVector.ofFn (fun a => DependentVector.ofFn (fun b => DependentVector.ofFn (fun c =>
      HorizontalPrepared.Sample.build
        (((allocated.horizontal.get a).get b).get c) cache))),
    DependentVector.ofFn (fun a => DependentVector.ofFn (fun b => DependentVector.ofFn (fun c =>
      VerticalPrepared.Sample.build
        (((allocated.vertical.get a).get b).get c) cache)))⟩

/-- Every retained horizontal sample satisfies the original tolerance once the common crossing request is paid. -/
theorem Samples.horizontal_bound (samples :
  Samples allocated cache) (positive
  : 0 < tolerance)
    (later : allocated.index ≤ stage) (a : Fin faces.regulars.length) (b : Fin 2) (c : Fin faces.regulars.length) :
    Norm.Basic.normSq
      (HorizontalPrepared.Sample.residual
      (prepared := (((allocated.horizontal.get a).get b).get c)) (cache := cache)
      (((samples.horizontal.get a).get b).get c)) ≤ tolerance :=
  HorizontalPrepared.Sample.bound _ positive
    ((allocated.horizontal_le a b c).trans later)

/-- Every retained vertical sample satisfies the original tolerance once the common crossing request is paid. -/
theorem Samples.vertical_bound (samples :
  Samples allocated cache) (positive
  : 0 < tolerance)
    (later : allocated.index ≤ stage) (a : Fin faces.regulars.length) (b : Fin 2) (c : Fin faces.regulars.length) :
    Norm.Basic.normSq
      (VerticalPrepared.Sample.residual
      (prepared := (((allocated.vertical.get a).get b).get c)) (cache := cache)
      (((samples.vertical.get a).get b).get c)) ≤ tolerance :=
  VerticalPrepared.Sample.bound _ positive
    ((allocated.vertical_le a b c).trans later)

end CrossingRequests

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingSamples

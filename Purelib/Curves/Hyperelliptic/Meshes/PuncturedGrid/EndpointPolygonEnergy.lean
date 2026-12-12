module
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Path.JoinedCenteredArea
import Purelib.Integration.Path.JoinedTrace
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Curves.Hyperelliptic.Readings.RectangularPairedEndpointReadings
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonAreaRequest
import Purelib.Integration.Path.CenteredAreaDifference
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Integration.Path.PairedEndpointPolygon
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian

public section

/-! One coefficient-independent tail controls every energy combination on
the retained endpoint polygon, including its distinct left and right owners. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonEnergy

open Purelib
open Purelib.Algebra
open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonAreaRequest
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonAreaRequest.EndpointPolygonPreparation
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face
open Purelib.Data.Vector
open Purelib.Integration.Path
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.FaceModels (Entry)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods (PeriodDomain)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (DomainPrimitives)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonAreaRequest.EndpointPolygonPreparation
  (AreaRequest)
open Purelib.Integration.Path.JoinedCenteredArea (endpointPolygon)

open Purelib.Integration.Readings.RectangularSeamBounds (boundarySlope)

attribute [local congr] FiniteSum.Fin.sumFin_congr

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open _root_.Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels (ParentCache)
open Purelib.Approximation.InverseRootPolynomial (Coordinate)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {firstFace lastFace :
    RegularFace bank}
  {firstModels : FaceModels frames
    firstFace} {lastModels : FaceModels
    frames lastFace}
  {start : Gaussian} {owner : Owner
    (curve.polynomial.eval start)}
  {leftEntry : Entry firstModels start owner}
    {rightEntry : Entry lastModels start owner}
  {leftDomain : PeriodDomain firstModels leftEntry.sheet}
    {rightDomain : PeriodDomain lastModels rightEntry.sheet}
  {firstDifferential secondDifferential : Differential genus} {firstSheet
    secondSheet : Fin 2}

open Purelib.Integration.Periods.CenteredBilinearPath (Sample)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open Purelib.Integration.Readings.RectangularSeamBounds (boundarySlope)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)

open Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation (OwnedVertex)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPairedEndpointReadings (PairedEndpointReadingsGeometry)

variable {count : Nat}
  {first : Fin (count + 1) → JoinedTrace.VertexTrace
    (OwnedVertex leftDomain.geometry)}
  {last : Fin (count + 1) → JoinedTrace.VertexTrace
    (OwnedVertex rightDomain.geometry)}
  {geometry : PairedEndpointReadingsGeometry first last}

namespace EndpointPolygonPreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open _root_.Purelib.Data.Gaussian.Basic (conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq_conj)

variable {preparation : EndpointPolygonPreparation
  (leftEntry := leftEntry) (rightEntry := rightEntry) geometry}
  {target : Coordinate} {floor : Nat}

/-- The original matrix of endpoint-polygon area requests for every standard basis pair. -/
@[expose] def EnergyPairs (preparation : EndpointPolygonPreparation (leftEntry := leftEntry)
  (rightEntry := rightEntry) geometry)
    (target : Coordinate) (floor : Nat) :=
  DependentVector (fun i : Fin genus => DependentVector (fun j : Fin genus =>
    AreaRequest preparation (PeriodMatrix.standardDifferential i)
      (PeriodMatrix.standardDifferential j) 0 0 target floor))

/-- The supplied common stage pays every retained original endpoint-polygon pair request. -/
@[expose] def EnergyPairs.IndexBound (entries :
  EnergyPairs preparation
  target floor) (index : Nat) : Prop :=
  ∀ i j, ((entries.get i).get j).index ≤ index

/-- One coefficient-independent common tail for all original endpoint-polygon energy pairs.

The dependent request matrix retains the distinct original left and right endpoint owners and the supplied minimum
stage. -/
structure EnergyRequest (preparation : EndpointPolygonPreparation (leftEntry := leftEntry)
  (rightEntry := rightEntry) geometry)
    (target : Coordinate) (floor : Nat) where
  /-- The retained original matrix of endpoint-polygon basis-pair requests. -/ entries :
    EnergyPairs preparation
    target floor
  /-- The cached common stage paying every original basis pair. -/ index : Nat
  /-- The common stage retains the supplied original minimum floor. -/ floor_le : floor ≤ index
  /-- Every actual retained pair request is ready at the common stage. -/ index_ge : entries.IndexBound index

constructive_injectivity EnergyRequest

namespace EnergyRequest

/-- Prepare all original endpoint-polygon basis pairs and cache their maximum stage above the supplied floor. -/
@[expose] def build (preparation : EndpointPolygonPreparation (leftEntry := leftEntry)
  (rightEntry := rightEntry) geometry)
    (target : Coordinate) (positive : 0 < target) (floor : Nat) :
      EnergyRequest
      preparation target floor := by
  let entries : EnergyPairs
    preparation target floor := DependentVector.ofFn fun i => DependentVector.ofFn fun j =>
    AreaRequest.build preparation (PeriodMatrix.standardDifferential i) (PeriodMatrix.standardDifferential j) 0 0 target
      positive floor
  let maximum := entries.maximum (fun _ row => row.maximum fun _ request => request.index)
  refine ⟨entries, max floor maximum, Data.Nat.Order.le_max_left _ _, ?_⟩
  intro i j
  exact ((entries.get i).get_le_maximum (fun _ request => request.index) j).trans
    ((entries.get_le_maximum (fun _ row => row.maximum fun _ request => request.index) i).trans
      (Data.Nat.Order.le_max_right _ _))

/-- Every original coefficient combination of the retained matched endpoint readings satisfies the homogeneous energy
discrepancy bound. -/
theorem accurate (request :
  EnergyRequest preparation
  target floor) {stage : Nat} (later : request.index ≤ stage)
    (leftData : (i : Fin genus) → DomainPrimitives leftDomain (PeriodMatrix.standardDifferential i) stage)
    (rightData : (i : Fin genus) → DomainPrimitives rightDomain (PeriodMatrix.standardDifferential i)
      stage)
    (coefficients : Fin genus → Gaussian)
    (leftPairs : (i j : Fin genus) → Sample (fun vertex =>
      ⟨conj ((geometry.leftReadings (leftData i).anchors (leftData i).offsets).values vertex),
        (geometry.leftReadings (leftData j).anchors (leftData j).offsets).values vertex⟩))
    (rightPairs : (i j : Fin genus) → Sample (fun vertex =>
      ⟨conj ((geometry.rightReadings (rightData i).anchors (rightData i).offsets).values vertex),
        (geometry.rightReadings (rightData j).anchors (rightData j).offsets).values vertex⟩))
    (left : Sample (fun vertex =>
      ⟨sumFin (fun i => Basic.conj (coefficients i) * Basic.conj
        ((geometry.leftReadings (leftData i).anchors (leftData i).offsets).values vertex)),
        FiniteSum.Fin.sumFin (fun i => coefficients i * (geometry.leftReadings (leftData i).anchors (leftData
          i).offsets).values vertex)⟩))
    (right : Sample (fun vertex =>
      ⟨sumFin (fun i => Basic.conj (coefficients i) * Basic.conj
        ((geometry.rightReadings (rightData i).anchors (rightData i).offsets).values vertex)),
        FiniteSum.Fin.sumFin (fun i => coefficients i * (geometry.rightReadings (rightData i).anchors (rightData
          i).offsets).values vertex)⟩)) :
    Norm.Basic.normSq (left.centeredArea - right.centeredArea) ≤
      (genus : Coordinate)^2 * (FiniteSum.Fin.sumFin (fun i =>
        Norm.Basic.normSq (coefficients i)))^2 * target := by
  have pairs (i j : Fin genus) : Norm.Basic.normSq ((leftPairs i j).centeredArea - (rightPairs i
    j).centeredArea) ≤ target := by
    have bound := ((request.entries.get i).get j).conjugate_accurate ((request.index_ge i j).trans later)
      (leftData i) (rightData i) (leftData j) (rightData j) (leftPairs i j) (rightPairs i j)
    exact bound.le
  have bound := CenteredAreaDifference.Sample.centeredArea_difference_bound (fun i => Basic.conj
    (coefficients i)) coefficients
    (fun i vertex => Basic.conj ((geometry.leftReadings (leftData i).anchors (leftData
      i).offsets).values vertex))
    (fun i vertex => Basic.conj ((geometry.rightReadings (rightData i).anchors (rightData
      i).offsets).values vertex))
    (fun i vertex => (geometry.leftReadings (leftData i).anchors (leftData i).offsets).values vertex)
    (fun i vertex => (geometry.rightReadings (rightData i).anchors (rightData i).offsets).values vertex)
    left right leftPairs rightPairs pairs
  have norms : FiniteSum.Fin.sumFin (fun i => Norm.Basic.normSq
    (Basic.conj (coefficients i))) = FiniteSum.Fin.sumFin (fun i =>
    Norm.Basic.normSq (coefficients i)) :=
    FiniteSum.Fin.sumFin_congr fun i => Norm.Basic.normSq_conj (coefficients i)
  rw [norms] at bound
  exact bound.trans_eq (by ring1)

/-- Read the primitive at the original owned endpoint's retained cell and coordinate. -/
@[expose] def ownerValue {stage : Nat} {differential : Differential genus}
    (data : DomainPrimitives leftDomain differential stage) (owner :
      OwnedVertex leftDomain.geometry) : Gaussian :=
  data.anchors.alignedValue data.offsets owner.column owner.row owner.point

/-- The two actual original endpoint polygons satisfy the homogeneous energy discrepancy estimate on the common
requested tail.

Distinct vertex owners and independently retained pair samples are preserved throughout the comparison. -/
theorem original_accurate (request :
  EnergyRequest preparation
  target floor) {stage : Nat} (later : request.index ≤ stage)
    (leftData : (i : Fin genus) → DomainPrimitives leftDomain (PeriodMatrix.standardDifferential i) stage)
    (rightData : (i : Fin genus) → DomainPrimitives rightDomain (PeriodMatrix.standardDifferential i)
      stage)
    (coefficients : Fin genus → Gaussian)
    (leftPairs : (i j : Fin genus) → Sample (fun vertex =>
      ⟨conj ((geometry.leftReadings (leftData i).anchors (leftData i).offsets).values vertex),
        (geometry.leftReadings (leftData j).anchors (leftData j).offsets).values vertex⟩))
    (rightPairs : (i j : Fin genus) → Sample (fun vertex =>
      ⟨conj ((geometry.rightReadings (rightData i).anchors (rightData i).offsets).values vertex),
        (geometry.rightReadings (rightData j).anchors (rightData j).offsets).values vertex⟩))
    (leftPolygons : (i j : Fin genus) → Sample (fun vertex => AreaRequest.energyValues (leftData i)
      (leftData j)
      ((JoinedCenteredArea.endpointPolygon first).indexed vertex)))
    (rightPolygons : (i j : Fin genus) → Sample (fun vertex => AreaRequest.energyValues (rightData
      i) (rightData j)
      ((JoinedCenteredArea.endpointPolygon last).indexed vertex)))
    (left : Sample (fun vertex =>
      ⟨sumFin (fun i => Basic.conj (coefficients i) * Basic.conj
        (ownerValue
        (leftData i) ((JoinedCenteredArea.endpointPolygon first).indexed vertex))),
        FiniteSum.Fin.sumFin (fun i => coefficients i *
          ownerValue
          (leftData i) ((JoinedCenteredArea.endpointPolygon first).indexed vertex))⟩))
    (right : Sample (fun vertex =>
      ⟨sumFin (fun i => Basic.conj (coefficients i) * Basic.conj
        (ownerValue
        (rightData i) ((JoinedCenteredArea.endpointPolygon last).indexed vertex))),
        FiniteSum.Fin.sumFin (fun i => coefficients i *
          ownerValue
          (rightData i) ((JoinedCenteredArea.endpointPolygon last).indexed vertex))⟩)) :
    Norm.Basic.normSq (left.centeredArea - right.centeredArea) ≤
      (genus : Coordinate)^2 * (FiniteSum.Fin.sumFin (fun i =>
        Norm.Basic.normSq (coefficients i)))^2 * target := by
  have pairs (i j : Fin genus) : Norm.Basic.normSq ((leftPolygons i j).centeredArea -
    (rightPolygons i j).centeredArea) ≤ target :=
    (((request.entries.get i).get j).original_polygons_accurate ((request.index_ge i j).trans later)
      (leftData i) (rightData i) (leftData j) (rightData j) (leftPairs i j) (rightPairs i j)
      (leftPolygons i j) (rightPolygons i j)).le
  have bound := CenteredAreaDifference.Sample.centeredArea_difference_bound (fun i => Basic.conj
    (coefficients i)) coefficients
    (fun i vertex => Basic.conj
      (ownerValue
      (leftData i) ((JoinedCenteredArea.endpointPolygon first).indexed vertex)))
    (fun i vertex => Basic.conj
      (ownerValue
      (rightData i) ((JoinedCenteredArea.endpointPolygon last).indexed vertex)))
    (fun i vertex =>
      ownerValue
      (leftData i) ((JoinedCenteredArea.endpointPolygon first).indexed vertex))
    (fun i vertex =>
      ownerValue
      (rightData i) ((JoinedCenteredArea.endpointPolygon last).indexed vertex))
    left right leftPolygons rightPolygons pairs
  have norms : FiniteSum.Fin.sumFin (fun i => Norm.Basic.normSq
    (Basic.conj (coefficients i))) = FiniteSum.Fin.sumFin (fun i =>
    Norm.Basic.normSq (coefficients i)) :=
    FiniteSum.Fin.sumFin_congr fun i => Norm.Basic.normSq_conj (coefficients i)
  rw [norms] at bound
  exact bound.trans_eq (by ring1)

end EnergyRequest
end EndpointPolygonPreparation
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.EndpointPolygonEnergy

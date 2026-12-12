module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSideAreaRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalSidePreparation
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalConjugateRequest
import Purelib.Integration.Path.CenteredAreaDifference
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Nat.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

open Purelib.Integration.Periods
open Purelib.Integration.Readings

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Geometry.Rectangle.Partition

open Purelib.Algebra

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib

open Purelib.Geometry

open Purelib.Curves.Hyperelliptic

open Purelib.Roots

public section

/-! One coefficient-independent contact request controls every basis pair
on an actual matched side, and hence every homogeneous energy combination. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalConjugateEnergy

attribute [local congr] FiniteSum.Fin.sumFin_congr

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : Branches.BranchCellBank curve branches higher}
  {frames : SquareRoot.Grid.RootFrames bank.grid} {firstFace lastFace :
      Meshes.PuncturedGridFaces.RegularFace
    bank}
  {firstModels : Face.InverseModels.BranchCellBank.FaceModels frames firstFace}
    {lastModels : Face.InverseModels.BranchCellBank.FaceModels frames lastFace}
  {start : Gaussian.Basic.Canonical} {owner : SquareRootContinuationChain.Owner (curve.polynomial.eval start)}
  {leftEntry : Face.Entries.FaceModels.Entry firstModels start owner} {rightEntry :
    Face.Entries.FaceModels.Entry lastModels start owner}
  {leftDomain : Face.Periods.PeriodDomain firstModels leftEntry.sheet} {rightDomain :
    Face.Periods.PeriodDomain lastModels rightEntry.sheet}
  {firstDifferential secondDifferential : Differentials.Basic.Differential genus} {firstSheet secondSheet
    : Fin 2}

variable {leftBox rightBox : Rational.Box}
  {leftMesh : RectangularObservationMesh.ObservationMesh leftDomain.cuts leftBox}
  {rightMesh : RectangularObservationMesh.ObservationMesh rightDomain.cuts rightBox}
  {leftColumn : Fin leftMesh.partition.x.intervals.length} {rightColumn : Fin rightMesh.partition.x.intervals.length}
  {horizontal : Fraction.Rational} {depth : Nat}
  {side : RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide leftMesh rightMesh leftColumn
    rightColumn horizontal}
  {trace : side.Trace depth}

namespace MatchedVerticalSidePreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open _root_.Purelib.Data.Gaussian.Basic (conj)

variable {preparation :
  VerticalSidePreparation.MatchedVerticalSidePreparation trace}
  {target : InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The actual conjugate area requests for every standard-differential pair on the retained vertical side. -/
@[expose] def EnergyPairs (preparation :
  VerticalSidePreparation.MatchedVerticalSidePreparation trace)
    (target : InverseRootPolynomial.Coordinate) (floor : Nat) :=
  Vector.DependentVector (fun i : Fin genus => Vector.DependentVector (fun j : Fin genus =>
    VerticalSideAreaRequest.MatchedVerticalSidePreparation.AreaRequest
      preparation (Periods.PeriodMatrix.standardDifferential i) (Periods.PeriodMatrix.standardDifferential j) 0 0 target
      floor))

/-- Every original basis-pair request index is bounded by the supplied stage. -/
@[expose] def EnergyPairs.IndexBound (entries :
  EnergyPairs
  preparation target floor) (index : Nat) : Prop :=
  ∀ i j, ((entries.get i).get j).index ≤ index

/-- A coefficient-independent common request for all basis pairs on the original matched vertical side.

The retained maximum stage also meets the requested floor. -/
structure EnergyRequest (preparation :
  VerticalSidePreparation.MatchedVerticalSidePreparation trace)
    (target : InverseRootPolynomial.Coordinate) (floor : Nat) where
  /-- The actual retained original basis-pair requests. -/ entries :
    EnergyPairs
    preparation target floor
  /-- The common sufficient reading stage. -/ index : Nat
  /-- The common stage meets the original requested floor. -/ floor_le : floor ≤ index
  /-- The common stage meets every retained original basis-pair request. -/ index_ge : entries.IndexBound index

constructive_injectivity EnergyRequest

namespace EnergyRequest

/-- Prepare every original basis pair and cache the maximum of their stages and the requested floor. -/
@[expose] def build (preparation :
  VerticalSidePreparation.MatchedVerticalSidePreparation trace)
    (target : InverseRootPolynomial.Coordinate) (positive : 0 < target) (floor : Nat) :
      EnergyRequest
      preparation target floor := by
  let entries :
    EnergyPairs
    preparation target floor := Vector.DependentVector.ofFn fun i => Vector.DependentVector.ofFn fun j =>
    VerticalSideAreaRequest.MatchedVerticalSidePreparation.AreaRequest.build
      preparation (Periods.PeriodMatrix.standardDifferential i) (Periods.PeriodMatrix.standardDifferential j) 0 0 target
      positive floor
  let maximum := entries.maximum (fun _ row => row.maximum fun _ request => request.index)
  refine ⟨entries, max floor maximum, Nat.Order.le_max_left _ _, ?_⟩
  intro i j
  exact ((entries.get i).get_le_maximum (fun _ request => request.index) j).trans
    ((entries.get_le_maximum (fun _ row => row.maximum fun _ request => request.index) i).trans
      (Nat.Order.le_max_right _ _))

/-- The actual homogeneous centered-energy difference is bounded by genus squared times the squared coefficient norm and
retained target. -/
theorem accurate (request :
  EnergyRequest
  preparation target floor) {stage : Nat} (later : request.index ≤ stage)
    (leftData : (i : Fin genus) → Face.PrimitiveData.DomainPrimitives leftDomain
      (Periods.PeriodMatrix.standardDifferential i) stage)
    (rightData : (i : Fin genus) → Face.PrimitiveData.DomainPrimitives rightDomain
      (Periods.PeriodMatrix.standardDifferential i) stage)
    (coefficients : Fin genus → Gaussian.Basic.Canonical)
    (leftPairs : (i j : Fin genus) → CenteredBilinearPath.Sample (fun vertex =>
      ⟨conj ((trace.leftReadings (leftData i).anchors (leftData i).offsets).values vertex),
        (trace.leftReadings (leftData j).anchors (leftData j).offsets).values vertex⟩))
    (rightPairs : (i j : Fin genus) → CenteredBilinearPath.Sample (fun vertex =>
      ⟨conj ((trace.rightReadings (rightData i).anchors (rightData i).offsets).values vertex),
        (trace.rightReadings (rightData j).anchors (rightData j).offsets).values vertex⟩))
    (left : CenteredBilinearPath.Sample (fun vertex =>
      ⟨sumFin (fun i => Gaussian.Basic.conj (coefficients i) * Gaussian.Basic.conj
        ((trace.leftReadings (leftData i).anchors (leftData i).offsets).values vertex)),
        FiniteSum.Fin.sumFin (fun i => coefficients i * (trace.leftReadings (leftData i).anchors (leftData
          i).offsets).values vertex)⟩))
    (right : CenteredBilinearPath.Sample (fun vertex =>
      ⟨sumFin (fun i => Gaussian.Basic.conj (coefficients i) * Gaussian.Basic.conj
        ((trace.rightReadings (rightData i).anchors (rightData i).offsets).values vertex)),
        FiniteSum.Fin.sumFin (fun i => coefficients i * (trace.rightReadings (rightData i).anchors (rightData
          i).offsets).values vertex)⟩)) :
    Gaussian.Norm.Basic.normSq (left.centeredArea - right.centeredArea) ≤
      (genus : InverseRootPolynomial.Coordinate)^2 * (FiniteSum.Fin.sumFin (fun i =>
        Gaussian.Norm.Basic.normSq (coefficients i)))^2 * target := open Purelib.Integration in by
  have pairs (i j : Fin genus) : Gaussian.Norm.Basic.normSq ((leftPairs i j).centeredArea - (rightPairs i
    j).centeredArea) ≤ target := by
    have bound :=
      VerticalConjugateRequest.MatchedVerticalSidePreparation.AreaRequest.conjugate_accurate
      ((request.entries.get i).get j) ((request.index_ge i j).trans later)
      (leftData i) (rightData i) (leftData j) (rightData j) (leftPairs i j) (rightPairs i j)
    have equal : ((leftPairs i j).originalArea - (rightPairs i j).originalArea) -
        ((leftPairs i j).endpoint - (rightPairs i j).endpoint) =
        (leftPairs i j).centeredArea - (rightPairs i j).centeredArea := by
      rw [(leftPairs i j).decomposition, (rightPairs i j).decomposition]
      ring1
    rw [equal] at bound
    exact bound.le
  have bound := Path.CenteredAreaDifference.Sample.centeredArea_difference_bound
    (fun i => Gaussian.Basic.conj (coefficients i)) coefficients
    (fun i vertex => Gaussian.Basic.conj ((trace.leftReadings (leftData i).anchors (leftData i).offsets).values
      vertex))
    (fun i vertex => Gaussian.Basic.conj ((trace.rightReadings (rightData i).anchors (rightData
      i).offsets).values vertex))
    (fun i vertex => (trace.leftReadings (leftData i).anchors (leftData i).offsets).values vertex)
    (fun i vertex => (trace.rightReadings (rightData i).anchors (rightData i).offsets).values vertex)
    left right leftPairs rightPairs pairs
  have norms : FiniteSum.Fin.sumFin (fun i => Gaussian.Norm.Basic.normSq (Gaussian.Basic.conj
    (coefficients i))) = FiniteSum.Fin.sumFin (fun i => Gaussian.Norm.Basic.normSq (coefficients i)) :=
    FiniteSum.Fin.sumFin_congr fun i => Gaussian.Norm.Basic.normSq_conj (coefficients i)
  rw [norms] at bound
  exact bound.trans_eq (by ring1)

end EnergyRequest
end MatchedVerticalSidePreparation
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.VerticalConjugateEnergy

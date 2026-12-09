module
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.RootIsolation.State.Raw
import Purelib.Topology.Polygon.Stokes

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Riemann.Paths.PreparedPathParentCaches
import Purelib.Riemann.RootContinuation.NewtonBandBounds
import Purelib.Riemann.RootContinuation.NewtonBandDifferentials
import Purelib.RootIsolation.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.SegmentPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NewtonPointReferences
public import Purelib.Riemann.Readings.PrimitiveAreaBounds
public import Purelib.Riemann.RootContinuation.PreparedNewtonBandSamples
public import Purelib.Riemann.Paths.PreparedBoundarySegments
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveReferences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Riemann.Readings.RectangularPointReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Riemann.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels

import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Integration.Polynomial.Rectangle.Accuracy.Fragment
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Riemann.Branches.RectangularSheetGauge
import Purelib.Riemann.Integration.PreparedParentSplitting
import Purelib.Riemann.Integration.RectangularPrimitiveAccuracy
import Purelib.Riemann.Integration.RectangularRefinementSigns
import Purelib.Riemann.Meshes.RectangularFaceModels
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Normalization.RectangularInverseModels
import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Riemann.Paths.PreparedPathDecomposition
import Purelib.Riemann.Readings.PreparedPrimitiveSamples
import Purelib.Riemann.RootContinuation.RootOwnerFrames
import Purelib.Riemann.Topology.SquareRootContinuationChain
import Purelib.RootIsolation.Newton.Band.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

public section

/-! Both differential bounds use one covered comparison segment and the
specified shared face domain. The request constructs the parent caches and
reference sums; later point readings incur no new preparation or integration. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NewtonPairedSegmentReferences

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Polynomial

open Purelib.Riemann

open Purelib.RootIsolation

open Purelib

open Purelib.Data.Nat

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : Branches.BranchCellBank curve branches higher}
  {frames : SquareRoot.Grid.RootFrames bank.grid} {face : Meshes.PuncturedGridFaces.RegularFace bank}
      {models
    : Face.InverseModels.BranchCellBank.FaceModels frames face}
  {sheet : Fin 2} {ambient : Rational.Box} {start finish : Gaussian.Basic.Canonical}
  {segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish}

open Purelib.Riemann.Paths.PreparedPathParentCaches.PreparedClearPathModels (ParentCache)

set_option genInjectivity false in
/-- Retained parent cache, primitive reference and readiness law for one differential side of a paired reference. -/
structure PairedReferenceSide (prepared : Face.SegmentPreparation models sheet segment)
    (domain : Face.Periods.PeriodDomain models sheet) (differential : Differentials.Basic.Differential genus)
    (tolerance : Fraction.Rational) (index : Nat) where
  /-- The original covered-segment parent cache for the differential. -/ parents :
    ParentCache prepared.piece.path differential sheet
  /-- The differential's original reference on the retained entered domain. -/ reference :
    Face.PrimitiveReferences.Reference (prepared.entered domain differential parents) tolerance
  /-- The original reference is ready by the retained common stage. -/ later :
    reference.budget.grid.index ≤ index

set_option genInjectivity false in
/-- Two original differential references sharing one covered segment and retained face domain.

Keep each differential's parent cache and reference request with one stage sufficient for both. -/
structure PairedReference (prepared : Face.SegmentPreparation models sheet segment)
    (domain : Face.Periods.PeriodDomain models sheet) (left right : Differentials.Basic.Differential genus)
    (tolerance : Fraction.Rational) where
  /-- The common sufficient grid stage of both original reference requests. -/ index : Nat
  /-- The first differential's retained parent cache, reference and stage-readiness law. -/ leftSide :
    PairedReferenceSide prepared domain left tolerance index
  /-- The second differential's retained parent cache, reference and stage-readiness law. -/ rightSide :
    PairedReferenceSide prepared domain right tolerance index

constructive_injectivity PairedReference

namespace PairedReference

variable {prepared : Face.SegmentPreparation models sheet segment}
  {domain : Face.Periods.PeriodDomain models sheet}
  {left right : Differentials.Basic.Differential genus} {tolerance : Fraction.Rational}

/-- The original covered-segment parent cache for the first differential. -/
abbrev leftParents (reference : PairedReference prepared domain left right tolerance) :
    ParentCache prepared.piece.path left sheet :=
  reference.leftSide.parents

/-- The original covered-segment parent cache for the second differential. -/
abbrev rightParents (reference : PairedReference prepared domain left right tolerance) :
    ParentCache prepared.piece.path right sheet :=
  reference.rightSide.parents

/-- The first differential's original reference on the retained entered domain. -/
abbrev leftReference (reference : PairedReference prepared domain left right tolerance) :
    Face.PrimitiveReferences.Reference (prepared.entered domain left reference.leftParents) tolerance :=
  reference.leftSide.reference

/-- The second differential's original reference on the same retained entered domain. -/
abbrev rightReference (reference : PairedReference prepared domain left right tolerance) :
    Face.PrimitiveReferences.Reference (prepared.entered domain right reference.rightParents) tolerance :=
  reference.rightSide.reference

/-- The first original reference is ready by the retained common stage. -/
theorem left_later (reference : PairedReference prepared domain left right tolerance) :
    reference.leftReference.budget.grid.index ≤ reference.index :=
  reference.leftSide.later

/-- The second original reference is ready by the retained common stage. -/
theorem right_later (reference : PairedReference prepared domain left right tolerance) :
    reference.rightReference.budget.grid.index ≤ reference.index :=
  reference.rightSide.later

/-- Prepare both differential parent caches and retain their common sufficient stage.

The original covered segment and domain determine both retained references.
Their exact grid stages select the same maximum, sufficient for either reading. -/
@[expose] def build (prepared : Face.SegmentPreparation models
  sheet segment) (domain : Face.Periods.PeriodDomain models sheet)
    (left right : Differentials.Basic.Differential genus) (tolerance : Fraction.Rational) (positive : 0 <
      tolerance) :
    PairedReference prepared domain left right
      tolerance :=
  let lp := Paths.PreparedPathParentCaches.PreparedClearPathModels.ParentCache.build prepared.piece.path left sheet
  let rp := Paths.PreparedPathParentCaches.PreparedClearPathModels.ParentCache.build prepared.piece.path right sheet
  let lr := Face.PrimitiveReferences.Reference.build (prepared.entered domain left
    lp) tolerance positive
  let rr := Face.PrimitiveReferences.Reference.build (prepared.entered domain right
    rp) tolerance positive
  ⟨max lr.budget.grid.index rr.budget.grid.index,
    ⟨lp, lr, by rw [Order.max_eq_natMax]; exact Order.le_max_left _ _⟩,
    ⟨rp, rr, by rw [Order.max_eq_natMax]; exact Order.le_max_right _ _⟩⟩

/-- The density is a common upper bound for the two supplied Newton bands.
The readings may retain different local owners at coincident coordinates. -/
theorem point_density_bound (reference :
  PairedReference prepared domain left right tolerance)
    {bandAmbient : Rational.Box} {current : State.Raw.RawWindingState curve.polynomial bandAmbient}
    {profile : RootContinuation.NewtonBandBounds.Profile curve.squarefree current.box}
    {leftProfile : RootContinuation.NewtonBandDifferentials.DifferentialProfile profile left.exponent}
    {rightProfile : RootContinuation.NewtonBandDifferentials.DifferentialProfile profile right.exponent}
    {leftTarget rightTarget density : Fraction.Rational}
    (leftBand : RootContinuation.PreparedNewtonBandSamples.PreparedBandRequest leftProfile leftTarget)
    (rightBand : RootContinuation.PreparedNewtonBandSamples.PreparedBandRequest rightProfile rightTarget)
    (leftFirst : leftBand.sample.output.box.Contains start)
    (leftLast : leftBand.sample.output.box.Contains finish)
    (leftSide : Paths.PreparedBoundarySegments.SameSide leftBand.sample.output.box start finish)
    (rightFirst : rightBand.sample.output.box.Contains start)
    (rightLast : rightBand.sample.output.box.Contains finish)
    (rightSide : Paths.PreparedBoundarySegments.SameSide rightBand.sample.output.box start finish)
    (leftDensity : RootContinuation.PreparedNewtonBandSamples.Sample.preparedDensity leftBand.sample leftProfile
      leftBand.error ≤ density)
    (rightDensity : RootContinuation.PreparedNewtonBandSamples.Sample.preparedDensity rightBand.sample rightProfile
      rightBand.error ≤ density)
    {index : Nat} (later : reference.index ≤ index)
    (leftData : Face.PrimitiveData.DomainPrimitives domain left index) (rightData :
      Face.PrimitiveData.DomainPrimitives domain right index)
    {count : Nat} {points : Fin count → Gaussian.Basic.Canonical}
    (leftReadings : Readings.RectangularPointReadings.PointReadings leftData.anchors leftData.offsets points)
    (rightReadings : Readings.RectangularPointReadings.PointReadings rightData.anchors rightData.offsets points)
    (first last : Fin count) (firstEq : points first = start) (lastEq : points last = finish) :
    Readings.PrimitiveAreaBounds.PrimitivePoint.Bounded
      (Topology.Polygon.Stokes.PrimitivePoint.mk
      (leftReadings.values last - leftReadings.values first)
      (rightReadings.values last - rightReadings.values first))
        (3 * tolerance + 4 * density * Gaussian.Norm.Basic.normSq (finish - start)) := by
  constructor
  · have bound := NewtonPointReferences.newton_point_density_bound
      reference.leftReference leftBand leftFirst leftLast leftSide
      (reference.left_later.trans later) leftData leftReadings first last firstEq lastEq
    simp only [Gaussian.Norm.Basic.normSq_eq_canonical] at bound ⊢
    apply bound.trans
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct leftDensity
      (Gaussian.Basic.Canonical.normSq_nonneg (finish - start))
    have h' := Arithmetic.add_le_add_direct (first := 3 * tolerance) le_rfl
      (Arithmetic.mul_le_mul_of_nonneg_left_direct h (by decide : (0 : Fraction.Rational) ≤ 4))
    exact h'.trans_eq (by ring1)
  · have bound := NewtonPointReferences.newton_point_density_bound
      reference.rightReference rightBand rightFirst rightLast rightSide
      (reference.right_later.trans later) rightData rightReadings first last firstEq lastEq
    simp only [Gaussian.Norm.Basic.normSq_eq_canonical] at bound ⊢
    apply bound.trans
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct rightDensity
      (Gaussian.Basic.Canonical.normSq_nonneg (finish - start))
    have h' := Arithmetic.add_le_add_direct (first := 3 * tolerance) le_rfl
      (Arithmetic.mul_le_mul_of_nonneg_left_direct h (by decide : (0 : Fraction.Rational) ≤ 4))
    exact h'.trans_eq (by ring1)

end PairedReference
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NewtonPairedSegmentReferences

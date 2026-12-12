module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.Comparison
public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Joins

/-! # Closed gaps on a paid programme preparation -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add)
open Purelib.Approximation.Rational.Budget
open Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests (ControlledParents)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets.BranchCellBank
open Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh (CoveredParents)
open Purelib.Curves.Legendre.Periods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives.SharedPrimitiveValues (atPoint)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (RequestedParents)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}
variable {sourceStage : Nat} {sourceTargets : CellEndpoints.Targets original sourceStage}
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain Named)

open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings (Preparation)

open ParentOccurrence.CroppedLeaf (EndpointReadings)

section General

variable {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)}
variable {splits : PrimitiveSplits axes parents}
variable {located : LocatedPrimitiveSplits axes splits}
variable {classified : LocatedPrimitiveSplits.Classifications faces located}
variable {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
variable {localCount : Nat} {target : Rational} {requests : RequestedParents localCount target parents}
variable {occurrences : DependentProduct parents (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) (parents[index.val]'index.isLt))}
variable {domains : FaceDomainBank frames faces.regulars}

namespace FaceBank

/-- The closed-gap cache on a paid programme's original readings and joins. -/
@[expose] def ValueZeroProgrammePreparation.Gaps
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root) : Type _ :=
  let readings := paid.2.2.val.2.val
  let joined := paid.closedJoins covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots
  ClosedGaps readings.crops readings.budgets readings.faceBank
    (FaceBank.endpoints readings.crops readings.budgets readings.faceBank) joined.1 geometry roots joined.2

/-- Construct the genuine ordered gap cache on a paid programme's retained readings.

The endpoint views, parent joins and literal closing gap all use the same
fresh crop bank stored by the programme preparation.
-/
def ValueZeroProgrammePreparation.closedGaps
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root) :
    paid.Gaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots :=
  let readings := paid.2.2.val.2.val
  let joined := paid.closedJoins covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots
  FaceBank.closedGaps readings.crops readings.budgets readings.faceBank
    (FaceBank.endpoints readings.crops readings.budgets readings.faceBank) joined.1 geometry roots joined.2

/-- Read the physical primitive-increment sum from the paid crop bank. -/
@[expose] def ValueZeroProgrammePreparation.physicalValue
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum) :
    Canonical :=
  let readings := paid.2.2.val.2.val
  let share := requested / 4
  let sharePositive := ValueZeroProgrammePreparation.sharePositive requested requestedPositive
  readings.faceBank.physicalIncrements readings.crops readings.budgets
    (valueZeroFaceTolerance (splits := splits) share) (valueZeroFaceTolerance_positive sharePositive)

/-- Read the actual internal, adjacent and closing primitive gaps of the paid word. -/
@[expose] def ValueZeroProgrammePreparation.gapValue
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root) : Canonical :=
  (paid.closedGaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots).total

/-- The programme gap value reads the total of its original closed-gap cache. -/
theorem ValueZeroProgrammePreparation.gapValue_eq_total
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root) :
    paid.gapValue covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots =
      (paid.closedGaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots).total :=
  (rfl)

end FaceBank
end General

section Nonempty

variable {parent : CenteredEdge (Fibre.frameCurve frame) basis}
variable {remaining : List (CenteredEdge (Fibre.frameCurve frame) basis)}
variable {splits : PrimitiveSplits axes (parent :: remaining)}
variable {located : LocatedPrimitiveSplits axes splits}
variable {classified : LocatedPrimitiveSplits.Classifications faces located}
variable {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
variable {localCount : Nat} {target : Rational} {requests : RequestedParents localCount target (parent :: remaining)}
variable {occurrences : DependentProduct (parent :: remaining) (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) ((parent :: remaining)[index.val]'index.isLt))}
variable {domains : FaceDomainBank frames faces.regulars}

namespace FaceBank

attribute [local irreducible] physicalIncrement FaceBank.physicalIncrements FaceBank.faceIntegral in
/-- The physical and numerical sums on one paid preparation satisfy its allocated share. -/
theorem ValueZeroProgrammePreparation.physical_face_lt
    (covered : CoveredParents localCount (parent :: remaining)) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum) :
    Norm.Basic.normSq (paid.physicalValue covered domains requested requestedPositive sourceMinimum requestMinimum -
      paid.faceValue covered domains requested requestedPositive sourceMinimum requestMinimum) < requested / 4 := by
  let readings := paid.2.2.val.2.val
  exact physicalIncrements_faceIntegral_controlled_lt readings.crops (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) readings.budgets readings.faceBank
      readings.controlled rfl

/-- The paid physical sum meets the genuine gap total on the same retained bank. -/
theorem ValueZeroProgrammePreparation.physical_gap_lt
    (covered : CoveredParents localCount (parent :: remaining)) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
    (roots : RootChain (parent :: remaining) root root) :
    Norm.Basic.normSq (paid.physicalValue covered domains requested requestedPositive sourceMinimum requestMinimum -
      paid.gapValue covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots) <
        requested / 4 := by
  let readings := paid.2.2.val.2.val
  let joined := paid.closedJoins covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots
  let gaps := paid.closedGaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots
  exact gaps.physicalIncrements_controlled_lt readings.crops joined.1 geometry roots joined.2 (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) readings.budgets readings.faceBank
      readings.controlled rfl

/-- Every genuine gap cache on the paid readings meets the physical sum. -/
theorem ValueZeroProgrammePreparation.physical_gaps_lt
    (covered : CoveredParents localCount (parent :: remaining)) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
    (roots : RootChain (parent :: remaining) root root)
    (gaps : paid.Gaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots) :
    Norm.Basic.normSq (paid.physicalValue covered domains requested requestedPositive sourceMinimum requestMinimum -
      gaps.total) < requested / 4 := by
  let readings := paid.2.2.val.2.val
  let joined := paid.closedJoins covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots
  exact gaps.physicalIncrements_controlled_lt readings.crops joined.1 geometry roots joined.2 (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) readings.budgets readings.faceBank
      readings.controlled rfl

/-- The genuine gap total and numerical face integral meet the paid target.

Both intermediate estimates consume the same physical crop sum, retaining
the physical residual, numerical connector tolerance and literal closing gap.
-/
theorem ValueZeroProgrammePreparation.gap_face_lt
    (covered : CoveredParents localCount (parent :: remaining)) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
    (roots : RootChain (parent :: remaining) root root) :
    Norm.Basic.normSq (paid.gapValue covered domains requested requestedPositive sourceMinimum requestMinimum
      geometry roots - paid.faceValue covered domains requested requestedPositive sourceMinimum requestMinimum) <
        requested := by
  apply Norm.Bounds.normSq_sub_lt_of_quarter_bounds
  · rw [Norm.Bounds.normSq_sub_symm]
    exact paid.physical_gap_lt covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots
  · exact paid.physical_face_lt covered domains requested requestedPositive sourceMinimum requestMinimum

/-- Every genuine gap cache on the paid readings meets the numerical face integral. -/
theorem ValueZeroProgrammePreparation.gaps_face_lt
    (covered : CoveredParents localCount (parent :: remaining)) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
    (roots : RootChain (parent :: remaining) root root)
    (gaps : paid.Gaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots) :
    Norm.Basic.normSq (gaps.total - paid.faceValue covered domains requested requestedPositive
      sourceMinimum requestMinimum) < requested := by
  apply Norm.Bounds.normSq_sub_lt_of_quarter_bounds
  · rw [Norm.Bounds.normSq_sub_symm]
    exact paid.physical_gaps_lt covered domains requested requestedPositive sourceMinimum requestMinimum
      geometry roots gaps
  · exact paid.physical_face_lt covered domains requested requestedPositive sourceMinimum requestMinimum

/-- The actual gap word meets the independently staged source reading.

The preparation uses one quarter of the requested tolerance, selected before
its observations. Both comparisons use that same preparation and its
original ordered joins, including the closing contribution.
-/
theorem ValueZeroProgrammePreparation.gap_source_lt
    (covered : CoveredParents localCount (parent :: remaining)) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Row) {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
    (roots : RootChain (parent :: remaining) root root) :
    Norm.Basic.normSq (paid.gapValue covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
      geometry roots - paid.sourceValue covered domains (requested / 4)
        (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum row) <
          requested := by
  apply Norm.Bounds.normSq_sub_lt_of_quarter_bounds
  · exact paid.gap_face_lt covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive)
      sourceMinimum requestMinimum geometry roots
  · exact paid.scalar_error_lt covered domains zero geometry (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum row

/-- Every genuine paid gap cache meets the independently staged source reading. -/
theorem ValueZeroProgrammePreparation.gaps_source_lt
    (covered : CoveredParents localCount (parent :: remaining)) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Row) {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
    (roots : RootChain (parent :: remaining) root root)
    (gaps : paid.Gaps covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
      geometry roots) :
    Norm.Basic.normSq (gaps.total - paid.sourceValue covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum row) <
        requested := by
  apply Norm.Bounds.normSq_sub_lt_of_quarter_bounds
  · exact paid.gaps_face_lt covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive)
      sourceMinimum requestMinimum geometry roots gaps
  · exact paid.scalar_error_lt covered domains zero geometry (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum row

/-- The actual gap word meets the independently selected programme sample.

The source readback retains the programme's original stage and the gap word
retains all internal, adjacent and closing primitive values.
-/
theorem ValueZeroProgrammePreparation.gap_programme_lt
    (covered : CoveredParents localCount (parent :: remaining)) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Row) {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
    (roots : RootChain (parent :: remaining) root root) :
    Norm.Basic.normSq (paid.gapValue covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
      geometry roots - ((PreparedParents.program covered geometry
        (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0).model
          paid.1.val.stage).integralSample) < requested := by
  rw [← paid.scalar_programme_readback covered domains geometry (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum row]
  exact paid.gap_source_lt covered domains requested requestedPositive sourceMinimum requestMinimum
    zero row geometry roots

end FaceBank
end Nonempty
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end

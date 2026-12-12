module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.EmptyProgramme
public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.PathCore
import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.Empty
import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.ClosedWord

/-! # Complete paid closed-gap comparison -/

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

/-- The actual closed gap word meets the source reading for every parent list.

A nonempty word uses the paid ordered gap comparison. The empty word retains
its original root witness and both of its scalar readings are zero.
-/
theorem ValueZeroProgrammePreparation.gap_source_total_lt
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Row) {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root) :
    Norm.Basic.normSq (paid.gapValue covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
      geometry roots - paid.sourceValue covered domains (requested / 4)
        (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum row) <
          requested := by
  cases parents with
  | nil =>
    rw [paid.gapValue_empty covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive)
        sourceMinimum requestMinimum geometry roots,
      paid.sourceValue_empty covered domains (requested / 4)
        (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum row]
    change (0 : Rational) < requested
    exact requestedPositive
  | cons parent remaining =>
    exact paid.gap_source_lt covered domains requested requestedPositive sourceMinimum requestMinimum
      zero row geometry roots

/-- Every genuine paid gap cache meets the source reading, including an empty word. -/
theorem ValueZeroProgrammePreparation.gaps_source_total_lt
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Row) {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point)) (roots : RootChain parents root root)
    (gaps : paid.Gaps covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
      geometry roots) :
    Norm.Basic.normSq (gaps.total - paid.sourceValue covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum row) <
        requested := by
  cases parents with
  | nil =>
    let readings := paid.2.2.val.2.val
    let joined := paid.closedJoins covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive)
      sourceMinimum requestMinimum geometry roots
    rw [ClosedGaps.total_empty readings.crops readings.budgets readings.faceBank
      (FaceBank.endpoints readings.crops readings.budgets readings.faceBank) joined.1 geometry roots joined.2 gaps,
      paid.sourceValue_empty covered domains (requested / 4)
        (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum row]
    change (0 : Rational) < requested
    exact requestedPositive
  | cons parent remaining =>
    exact paid.gaps_source_lt covered domains requested requestedPositive sourceMinimum requestMinimum
      zero row geometry roots gaps

/-- Every retained closed gap word meets its independently selected programme sample.

The selected preparation has its own source and request floors. The literal
closing cache is preserved in the nonempty branch and the original root
comparison is preserved in the empty branch.
-/
theorem ValueZeroProgrammePreparation.gap_programme_total_lt
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Row) {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point)) (roots : RootChain parents root root) :
    Norm.Basic.normSq (paid.gapValue covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
      geometry roots - ((PreparedParents.program covered geometry
        (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0).model
          paid.1.val.stage).integralSample) < requested := by
  rw [← paid.scalar_programme_readback covered domains geometry (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum row]
  exact paid.gap_source_total_lt covered domains requested requestedPositive sourceMinimum requestMinimum
    zero row geometry roots

/-- Every genuine paid gap cache meets the independently selected programme sample. -/
theorem ValueZeroProgrammePreparation.gaps_programme_total_lt
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Row) {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point)) (roots : RootChain parents root root)
    (gaps : paid.Gaps covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
      geometry roots) :
    Norm.Basic.normSq (gaps.total - ((PreparedParents.program covered geometry
      (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0).model
        paid.1.val.stage).integralSample) < requested := by
  rw [← paid.scalar_programme_readback covered domains geometry (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum row]
  exact paid.gaps_source_total_lt covered domains requested requestedPositive sourceMinimum requestMinimum
    zero row geometry roots gaps

/-- A genuine gap cache with its requested comparison to the original programme. -/
@[expose] def ValueZeroProgrammePreparation.CertifiedGaps
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point)) (roots : RootChain parents root root) :
    Type _ :=
  { gaps : paid.Gaps covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
      geometry roots //
    Norm.Basic.normSq (gaps.total - ((PreparedParents.program covered geometry
      (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0).model
        paid.1.val.stage).integralSample) < requested }

/-- Construct and certify one closed gap cache on the retained paid readings.

The cache includes the actual closing join, or the original empty-root witness.
The source programme and its selected stage are the ones in the preparation.
-/
def ValueZeroProgrammePreparation.certifiedGaps
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Row) {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root) :
    paid.CertifiedGaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots :=
  let gaps := paid.closedGaps covered domains (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
    geometry roots
  ⟨gaps, paid.gaps_programme_total_lt covered domains requested requestedPositive sourceMinimum requestMinimum
    zero row geometry roots gaps⟩

/-- The closed path and certified gaps built from one retained paid join bank.

The path and gap cache use the original ordered joins on the same controlled
crop readings, including the literal close or the original empty-root witness.
-/
@[expose] def ValueZeroProgrammePreparation.PathGaps
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point)) (roots : RootChain parents root root) :
    Type _ :=
  let selected := paid.closedJoins covered domains (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
    geometry roots
  (joined : { value // value = selected }) ×
    { path : ParentBank.ClosedPath (banked := joined.val.1) (roots := roots) //
      path = ParentBank.closedPath (banked := joined.val.1) (geometry := geometry) (roots := roots) joined.val.2 } ×
      paid.CertifiedGaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots

/-- Construct one paid join bank and use it for both the closed path and certified gaps. -/
def ValueZeroProgrammePreparation.pathGaps
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    (zero : basis.exponent = 0) (row : Row) {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point)) (roots : RootChain parents root root) :
    paid.PathGaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots :=
  let readings := paid.2.2.val.2.val
  let joined := paid.closedJoins covered domains (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
    geometry roots
  let path := ParentBank.closedPath (banked := joined.1) (geometry := geometry) (roots := roots) joined.2
  let gaps := FaceBank.closedGaps readings.crops readings.budgets readings.faceBank
    (FaceBank.endpoints readings.crops readings.budgets readings.faceBank) joined.1 geometry roots joined.2
  ⟨⟨joined, rfl⟩, ⟨path, rfl⟩, ⟨gaps, paid.gaps_programme_total_lt covered domains requested requestedPositive
    sourceMinimum requestMinimum zero row geometry roots gaps⟩⟩

namespace ValueZeroProgrammePreparation.PathGaps

variable (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
variable (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
variable (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
  (occurrences := occurrences) covered domains (requested / 4)
  (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
variable {point : LiftedPoint 2} {root : Named}
variable (geometry : CenteredPathChain parents (start := point) (finish := point)) (roots : RootChain parents root root)
variable (result : paid.PathGaps covered domains requested requestedPositive sourceMinimum requestMinimum
  geometry roots)

/-- The actual paid parent bank and its ordered closed joins. -/
def joins := result.1.val

/-- The native closed path on the retained paid parent bank. -/
def path : ParentBank.ClosedPath (banked := result.joins covered domains requested requestedPositive sourceMinimum
    requestMinimum paid geometry roots |>.1) (roots := roots) := result.2.1.val

/-- The genuine certified gap cache on the paid readings. -/
@[expose] def gaps :
    paid.CertifiedGaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots :=
  result.2.2

/-- The stored scalar gap total of the certified gap cache. -/
def total : Canonical := result.2.2.val.total

/-- Readback identifying the scalar gap total with the certified cache total. -/
theorem total_eq_gaps :
    result.total covered domains requested requestedPositive sourceMinimum requestMinimum paid geometry roots =
      (result.gaps covered domains requested requestedPositive sourceMinimum requestMinimum
        paid geometry roots).val.total := by rfl

/-- The retained join bank is the one selected by the paid preparation. -/
theorem joins_eq :
    result.joins covered domains requested requestedPositive sourceMinimum requestMinimum paid geometry roots =
      paid.closedJoins covered domains (requested / 4)
        (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
        geometry roots := result.1.property

/-- The retained path is built from the same ordered joins in the result. -/
theorem path_eq :
    result.path covered domains requested requestedPositive sourceMinimum requestMinimum paid geometry roots =
      ParentBank.closedPath (banked := result.joins covered domains requested requestedPositive sourceMinimum
        requestMinimum paid geometry roots |>.1) (geometry := geometry) (roots := roots)
        (result.joins covered domains requested requestedPositive sourceMinimum requestMinimum paid geometry roots |>.2)
        :=
  result.2.1.property

/-- The retained gap total meets the requested original programme sample. -/
theorem programme_lt :
    Norm.Basic.normSq ((result.gaps covered domains requested requestedPositive sourceMinimum requestMinimum
      paid geometry roots).val.total - ((PreparedParents.program covered geometry
        (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0).model
          paid.1.val.stage).integralSample) < requested :=
  result.2.2.property

/-- The stored total retains the separate internal, adjacent and literal closing sums. -/
theorem total_eq :
    let gap := result.2.2.val
    gap.total = (gap.internalTotal + gap.adjacentTotal) + gap.2.2.value := (rfl)

end ValueZeroProgrammePreparation.PathGaps

end FaceBank
end General

section Nonempty

variable {parent : CenteredEdge (Fibre.frameCurve frame) basis}
variable {remaining : List (CenteredEdge (Fibre.frameCurve frame) basis)}
variable {splits : PrimitiveSplits axes (parent :: remaining)}
variable {located : LocatedPrimitiveSplits axes splits}
variable {classified : LocatedPrimitiveSplits.Classifications faces located}
variable {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
variable {localCount : Nat}
variable {occurrences : DependentProduct (parent :: remaining) (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) ((parent :: remaining)[index.val]'index.isLt))}

namespace FaceBank.ValueZeroProgrammePreparation.PathGaps

/-- The retained gap total is the ordered sum of all paid endpoint increments.

The finite indices retain repeated and stationary crop occurrences; the
underlying telescope includes the actual adjacent and literal closing gaps.
-/
theorem increments_eq_total
    (covered : CoveredParents localCount (parent :: remaining)) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
    (roots : RootChain (parent :: remaining) root root)
    (result : paid.PathGaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots) :
    let readings := paid.2.2.val.2.val
    sumFin (fun index : Fin (parent :: remaining).length =>
      sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
        ((FaceBank.endpoints readings.crops readings.budgets readings.faceBank).entry
          readings.crops readings.budgets readings.faceBank index position).values 1 -
        ((FaceBank.endpoints readings.crops readings.budgets readings.faceBank).entry
          readings.crops readings.budgets readings.faceBank index position).values 0)) = result.2.2.val.total := by
  let readings := paid.2.2.val.2.val
  let joined := paid.closedJoins covered domains (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
    geometry roots
  exact result.2.2.val.increments_nonempty readings.crops readings.budgets readings.faceBank
    (FaceBank.endpoints readings.crops readings.budgets readings.faceBank) joined.1 geometry roots joined.2

/-- The retained gap total meets the paid physical increment sum.

The physical residual is paid on the same controlled crops as the retained
gap cache, independently of the connector payment.
-/
theorem physical_lt
    (covered : CoveredParents localCount (parent :: remaining)) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
    (roots : RootChain (parent :: remaining) root root)
    (result : paid.PathGaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots) :
    Norm.Basic.normSq (paid.physicalValue covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum -
        result.2.2.val.total) < (requested / 4) / 4 :=
  paid.physical_gaps_lt covered domains (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
    geometry roots result.2.2.val

end FaceBank.ValueZeroProgrammePreparation.PathGaps
end Nonempty

section Empty

variable {splits : PrimitiveSplits axes ([] : List (CenteredEdge (Fibre.frameCurve frame) basis))}
variable {located : LocatedPrimitiveSplits axes splits}
variable {classified : LocatedPrimitiveSplits.Classifications faces located}
variable {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
variable {localCount : Nat}
variable {occurrences : DependentProduct ([] : List (CenteredEdge (Fibre.frameCurve frame) basis)) (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor) (sheet := sheet)
    (targets := targets) (([] : List (CenteredEdge (Fibre.frameCurve frame) basis))[index.val]'index.isLt))}

namespace FaceBank.ValueZeroProgrammePreparation.PathGaps

/-- An empty retained word has zero gap total and keeps its original root comparison. -/
theorem total_empty
    (covered : CoveredParents localCount ([] : List (CenteredEdge (Fibre.frameCurve frame) basis)))
    (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain ([] : List (CenteredEdge (Fibre.frameCurve frame) basis))
      (start := point) (finish := point))
    (roots : RootChain ([] : List (CenteredEdge (Fibre.frameCurve frame) basis)) root root)
    (result : paid.PathGaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots) :
    result.2.2.val.total = 0 := by
  let readings := paid.2.2.val.2.val
  let joined := paid.closedJoins covered domains (requested / 4)
    (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum
    geometry roots
  exact result.2.2.val.total_empty readings.crops readings.budgets readings.faceBank
    (FaceBank.endpoints readings.crops readings.budgets readings.faceBank) joined.1 geometry roots joined.2

end FaceBank.ValueZeroProgrammePreparation.PathGaps
end Empty

section PhysicalTotal

variable {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)}
variable {splits : PrimitiveSplits axes parents}
variable {located : LocatedPrimitiveSplits axes splits}
variable {classified : LocatedPrimitiveSplits.Classifications faces located}
variable {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
variable {localCount : Nat}
variable {occurrences : DependentProduct parents (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor) (sheet := sheet)
    (targets := targets) (parents[index.val]'index.isLt))}

namespace FaceBank.ValueZeroProgrammePreparation.PathGaps

/-- The stored gap total meets the physical increment sum for any retained parent word.

The empty word uses its actual empty root chain and zero physical fold; a nonempty word
uses the independent physical residual payment on the same paid readings and gap cache.
-/
theorem physical_total_lt
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root)
    (result : paid.PathGaps covered domains requested requestedPositive sourceMinimum requestMinimum geometry roots) :
    Norm.Basic.normSq (paid.physicalValue covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum -
        result.2.2.val.total) < (requested / 4) / 4 := by
  cases parents with
  | nil =>
    rw [result.total_empty covered domains requested requestedPositive sourceMinimum requestMinimum paid geometry roots,
      paid.physicalValue_empty covered domains (requested / 4)
        (ValueZeroProgrammePreparation.sharePositive requested requestedPositive) sourceMinimum requestMinimum]
    change (0 : Rational) < (requested / 4) / 4
    exact ValueZeroProgrammePreparation.sharePositive (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive)
  | cons parent remaining =>
    exact result.physical_lt covered domains requested requestedPositive sourceMinimum requestMinimum
      paid geometry roots

/-- The physical sum meets the original programme on a quarter-target gap preparation.

Both comparisons use the same paid readings and the same retained gap total, including
the literal closing contribution. The programme stage belongs to that preparation.
-/
theorem physical_programme_lt
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains ((requested / 4) / 4)
      (ValueZeroProgrammePreparation.sharePositive (requested / 4)
        (ValueZeroProgrammePreparation.sharePositive requested requestedPositive)) sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point))
    (roots : RootChain parents root root)
    (result : paid.PathGaps covered domains (requested / 4)
      (ValueZeroProgrammePreparation.sharePositive requested requestedPositive)
      sourceMinimum requestMinimum geometry roots) :
    Norm.Basic.normSq (paid.physicalValue covered domains ((requested / 4) / 4)
      (ValueZeroProgrammePreparation.sharePositive (requested / 4)
        (ValueZeroProgrammePreparation.sharePositive requested requestedPositive)) sourceMinimum requestMinimum -
      ((PreparedParents.program covered geometry
        (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0).model
          paid.1.val.stage).integralSample) < requested := by
  let sharePositive := ValueZeroProgrammePreparation.sharePositive requested requestedPositive
  have nestedPositive := ValueZeroProgrammePreparation.sharePositive (requested / 4) sharePositive
  have smaller : ((requested / 4) / 4) / 4 ≤ requested / 4 :=
    (Data.Rat.Fraction.Order.Field.divide_le_self nestedPositive.le (by decide)).trans
      (Data.Rat.Fraction.Order.Field.divide_le_self sharePositive.le (by decide))
  exact Norm.Bounds.normSq_sub_lt_of_quarter_bounds
    ((result.physical_total_lt covered domains (requested / 4) sharePositive sourceMinimum requestMinimum
      paid geometry roots).trans_le smaller)
    (result.programme_lt covered domains (requested / 4) sharePositive sourceMinimum requestMinimum
      paid geometry roots)

end FaceBank.ValueZeroProgrammePreparation.PathGaps
end PhysicalTotal

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end

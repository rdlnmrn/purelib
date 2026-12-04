module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetMidpoint
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.AreaGridInspectionOmission
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetOmissionRows
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The signed omission report of the actual midpoint transport -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.MidpointTransport

open AtlasClipping (projectiveSquare)
open GaussMap.Census.Named (AtlasGrid CellBank)
open GaussMap.Census.Named.AtlasGrid.Inspection (CoverageTable)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth vertexDepth targetDepth : Nat}
  {inverseTolerance : Rational} {matchHeightIndex : Bool}
  {saved : MidpointTransport original cornerDepth vertexDepth targetDepth inverseTolerance matchHeightIndex}

/-- Classify the same original midpoint inverse outcomes already retained by the transport. -/
public def omissionCoverage
    (saved : MidpointTransport original cornerDepth vertexDepth targetDepth inverseTolerance matchHeightIndex) :
    CoverageTable saved.inverse.inspected :=
  saved.inverse.inspected.coverage

/-- Read the exact target weight of this original atlas rectangle. -/
public def omissionWeight (_saved : MidpointTransport original cornerDepth vertexDepth targetDepth
    inverseTolerance matchHeightIndex)
    (_axis : Fin 3) (j : Fin (cells (targetDepth + 1) projectiveSquare).length) : Rational :=
  CellBank.targetWeight ((cells (targetDepth + 1) projectiveSquare).get j) quarter

/-- The actual omitted target charge uses the exact seam and interior weights of the retained failure classes. -/
public theorem omittedWeight_eq_classes (table : CoverageTable saved.inverse.inspected) :
    saved.inverse.inspected.grid.omittedWeight quarter =
      table.seamSum saved.omissionWeight + table.interiorSum saved.omissionWeight := by
  rw [AtlasGrid.omittedWeight_eq]
  exact table.omittedSum_eq saved.omissionWeight

/-- The original forward mass in omitted atoms splits exactly into the two observed failure classes. -/
public theorem omittedForward_eq_classes (table : CoverageTable saved.inverse.inspected) :
    (sumFin fun axis => sumFin fun j => if saved.inverse.inspected.grid.omits axis j then
      saved.transport.clipping.fullTurnAtom axis j else 0) =
        table.seamSum saved.transport.clipping.fullTurnAtom + table.interiorSum saved.transport.clipping.fullTurnAtom :=
  table.omittedSum_eq saved.transport.clipping.fullTurnAtom

/-- Both class totals pay the same omitted original forward mass without losing cancellation inside each class. -/
public theorem abs_omittedForward_le_classes (table : CoverageTable saved.inverse.inspected) :
    Fraction.abs (sumFin fun axis => sumFin fun j => if saved.inverse.inspected.grid.omits axis j then
      saved.transport.clipping.fullTurnAtom axis j else 0) ≤
        Fraction.abs (table.seamSum saved.transport.clipping.fullTurnAtom) +
          Fraction.abs (table.interiorSum saved.transport.clipping.fullTurnAtom) := by
  rw [omittedForward_eq_classes table]
  exact Bounds.Abs.abs_add_le_direct _ _

/-- Only the actual seam-side part of the omitted inverse weight is bounded by the shrinking seam area. -/
public theorem omittedSeamWeight_le (table : CoverageTable saved.inverse.inspected) :
    table.seamSum saved.omissionWeight ≤
      (2 / quarter.fullTurnDenominator) *
        (12 * boxContent projectiveSquare * (1 / 2 : Rational) ^ (targetDepth + 1)) := by
  have positive : 0 < quarter.fullTurnDenominator :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le quarter.four_le_fullTurnDenominator
  apply table.seamSum_le_content saved.omissionWeight _ (Field.div_nonneg_direct (by decide +kernel) positive.le)
  intro axis j member
  let box := (cells (targetDepth + 1) projectiveSquare).get j
  change CellBank.targetWeight box quarter ≤ (2 / quarter.fullTurnDenominator) * boxContent box
  exact (CellBank.targetWeight_bounds box quarter).2.trans_eq (by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- Classify the omitted forward clips from this actual retained midpoint transport. -/
public def sourceOmissions
    (saved : MidpointTransport original cornerDepth vertexDepth targetDepth inverseTolerance matchHeightIndex) :
    AtlasClipping.OmissionRows saved.transport.clipping saved.inverse.inspected.grid :=
  saved.transport.clipping.inspectOmissionRows saved.inverse.inspected.grid
    ((Nat.le_add_right _ _).trans saved.early) ((Nat.le_add_right _ _).trans saved.late)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.MidpointTransport

module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Span
import Purelib.Algebra.FiniteSum.Fin.Rational

/-! # A common span for the actual packed fixed-slope cap corners -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Algebra
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes.Refinement

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {coefficients : GaussianVector curve.differentialDimension}

namespace Framed.FixedSlopeFrame

/-- The maximum span ceiling over the original retained fixed-slope supports.

The frame and differential rows determine the allowance without requiring
a cap mesh, an observation stage, or a finite primitive depth.
-/
public def primitiveSpanCeiling (frame : FixedSlopeFrame original)
    (rows : curve.RowPolynomials coefficients) : Rational :=
  FiniteSum.Fin.Rational.maximum (fun branch => (frame.get branch).support.primitiveSpanCeiling rows)

/-- Each original support span fits the same frame allowance. -/
public theorem support_span_le (frame : FixedSlopeFrame original)
    (rows : curve.RowPolynomials coefficients) (branch : Fin curve.polynomial.natDegree) :
    (frame.get branch).support.primitiveSpanCeiling rows ≤ frame.primitiveSpanCeiling rows :=
  FiniteSum.Fin.Rational.le_maximum (fun index => (frame.get index).support.primitiveSpanCeiling rows) branch

end Framed.FixedSlopeFrame

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

set_option cleanup.letToHave false in
/-- Bound the span of the literal packed cap corners used by the sewn handle request.

Both corners use the same stored native face and the primitive of its
original fixed support. The cap row's original branch index supplies the
same frame-wide allowance at every observation and model stage.
-/
public theorem FixedSlopeTables.primitiveTables_span_le {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth) (row : Fin caps.counts.count)
    (face : Fin (rowTriangles fineRealized caps row).length) (first last : Fin 3) :
    coordinateLength (tables.primitiveTables.get row face last - tables.primitiveTables.get row face first) ≤
      frame.primitiveSpanCeiling rows := by
  let hole := Fin.cast caps.counts.count_eq row
  let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
  let table := tables.get hole
  have reading := congrArg (fun values : PrimitiveValues 3 =>
    coordinateLength (values last - values first)) (tables.primitiveTables_get row face)
  have paid := table.2.span_le face first last (table.1.property face first) (table.1.property face last)
  exact reading.trans_le (paid.trans (frame.support_span_le rows branch))

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

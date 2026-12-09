module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Span
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support

/-! # Stage-uniform spans of the retained native branch cap corner table -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum le_maximum)
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon
open Curve.RowPolynomials.BranchPolynomial (primitiveSpanCeiling)

namespace LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables

open Collar.SeparatedBalancedPreparation (FaceQuery)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

set_option cleanup.letToHave false in
/-- A fixed support pays the coordinate span of any two native corners of the same actual cap.

The table keeps its original cap row and both bounded face and corner
positions. The saved corner queries place their original parameters in
the same support, and the retained model and primitive supply the bound
uniformly in both the center and the observation stages.
-/
public theorem corner_span_le (primitives : caps.BranchPrimitives rows stage)
    (cornerBanks : caps.CornerBanks) (sampleStage : Nat)
    (tables : caps.PrimitiveCornerTables)
    (stored : tables = preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage)
    (row : Fin caps.counts.count)
    (firstFace lastFace : Fin (rowTriangles fineRealized caps row).length) (first last : Fin 3) {support : Box} :
    let hole := Fin.cast caps.counts.count_eq row
    let physical := (saved.2.2.get hole).overlaps.cap
    physical.box.StrictInterior support →
    physical.radius ≤ Box.Interior.strictBoxGap physical.box support →
    coordinateLength (tables.get row lastFace last - tables.get row firstFace first) ≤
      primitiveSpanCeiling rows neighborhoods higher support := by
  intro hole physical strict gap
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let entry := primitives.get hole
  let queries := (cornerBanks.get hole).queries geometry cap
  let point (face : Fin cap.triangles.length) (corner : Fin 3) :=
    FaceQuery.chartParameter geometry cap (queries face corner) sampleStage
  have contained (face : Fin cap.triangles.length) (corner : Fin 3) : support.Contains (point face corner) :=
    FaceQuery.chartParameter_inside_support geometry cap (queries face corner) strict gap sampleStage
  have read (face : Fin (rowTriangles fineRealized caps row).length) (corner : Fin 3) :
      tables.get row face corner = entry.primitive.value.eval (point face corner) := by
    have tableRead := (congrArg (fun table : caps.PrimitiveCornerTables => table.get row face) stored).trans
      (prepare_get_at caps primitives cornerBanks sampleStage row face)
    exact (congrArg (fun values : PrimitiveValues 3 => values corner) tableRead).trans
      (FaceQuery.cornerValuesAt_get geometry cap (model := entry.model) entry.primitive queries
        sampleStage face corner)
  have spanRead : primitiveSpanCeiling rows physical.neighborhoods higher support =
      primitiveSpanCeiling rows neighborhoods higher support :=
    congrArg (fun family : Neighborhoods curve => primitiveSpanCeiling rows family higher support)
      physical.neighborhoods_eq
  have bounded := entry.model.primitive_increment_length_le higher entry.primitive
    (contained firstFace first) (contained lastFace last)
  exact (congrArg₂ (fun b a : Canonical => coordinateLength (b - a))
    (read lastFace last) (read firstFace first)).trans_le (bounded.trans_eq spanRead)

/-- The largest primitive span bound over the original branch supports. -/
public def spanCeiling (rows : curve.RowPolynomials coefficients) (neighborhoods : Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (supportAt : Fin curve.polynomial.natDegree → Box) : Rational :=
  maximum fun index => primitiveSpanCeiling rows neighborhoods higher (supportAt index)

set_option cleanup.letToHave false in
/-- The fixed branch support maximum bounds every face of the actual retained cap table. -/
public theorem corner_span_le_of_supports (primitives : caps.BranchPrimitives rows stage)
    (cornerBanks : caps.CornerBanks) (sampleStage : Nat)
    (tables : caps.PrimitiveCornerTables)
    (stored : tables = preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage)
    (supportAt : Fin curve.polynomial.natDegree → Box)
    (supports : ∀ hole : Fin prepared.faces.holes.length,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      let physical := (saved.2.2.get hole).overlaps.cap
      physical.box.StrictInterior (supportAt branch) ∧
        physical.radius ≤ Box.Interior.strictBoxGap physical.box (supportAt branch))
    (row : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps row).length) (first last : Fin 3) :
    coordinateLength (tables.get row face last - tables.get row face first) ≤
      spanCeiling rows neighborhoods higher supportAt := by
  let hole := Fin.cast caps.counts.count_eq row
  let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
  have selected := supports hole
  have localBound := corner_span_le primitives cornerBanks sampleStage tables stored row face face first last
    (support := supportAt branch) selected.1 selected.2
  exact localBound.trans (le_maximum (fun index => primitiveSpanCeiling rows neighborhoods higher
    (supportAt index)) branch)

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

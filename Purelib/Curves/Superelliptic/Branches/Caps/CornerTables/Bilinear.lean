module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.PairedTriangle
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support

/-! # Paired primitive areas on the original native cap faces -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical (normSq)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint triangleWedgeArea)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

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
  {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
  {firstRows : curve.RowPolynomials firstCoefficients} {lastRows : curve.RowPolynomials lastCoefficients}
  {firstStage lastStage : Nat}

set_option cleanup.letToHave false in
/-- The original cap corner tables satisfy the paired wedge bound at one common observation stage.

Both primitive tables read the same actual stationary corner queries.
The support recertifies their original primitive polynomials, with
separate original model stages and their actual coefficient rows.
-/
public theorem prepare_paired_cap_face_area_le
    (left : caps.BranchPrimitives firstRows firstStage) (right : caps.BranchPrimitives lastRows lastStage)
    (cornerBanks : caps.CornerBanks) (sampleStage : Nat) (row : Fin caps.counts.count)
    (face : Fin (rowTriangles fineRealized caps row).length) (support : Box) :
    let hole := Fin.cast caps.counts.count_eq row
    let physical := (saved.2.2.get hole).overlaps.cap
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let observed := FaceQuery.CornerBank.queries geometry cap (cornerBanks.get hole)
    let point (corner : Fin 3) := FaceQuery.chartParameter geometry cap (observed face corner) sampleStage
    let first := (left.get hole).primitive.onBox support
    let last := (right.get hole).primitive.onBox support
    let firstValues := (preparePrimitiveCornerTablesAt caps left cornerBanks sampleStage).get row face
    let lastValues := (preparePrimitiveCornerTablesAt caps right cornerBanks sampleStage).get row face
    let pair (corner : Fin 3) : PrimitivePoint := ⟨firstValues corner, lastValues corner⟩
    physical.box.StrictInterior support →
    physical.radius ≤ Box.Interior.strictBoxGap physical.box support →
    normSq (triangleWedgeArea (pair 0) (pair 1) (pair 2)) ≤
      first.pairedTriangleAllowance last (point 0) (point 1) (point 2) := by
  intro hole physical geometry cap observed point first last firstValues lastValues pair strict gap
  have inside (corner : Fin 3) : support.Contains (point corner) :=
    FaceQuery.chartParameter_inside_support geometry cap (observed face corner) strict gap sampleStage
  let make (first last : Canonical) : PrimitivePoint := ⟨first, last⟩
  have same (corner : Fin 3) : pair corner = ⟨first.value.eval (point corner), last.value.eval (point corner)⟩ := by
    let project (corners : PrimitiveValues 3) := corners corner
    have leftActual := congrArg project (prepare_get_at caps left cornerBanks sampleStage row face)
    have rightActual := congrArg project (prepare_get_at caps right cornerBanks sampleStage row face)
    have leftRead :=
      FaceQuery.cornerValuesAt_get geometry cap (left.get hole).primitive observed sampleStage face corner
    have rightRead :=
      FaceQuery.cornerValuesAt_get geometry cap (right.get hole).primitive observed sampleStage face corner
    exact congrArg₂ make (leftActual.trans leftRead) (rightActual.trans rightRead)
  rw [same 0, same 1, same 2]
  exact first.pairedTriangleArea_le last (inside 0) (inside 1) (inside 2) (inside 0) (inside 1) (inside 2)

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

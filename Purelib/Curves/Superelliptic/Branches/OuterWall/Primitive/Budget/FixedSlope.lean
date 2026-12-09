module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Fan
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope

/-! # Fixed-slope cap values in the attached outer fan -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Framed (FixedSlopeFrame)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Gaussian.Norm.Basic (normSq)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

set_option cleanup.letToHave false in
/-- The attached outer fan uses the original fixed-slope cap row and ordinary host.

The cap increment reads the same stored native face before and after
packing the corner table. The original fine host and its directed
ordinary increment are unchanged.
-/
public theorem FixedSlopeTables.outerFanMismatch_eq
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {frame : FixedSlopeFrame original}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps saved fine fineRealized}
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (attached : AttachmentPreparation fineRealized caps)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (capFamily : Fin caps.counts.count)
    (index : let hole := Fin.cast caps.counts.count_eq capFamily
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)) :
    let hole := Fin.cast caps.counts.count_eq capFamily
    let row := saved.2.2.get hole
    let cap := caps.get hole
    let host := @Exteriors.HoleBoundary.CollarPreparation.outerFanHostSource
      sheets DegreeShape curve neighborhoods higher original frame.domains prepared.faces prepared.frames prepared.edges
      prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2 realized.vertices
      realized.identified (saved.2.1.get hole) fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2
      fineRealized.vertices start requested (squareAt hole) fineRealized.identified caps.counts.count caps.counts.sizes
      caps.counts.total caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) row
      (caps.counts.size_eq hole).symm cap index fan fineRealized.meshes attached.assembly
    let native : SourceEdge (rowTriangles fineRealized caps capFamily).length :=
      ⟨cap.annularIndex index fan.castSucc, 0, 1⟩
    outerFanMismatch attached ordinaryValues (fun row => tables.primitiveTables.get row) capFamily index fan =
      normSq (host.increment ordinaryValues + native.increment (fun face => (tables.get hole).2.values.get face)) := by
  intro hole row cap host native
  let packed := tables.primitiveTables
  change normSq (host.increment ordinaryValues + native.increment (packed.get capFamily)) = _
  have face := tables.primitiveTables_get capFamily native.source
  have sameMismatch := congrArg (fun values : PrimitiveValues 3 => normSq
    (host.increment ordinaryValues + (values native.last - values native.first : Canonical))) face
  exact sameMismatch

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

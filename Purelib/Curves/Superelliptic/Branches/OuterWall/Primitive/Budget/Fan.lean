module

public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Data.Gaussian.Norm.Basic

/-! # Mismatch of the original outer fan -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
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
/-- The squared mismatch of the retained ordinary host and cap fan increments.

The two inputs use their original selected face and corner positions in the
supplied primitive tables.
-/
@[expose] public def outerFanMismatch
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps saved fine fineRealized}
    (attached : AttachmentPreparation fineRealized caps)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (capValues : (row : Fin caps.counts.count) → Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3)
    (capFamily : Fin caps.counts.count)
    (index : let hole := Fin.cast caps.counts.count_eq capFamily
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1))
    : Rational :=
  let hole := Fin.cast caps.counts.count_eq capFamily
  let row := saved.2.2.get hole
  let cap := caps.get hole
  let host := @Exteriors.HoleBoundary.CollarPreparation.outerFanHostSource
    sheets DegreeShape curve neighborhoods higher original domains prepared.faces prepared.frames prepared.edges
    prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2 realized.vertices
    realized.identified (saved.2.1.get hole) fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2
    fineRealized.vertices start requested (squareAt hole) fineRealized.identified caps.counts.count caps.counts.sizes
    caps.counts.total caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) row
    (caps.counts.size_eq hole).symm cap index fan fineRealized.meshes attached.assembly
  let native : SourceEdge (rowTriangles fineRealized caps capFamily).length :=
    ⟨cap.annularIndex index fan.castSucc, 0, 1⟩
  normSq (host.increment ordinaryValues + native.increment (capValues capFamily))

set_option cleanup.letToHave false in
/-- The stated target bounds the squared mismatch of the original fan and its ordinary host.

Both increments use the supplied primitive tables at their retained bounded
face and corner indices. The host is the saved ordinary occurrence of this
annular position.
-/
@[expose] public def OuterFanBudget
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps saved fine fineRealized}
    (attached : AttachmentPreparation fineRealized caps)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (capValues : (row : Fin caps.counts.count) → Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3)
    (capFamily : Fin caps.counts.count)
    (index : let hole := Fin.cast caps.counts.count_eq capFamily
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1))
    (target : Rational) : Prop :=
  outerFanMismatch attached ordinaryValues capValues capFamily index fan ≤ target

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

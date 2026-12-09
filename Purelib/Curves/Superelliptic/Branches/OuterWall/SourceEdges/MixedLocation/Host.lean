module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.MixedLocation

import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource

/-! # The actual native ordinary source selected by a mixed cap contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

namespace MixedOuterLocation

variable {attached : AttachmentPreparation fineRealized caps}
  {contact : SourceContact attached.family.attachment.indexed.faces}

set_option cleanup.letToHave false in
/-- Read the ordinary native source of the same retained mixed fan location. -/
public def nativeOrdinarySource
    (located : @MixedOuterLocation sheets DegreeShape curve neighborhoods higher original domains prepared realized
      start requested squareAt saved fine fineRealized caps attached contact) : SourceEdge attached.assembly.count :=
  let hole := Fin.cast caps.counts.count_eq located.1
  let row := saved.2.2.get hole
  let cap := caps.get hole
  let position := located.2.2.val.val
  @Exteriors.HoleBoundary.CollarPreparation.outerFanHostSource
    sheets DegreeShape curve neighborhoods higher original domains prepared.faces prepared.frames prepared.edges
    prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2 realized.vertices
    realized.identified (saved.2.1.get hole) fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2
    fineRealized.vertices start requested (squareAt hole) fineRealized.identified caps.counts.count caps.counts.sizes
    caps.counts.total caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) row
    (caps.counts.size_eq hole).symm cap position.1 position.2 fineRealized.meshes attached.assembly

end MixedOuterLocation
end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Location
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource.Readback
import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.NativeContact

/-! # Locate the original cap fan and retain the matching native ordinary source -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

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

set_option cleanup.letToHave false in
/-- Identify the exact native ordinary host of a stored outer-side location.

The original outer-side decoder can supply the retained location.
Its saved row and fan identify the complete directed native ordinary host
using the same reversed side before either chart is sampled.
-/
public theorem locatedOuterSide_host_eq (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates)
    (ordinary : SourceEdge attached.assembly.count) (capFamily : Fin caps.counts.count)
    (capFace : Fin (rowTriangles fineRealized caps capFamily).length) (capSide : Fin 3)
    (ordinaryOrder : ordinary.last = cyclicSuccessor (by decide) ordinary.first)
    (opposite : VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
        ((attached.assembly.triangulation.faces ordinary.source).edge ordinary.first).reverse =
      ((rowIndexed fineRealized caps capFamily).triangulation.faces capFace).edge capSide)
    (located : caps.OuterSideLocation capFamily capFace capSide) :
    let hole := Fin.cast caps.counts.count_eq capFamily
    let row := saved.2.2.get hole
    let cap := caps.get hole
    ordinary = row.outerFanHostSource cap located.val.1 located.val.2 attached.assembly :=
  let hole := Fin.cast caps.counts.count_eq capFamily
  let row := saved.2.2.get hole
  let cap := caps.get hole
  let sourceRead := ordinarySource_eq_fanHost attached coordinates ordinary capFamily capFace capSide
    located.val.1 located.val.2 located.property.1 located.property.2 ordinaryOrder opposite
  let hostRead := row.outerFanHostSource_eq cap located.val.1 located.val.2 attached.assembly
  sourceRead.trans hostRead

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
